// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Kernel sets: the kernel and the image a sandbox runs, each with the SHA-256 it must have,
//! given by the embedder or fetched from a pinned folder into a checked cache.

use std::fmt;
use std::fs::File;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::engine::default_cache_dir;
use crate::http::{self, HttpConfig};
use crate::release::{
    Cached, Entry, PART, cache_state, download, remove_if_still, safe_dir, sha256_of,
};
use crate::tmpfile::remove_leftovers;

/// The kernel and the image a sandbox runs, each with the SHA-256 it must have.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelSet {
    kernel: PathBuf,
    kernel_sha256: String,
    image: PathBuf,
    image_sha256: String,
    version: Option<&'static str>,
}

/// Why a kernel set could not be made, checked or fetched.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum KernelSetError {
    /// A hash of the wrong form, a file that is missing, or a `SHA256SUMS` that does not list one.
    Invalid(String),
    /// A file whose SHA-256 is not the one it must have.
    Mismatch {
        file: PathBuf,
        got: String,
        want: String,
    },
    /// The download failed, or what it brought was not the pinned file.
    Download(String),
    /// A file is missing from the cache and the download is off.
    Offline(String),
}

impl fmt::Display for KernelSetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            KernelSetError::Invalid(s)
            | KernelSetError::Download(s)
            | KernelSetError::Offline(s) => f.write_str(s),
            KernelSetError::Mismatch { file, got, want } => {
                write!(f, "{}: the SHA-256 is {got}, not {want}", file.display())
            }
        }
    }
}

impl std::error::Error for KernelSetError {}

fn check_hash(what: &str, h: &str) -> Result<(), KernelSetError> {
    if h.len() == 64 && h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Ok(());
    }
    Err(KernelSetError::Invalid(format!(
        "{what}: sha256 must be 64 lowercase hex digits"
    )))
}

fn is_file(path: &Path) -> Result<(), KernelSetError> {
    if path.is_file() {
        return Ok(());
    }
    Err(KernelSetError::Invalid(format!(
        "{}: no such file",
        path.display()
    )))
}

impl KernelSet {
    /// Files the embedder supplies (the plugin's four keys).
    pub fn new(
        kernel: impl Into<PathBuf>,
        kernel_sha256: &str,
        image: impl Into<PathBuf>,
        image_sha256: &str,
    ) -> Result<KernelSet, KernelSetError> {
        check_hash("kernel_sha256", kernel_sha256)?;
        check_hash("image_sha256", image_sha256)?;
        let (kernel, image) = (kernel.into(), image.into());
        is_file(&kernel)?;
        is_file(&image)?;
        Ok(KernelSet {
            kernel,
            kernel_sha256: kernel_sha256.into(),
            image,
            image_sha256: image_sha256.into(),
            version: None,
        })
    }

    /// A set folder: `smp.wasm` and `alpine.erofs`, each listed in its `SHA256SUMS`. The files are not hashed here (see `verify`).
    pub fn from_dir(dir: impl AsRef<Path>) -> Result<KernelSet, KernelSetError> {
        let dir = dir.as_ref();
        let sums_file = dir.join("SHA256SUMS");
        let text = std::fs::read_to_string(&sums_file)
            .map_err(|e| KernelSetError::Invalid(format!("{}: {e}", sums_file.display())))?;
        let listed = |name: &str| {
            text.lines()
                .filter_map(|l| l.split_once(char::is_whitespace))
                .find(|(_, n)| n.trim_start().trim_start_matches('*') == name)
                .map(|(h, _)| h.to_string())
                .ok_or_else(|| {
                    KernelSetError::Invalid(format!("{} does not list {name}", sums_file.display()))
                })
        };
        let (k, i) = (listed(SET_R.kernel.name)?, listed(SET_R.image.name)?);
        let mut set = KernelSet::new(
            dir.join(SET_R.kernel.name),
            &k,
            dir.join(SET_R.image.name),
            &i,
        )?;
        if let Some(pin) = [&SET_R, &SET_Q]
            .into_iter()
            .find(|p| k == p.kernel.sha256 && i == p.image.sha256)
        {
            set.version = Some(pin.version);
        }
        Ok(set)
    }

    pub fn kernel(&self) -> &Path {
        &self.kernel
    }

    pub fn image(&self) -> &Path {
        &self.image
    }

    pub fn kernel_sha256(&self) -> &str {
        &self.kernel_sha256
    }

    pub fn image_sha256(&self) -> &str {
        &self.image_sha256
    }

    /// The pinned set's version, when the files are that set's.
    pub fn version(&self) -> Option<&str> {
        self.version
    }

    /// Hashes both files; an error names the file, its SHA-256 and the one it must have.
    pub fn verify(&self) -> Result<(), KernelSetError> {
        for (file, want) in [
            (&self.kernel, &self.kernel_sha256),
            (&self.image, &self.image_sha256),
        ] {
            let got = File::open(file).ok().and_then(sha256_of).ok_or_else(|| {
                KernelSetError::Invalid(format!("{}: cannot read it", file.display()))
            })?;
            if got != *want {
                return Err(KernelSetError::Mismatch {
                    file: file.clone(),
                    got,
                    want: want.clone(),
                });
            }
        }
        Ok(())
    }
}

/// A file of a pinned set.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PinnedFile {
    pub name: &'static str,
    pub size: u64,
    pub sha256: &'static str,
}

/// A set that is fetched by its hashes alone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PinnedSet {
    pub version: &'static str,
    pub kernel: PinnedFile,
    pub image: PinnedFile,
    /// The folder the files are fetched from (ends in `/`).
    pub url: &'static str,
    /// Where the source of every file in the set is: the GPL-2.0 kernel and the image's packages.
    pub source: &'static str,
}

/// Set Q (`d972500+d7.1`), the set before R, kept for comparisons; a test keeps its values.
pub const SET_Q: PinnedSet = PinnedSet {
    version: "d972500+d7.1",
    kernel: PinnedFile {
        name: "smp.wasm",
        size: 12_465_696,
        sha256: "60f39e69e5b2fbb5c63b7f81c67da75d85c9b181c0b02d641dad9100155da9b6",
    },
    image: PinnedFile {
        name: "alpine.erofs",
        size: 4_046_848,
        sha256: "a888c1f750960ab1ddeb08fee267fa848eefe505a98682b7c4647180d7895f95",
    },
    url: "https://github.com/Aditya1404Sal/wasmkernel/releases/download/kernels-d972500-d7.1/",
    source: "https://github.com/Aditya1404Sal/wasmkernel/releases/tag/kernels-d972500-d7.1",
};

/// The pinned set R (`d972500+d7.1+wkcpu.2+vdso.2+fence.1`): set Q plus the lane's kernel
/// support, a vDSO and kept fences; a test keeps its values.
pub const SET_R: PinnedSet = PinnedSet {
    version: "d972500+d7.1+wkcpu.2+vdso.2+fence.1",
    kernel: PinnedFile {
        name: "smp.wasm",
        size: 12_573_368,
        sha256: "ffa97f46e8530b18dd949fd2c2df3ae2519d7ed8e3f4673e2ed754f82998db6c",
    },
    image: PinnedFile {
        name: "alpine.erofs",
        size: 4_046_848,
        sha256: "ec3c3a141b4b0be202b526b9217a7bc2c9cedce99a7ee0764b6913629375ab3c",
    },
    url: "https://github.com/Aditya1404Sal/wasmkernel/releases/download/kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1/",
    source: "https://github.com/Aditya1404Sal/wasmkernel/releases/tag/kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1",
};

const HELP: &str = "or give the files with KernelSet::from_dir";

/// A pinned set from the cache, or fetched, checked and kept there.
#[derive(Clone)]
pub struct Download {
    pin: &'static PinnedSet,
    url: String,
    cache_dir: Option<PathBuf>,
    offline: bool,
    log: Arc<dyn Fn(&str) + Send + Sync>,
}

/// Without the log closure.
impl fmt::Debug for Download {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Download")
            .field("version", &self.pin.version)
            .field("url", &self.url)
            .field("cache_dir", &self.cache_dir)
            .field("offline", &self.offline)
            .finish_non_exhaustive()
    }
}

impl Download {
    /// `SET_R` at its URL. A private repository answers 404 to a download without a token and
    /// `Download` sends none: fetch the files by hand and use `KernelSet::from_dir`.
    pub fn pinned() -> Download {
        Download::of(&SET_R)
    }

    pub fn of(pin: &'static PinnedSet) -> Download {
        Download {
            pin,
            url: pin.url.to_string(),
            cache_dir: None,
            offline: false,
            log: Arc::new(|l| eprintln!("{l}")),
        }
    }

    /// The folder to fetch from; a missing final `/` is added.
    pub fn url(mut self, folder: impl Into<String>) -> Download {
        let mut url = folder.into();
        if !url.ends_with('/') {
            url.push('/');
        }
        self.url = url;
        self
    }

    /// Where the sets are kept, in `sets/<version>`; default: `default_cache_dir()`.
    pub fn cache_dir(mut self, dir: impl Into<PathBuf>) -> Download {
        self.cache_dir = Some(dir.into());
        self
    }

    /// Never open a connection: a file that is not in the cache is an error.
    pub fn offline(mut self, offline: bool) -> Download {
        self.offline = offline;
        self
    }

    /// Where the set's log lines go (the GPL pointer); default: stderr, as the CLI's `[host]` lines.
    pub fn log(mut self, f: impl Fn(&str) + Send + Sync + 'static) -> Download {
        self.log = Arc::new(f);
        self
    }

    #[cfg(test)]
    fn folder(&self) -> &str {
        &self.url
    }

    /// The set from the cache, after fetching what it lacks. A file is used when its record or a
    /// hash says it is the pinned one; a download is renamed into place only when it is.
    pub fn fetch(&self) -> Result<KernelSet, KernelSetError> {
        let pin = self.pin;
        let Some(base) = self.cache_dir.clone().or_else(default_cache_dir) else {
            return Err(KernelSetError::Download(format!(
                "kernel set {}: there is no cache folder; give one with Download::cache_dir",
                pin.version
            )));
        };
        let dir = base.join("sets").join(pin.version);
        safe_dir(&dir).map_err(KernelSetError::Download)?;
        let agent = http::agent(&HttpConfig::default());
        let index = format!("kernel set {}", pin.version);
        let mut announced = false;
        for f in [&pin.kernel, &pin.image] {
            let entry = Entry {
                file: f.name.into(),
                size: f.size,
                sha256: f.sha256.into(),
            };
            let path = dir.join(f.name);
            match cache_state(&path, &entry) {
                Cached::Checked => {
                    // A download that was killed leaves a part even when another run has the file.
                    remove_leftovers(&path, PART);
                    continue;
                }
                Cached::Missing => {}
                Cached::Failed(ino) => remove_if_still(&path, ino),
            }
            if self.offline {
                return Err(KernelSetError::Offline(format!(
                    "{index}: {} is not in {} and the download is offline",
                    f.name,
                    dir.display()
                )));
            }
            if !announced {
                announced = true;
                (self.log)(&format!(
                    "{index} (kernel GPL-2.0-only): source: {}",
                    pin.source
                ));
            }
            let url = format!("{}{}", self.url, f.name);
            download(&agent, &url, &path, &entry, &index, HELP)
                .map_err(KernelSetError::Download)?;
        }
        let mut set = KernelSet::new(
            dir.join(pin.kernel.name),
            pin.kernel.sha256,
            dir.join(pin.image.name),
            pin.image.sha256,
        )?;
        set.version = Some(pin.version);
        Ok(set)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::release::{hex, tests::names};
    use crate::testdir::TempDir;
    use crate::testhttp::{Reply, Server, img};
    use sha2::{Digest, Sha256};
    use std::fs;
    use std::os::unix::fs::{FileExt, MetadataExt};
    use std::path::Path;
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, SystemTime};

    fn sha(b: &[u8]) -> String {
        hex(&Sha256::digest(b))
    }

    #[test]
    fn pinned_names_set_r() {
        let d = format!("{:?}", Download::pinned());
        assert!(
            d.contains(r#"version: "d972500+d7.1+wkcpu.2+vdso.2+fence.1""#),
            "{d}"
        );
    }

    #[test]
    fn a_download_prints_its_set_and_folder_without_the_log() {
        let d = Download::pinned()
            .url("http://x/k")
            .cache_dir("/c")
            .offline(true);
        let want = r#"Download { version: "d972500+d7.1+wkcpu.2+vdso.2+fence.1", url: "http://x/k/", cache_dir: Some("/c"), offline: true, .. }"#;
        assert_eq!(format!("{d:?}"), want);
    }

    fn kernel() -> Vec<u8> {
        img(64 << 10)
    }

    fn image() -> Vec<u8> {
        img(32 << 10).into_iter().rev().collect()
    }

    fn leak(s: String) -> &'static str {
        Box::leak(s.into_boxed_str())
    }

    /// A pin of the two byte strings, named as set Q's files.
    fn pin_of(kernel: &[u8], image: &[u8]) -> &'static PinnedSet {
        Box::leak(Box::new(PinnedSet {
            version: "test+1",
            kernel: PinnedFile {
                name: "smp.wasm",
                size: kernel.len() as u64,
                sha256: leak(sha(kernel)),
            },
            image: PinnedFile {
                name: "alpine.erofs",
                size: image.len() as u64,
                sha256: leak(sha(image)),
            },
            url: "http://127.0.0.1:1/",
            source: "https://example.test/source",
        }))
    }

    fn pin() -> &'static PinnedSet {
        pin_of(&kernel(), &image())
    }

    fn files(k: Vec<u8>, i: Vec<u8>) -> Vec<(String, Vec<u8>)> {
        vec![("smp.wasm".into(), k), ("alpine.erofs".into(), i)]
    }

    fn server(replies: &[(usize, Reply)]) -> Server {
        Server::files(files(kernel(), image()), replies)
    }

    fn download(s: &Server, dir: &TempDir) -> Download {
        Download::of(pin())
            .url(s.origin())
            .cache_dir(dir.cache())
            .log(|_| {})
    }

    fn set_dir(dir: &TempDir) -> std::path::PathBuf {
        dir.cache().join("sets/test+1")
    }

    fn paths(s: &Server) -> Vec<String> {
        s.log().into_iter().map(|e| e.path).collect()
    }

    #[test]
    fn set_q_names_its_release() {
        assert_eq!(
            SET_Q.url,
            "https://github.com/Aditya1404Sal/wasmkernel/releases/download/kernels-d972500-d7.1/"
        );
        assert_eq!(
            SET_Q.source,
            "https://github.com/Aditya1404Sal/wasmkernel/releases/tag/kernels-d972500-d7.1"
        );
    }

    #[test]
    fn set_q_equals_kernel_sha256sums() {
        let sums = include_str!("../../../kernel/SHA256SUMS");
        for (f, size) in [(&SET_Q.kernel, 12_465_696), (&SET_Q.image, 4_046_848)] {
            assert!(
                sums.lines()
                    .any(|l| l == format!("{}  {}", f.sha256, f.name)),
                "{} is not in kernel/SHA256SUMS",
                f.name
            );
            assert_eq!(f.size, size);
        }
        assert_eq!(
            SET_Q.kernel.sha256,
            "60f39e69e5b2fbb5c63b7f81c67da75d85c9b181c0b02d641dad9100155da9b6"
        );
        assert_eq!(
            SET_Q.image.sha256,
            "a888c1f750960ab1ddeb08fee267fa848eefe505a98682b7c4647180d7895f95"
        );
        assert_eq!(SET_Q.version, "d972500+d7.1");
    }

    #[test]
    fn set_r_names_its_release() {
        assert_eq!(
            SET_R.url,
            "https://github.com/Aditya1404Sal/wasmkernel/releases/download/kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1/"
        );
        assert_eq!(
            SET_R.source,
            "https://github.com/Aditya1404Sal/wasmkernel/releases/tag/kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1"
        );
    }

    #[test]
    fn set_r_equals_kernel_sha256sums_r() {
        let sums = include_str!("../../../kernel/SHA256SUMS.R");
        for (f, size) in [(&SET_R.kernel, 12_573_368), (&SET_R.image, 4_046_848)] {
            assert!(
                sums.lines()
                    .any(|l| l == format!("{}  {}", f.sha256, f.name)),
                "{} is not in kernel/SHA256SUMS.R",
                f.name
            );
            assert_eq!(f.size, size);
        }
        assert_eq!(
            SET_R.kernel.sha256,
            "ffa97f46e8530b18dd949fd2c2df3ae2519d7ed8e3f4673e2ed754f82998db6c"
        );
        assert_eq!(
            SET_R.image.sha256,
            "ec3c3a141b4b0be202b526b9217a7bc2c9cedce99a7ee0764b6913629375ab3c"
        );
        assert_eq!(SET_R.version, "d972500+d7.1+wkcpu.2+vdso.2+fence.1");
    }

    fn write_set(dir: &Path, sums: &str) {
        fs::write(dir.join("smp.wasm"), kernel()).unwrap();
        fs::write(dir.join("alpine.erofs"), image()).unwrap();
        fs::write(dir.join("SHA256SUMS"), sums).unwrap();
    }

    #[test]
    fn from_dir_names_the_pinned_set() {
        let dir = TempDir::new();
        let q = format!(
            "{}  smp.wasm\n{}  alpine.erofs\n",
            SET_Q.kernel.sha256, SET_Q.image.sha256
        );
        write_set(&dir.0, &q);
        let set = KernelSet::from_dir(&dir.0).unwrap();
        assert_eq!(set.version(), Some("d972500+d7.1"));
        let r = format!(
            "{}  smp.wasm\n{}  alpine.erofs\n",
            SET_R.kernel.sha256, SET_R.image.sha256
        );
        write_set(&dir.0, &r);
        let set = KernelSet::from_dir(&dir.0).unwrap();
        assert_eq!(set.version(), Some("d972500+d7.1+wkcpu.2+vdso.2+fence.1"));
        let p = "dc80cbf124e081ebce5d874739050a407d0c92cedf3837fa79a8a10539b40942  smp.wasm\n\
                 e0a744178498fb00c1db690867447adc3a0bcdb0e47f83249ed30d9a1472a024  alpine.erofs\n";
        write_set(&dir.0, p);
        assert_eq!(KernelSet::from_dir(&dir.0).unwrap().version(), None);
    }

    #[test]
    fn from_dir_reads_its_sha256sums() {
        let dir = TempDir::new();
        let (k, i) = (sha(&kernel()), sha(&image()));
        write_set(&dir.0, &format!("{k}  smp.wasm\n{i}  alpine.erofs\n"));
        let set = KernelSet::from_dir(&dir.0).unwrap();
        assert_eq!(set.kernel(), dir.0.join("smp.wasm"));
        assert_eq!(set.image(), dir.0.join("alpine.erofs"));
        assert_eq!((set.kernel_sha256(), set.image_sha256()), (&*k, &*i));
        assert_eq!(set.version(), None);
        set.verify().unwrap();
        write_set(&dir.0, &format!("{k}  smp.wasm\n"));
        let e = KernelSet::from_dir(&dir.0).unwrap_err();
        assert!(matches!(e, KernelSetError::Invalid(_)), "{e:?}");
        assert!(e.to_string().contains("does not list alpine.erofs"), "{e}");
    }

    #[test]
    fn verify_names_the_file_and_both_hashes() {
        let dir = TempDir::new();
        write_set(&dir.0, "");
        let (k, i) = (dir.0.join("smp.wasm"), dir.0.join("alpine.erofs"));
        let wrong = "0".repeat(64);
        let set = KernelSet::new(&k, &wrong, &i, &sha(&image())).unwrap();
        let e = set.verify().unwrap_err();
        let KernelSetError::Mismatch { file, got, want } = &e else {
            panic!("{e:?}");
        };
        assert_eq!((file, got, want), (&k, &sha(&kernel()), &wrong));
        let text = e.to_string();
        for part in [k.display().to_string(), sha(&kernel()), wrong] {
            assert!(text.contains(&part), "{text}");
        }
    }

    #[test]
    fn a_bad_hash_form_is_invalid() {
        let dir = TempDir::new();
        write_set(&dir.0, "");
        let (k, i) = (dir.0.join("smp.wasm"), dir.0.join("alpine.erofs"));
        let e = KernelSet::new(&k, "ABC", &i, &sha(&image())).unwrap_err();
        assert!(matches!(e, KernelSetError::Invalid(_)), "{e:?}");
        assert!(
            e.to_string()
                .contains("sha256 must be 64 lowercase hex digits"),
            "{e}"
        );
        let upper = sha(&image()).to_uppercase();
        assert!(KernelSet::new(&k, &sha(&kernel()), &i, &upper).is_err());
    }

    #[test]
    fn fetch_keeps_both_files_with_their_records() {
        let (dir, s) = (TempDir::new(), server(&[]));
        let set = download(&s, &dir).fetch().unwrap();
        let folder = set_dir(&dir);
        assert_eq!(set.kernel(), folder.join("smp.wasm"));
        assert_eq!(set.image(), folder.join("alpine.erofs"));
        assert_eq!(set.version(), Some("test+1"));
        assert_eq!(
            names(&folder),
            [
                "alpine.erofs",
                "alpine.erofs.verified",
                "smp.wasm",
                "smp.wasm.verified"
            ]
        );
        let mode = |p: &Path| fs::metadata(p).unwrap().mode() & 0o777;
        assert_eq!(mode(&folder), 0o700);
        for f in names(&folder) {
            assert_eq!(mode(&folder.join(&f)), 0o600, "{f}");
        }
        set.verify().unwrap();
        assert_eq!(fs::read(set.kernel()).unwrap(), kernel());
    }

    #[test]
    fn a_cached_fetch_makes_no_request() {
        let (dir, s) = (TempDir::new(), server(&[]));
        let d = download(&s, &dir);
        d.fetch().unwrap();
        assert_eq!(paths(&s), ["/smp.wasm", "/alpine.erofs"]);
        drop(s);
        let set = d.fetch().unwrap();
        set.verify().unwrap();
    }

    #[test]
    fn a_flipped_byte_is_refused_and_nothing_is_kept() {
        let mut bad = kernel();
        bad[1000] ^= 1;
        let (dir, s) = (
            TempDir::new(),
            Server::files(files(bad.clone(), image()), &[]),
        );
        let e = download(&s, &dir).fetch().unwrap_err();
        let text = e.to_string();
        let url = format!("{}/smp.wasm", s.origin());
        assert!(matches!(e, KernelSetError::Download(_)), "{e:?}");
        assert!(text.contains(&url), "{text}");
        let got = format!("got {} bytes with SHA-256 {}", bad.len(), sha(&bad));
        assert!(text.contains(&got), "{text}");
        assert!(text.contains(&sha(&kernel())), "{text}");
        assert_eq!(names(&set_dir(&dir)), Vec::<String>::new());
    }

    #[test]
    fn a_wrong_size_is_refused() {
        let mut longer = kernel();
        longer.push(0);
        let mut shorter = kernel();
        shorter.pop();
        let n = kernel().len();
        for (bytes, want) in [
            (longer, "got more than ".to_string()),
            (shorter, format!("got {} bytes", n - 1)),
        ] {
            let (dir, s) = (TempDir::new(), Server::files(files(bytes, image()), &[]));
            let e = download(&s, &dir).fetch().unwrap_err();
            assert!(e.to_string().contains(&want), "{e}");
            assert_eq!(names(&set_dir(&dir)), Vec::<String>::new());
        }
    }

    #[test]
    fn offline_with_an_empty_cache_names_the_folder() {
        let (dir, s) = (TempDir::new(), server(&[]));
        let e = download(&s, &dir).offline(true).fetch().unwrap_err();
        assert!(matches!(e, KernelSetError::Offline(_)), "{e:?}");
        let text = e.to_string();
        assert!(
            text.contains(&set_dir(&dir).display().to_string()),
            "{text}"
        );
        assert!(
            text.contains("kernel set test+1: smp.wasm is not in "),
            "{text}"
        );
        assert!(text.ends_with("and the download is offline"), "{text}");
        assert!(s.log().is_empty());
    }

    #[test]
    fn a_changed_cached_file_is_fetched_again() {
        let (dir, s) = (TempDir::new(), server(&[]));
        let d = download(&s, &dir);
        d.fetch().unwrap();
        let file = set_dir(&dir).join("smp.wasm");
        let h = fs::OpenOptions::new().write(true).open(&file).unwrap();
        h.write_all_at(&[kernel()[1000] ^ 1], 1000).unwrap();
        h.set_modified(SystemTime::now() + Duration::from_secs(10))
            .unwrap();
        drop(h);
        assert!(d.clone().offline(true).fetch().is_err());
        let before = s.log().len();
        let set = d.fetch().unwrap();
        assert_eq!(paths(&s)[before..], ["/smp.wasm"]);
        assert_eq!(fs::read(set.kernel()).unwrap(), kernel());
        set.verify().unwrap();
    }

    #[test]
    fn the_gpl_line_is_logged_once() {
        let (dir, s) = (TempDir::new(), server(&[]));
        let lines = Arc::new(Mutex::new(Vec::new()));
        let l = lines.clone();
        let d = download(&s, &dir).log(move |t| l.lock().unwrap().push(t.to_string()));
        d.fetch().unwrap();
        d.fetch().unwrap();
        assert_eq!(
            *lines.lock().unwrap(),
            ["kernel set test+1 (kernel GPL-2.0-only): source: https://example.test/source"]
        );
    }

    #[test]
    fn a_broken_download_keeps_nothing() {
        let (dir, s) = (TempDir::new(), server(&[(0, Reply::Short)]));
        let e = download(&s, &dir).fetch().unwrap_err();
        let url = format!("{}/smp.wasm", s.origin());
        let text = e.to_string();
        assert!(text.contains(&url) && text.contains("broke off"), "{text}");
        assert_eq!(names(&set_dir(&dir)), Vec::<String>::new());
        let s = server(&[]);
        let set = download(&s, &dir).fetch().unwrap();
        set.verify().unwrap();
    }

    #[test]
    fn url_gets_a_final_slash() {
        let d = Download::pinned()
            .url("http://x.test/a")
            .url("http://x.test/b/");
        assert_eq!(d.folder(), "http://x.test/b/");
        let d = Download::pinned().url("http://x.test/a");
        assert_eq!(d.folder(), "http://x.test/a/");
    }

    #[test]
    #[ignore = "F10: prints the fetch numbers"]
    fn fetch_numbers() {
        let median = |mut v: Vec<u128>| {
            v.sort_unstable();
            v[v.len() / 2]
        };
        let ms = |f: &mut dyn FnMut()| {
            let t = std::time::Instant::now();
            f();
            t.elapsed().as_millis()
        };
        let (mut fetch, mut cached, mut rehash) = (vec![], vec![], vec![]);
        for _ in 0..5 {
            let (dir, s) = (TempDir::new(), server(&[]));
            let d = download(&s, &dir);
            fetch.push(ms(&mut || {
                d.fetch().unwrap();
            }));
            cached.push(ms(&mut || {
                d.fetch().unwrap();
            }));
            for n in names(&set_dir(&dir))
                .iter()
                .filter(|n| n.ends_with(".verified"))
            {
                fs::remove_file(set_dir(&dir).join(n)).unwrap();
            }
            rehash.push(ms(&mut || {
                d.fetch().unwrap();
            }));
        }
        eprintln!(
            "F10 fetch={} cached={} rehash={}",
            median(fetch),
            median(cached),
            median(rehash)
        );
    }
}
