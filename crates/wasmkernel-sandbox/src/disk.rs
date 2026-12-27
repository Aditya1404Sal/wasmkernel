// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The data disks: the template, the sized base disk's source file, and the clone every sandbox
//! starts on. A disk is an image and its sidecar `<image>.kwsnap`; they always go together.

use std::fs::{self, File, FileTimes};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use flate2::read::GzDecoder;
use sha2::{Digest, Sha256};

use crate::slot::lock;

/// A 1 GiB ext4, label `kwdata`, as gzipped kwsparse; the guest grows it to the disk's size.
const TEMPLATE: &[u8] = include_bytes!("../assets/kwdata-1g.kwsparse.gz");
/// The kwsparse header: the magic, then the disk's size in bytes as u64 LE at 8..16.
const SIZE_AT: std::ops::Range<usize> = 8..16;
/// The most the gunzipped template may take; its real size is 656,664 bytes.
const MAX_PLAIN: u64 = 16 << 20;

/// A test hook: folders where the next step it guards fails, each once. Unarmed, a check is one
/// atomic load.
pub struct FailHook {
    armed: AtomicUsize,
    dirs: Mutex<Vec<PathBuf>>,
}

/// Makes the next disk copy into a folder fail (`testing::FAIL_DISK_CLONE`).
pub static FAIL_DISK_CLONE: FailHook = FailHook::new();

impl FailHook {
    pub(crate) const fn new() -> FailHook {
        FailHook {
            armed: AtomicUsize::new(0),
            dirs: Mutex::new(Vec::new()),
        }
    }

    /// The next guarded step on a path under `dir` fails, once.
    pub fn arm(&self, dir: &Path) {
        lock(&self.dirs).push(dir.to_path_buf());
        self.armed.fetch_add(1, Ordering::Release);
    }

    /// True while an arm for `dir` waits for its step.
    pub fn armed(&self, dir: &Path) -> bool {
        lock(&self.dirs).iter().any(|d| d == dir)
    }

    /// True, once per arm, for a step on `at` under an armed folder.
    pub(crate) fn fires(&self, at: &Path) -> bool {
        if self.armed.load(Ordering::Acquire) == 0 {
            return false;
        }
        let mut dirs = lock(&self.dirs);
        let Some(i) = dirs.iter().position(|dir| at.starts_with(dir)) else {
            return false;
        };
        dirs.swap_remove(i);
        self.armed.fetch_sub(1, Ordering::Release);
        true
    }
}

/// SHA-256 hex of the embedded template, for the base key.
pub(crate) fn template_sha256() -> String {
    Sha256::digest(TEMPLATE)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn invalid(text: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, text.into())
}

/// `<image>.kwsnap`.
fn sidecar(image: &Path) -> PathBuf {
    let mut name = image.as_os_str().to_owned();
    name.push(".kwsnap");
    PathBuf::from(name)
}

/// Writes the plain kwsparse template at `path`, with its disk size set to `mib` MiB. The
/// machine creates the sparse image from it (`DataArg::template`), and the guest grows the file
/// system to the size.
pub(crate) fn make(path: &Path, mib: u32) -> io::Result<()> {
    let mut plain = Vec::new();
    GzDecoder::new(TEMPLATE)
        .take(MAX_PLAIN)
        .read_to_end(&mut plain)?;
    let size = plain
        .get(SIZE_AT)
        .and_then(|b| <[u8; 8]>::try_from(b).ok())
        .map(u64::from_le_bytes)
        .ok_or_else(|| invalid("the data disk template is too short"))?;
    let want = u64::from(mib) << 20;
    if want < size {
        return Err(invalid(format!(
            "a data disk of {mib} MiB is below the template's {} MiB",
            size >> 20
        )));
    }
    if let Some(field) = plain.get_mut(SIZE_AT) {
        field.copy_from_slice(&want.to_le_bytes());
    }
    fs::write(path, plain)
}

/// Copies `from` to `to` without writing its zero chunks: they stay holes. Unused on macOS, where
/// the copy is a clone, but built and tested everywhere.
#[cfg_attr(target_os = "macos", allow(dead_code))]
fn sparse_copy(from: &Path, to: &Path) -> io::Result<()> {
    const CHUNK: usize = 1 << 20;
    /// ext4's block: a smaller step saves nothing, a larger one stores zeros around small blocks.
    const BLOCK: usize = 4096;
    let is_zero = |b: &[u8]| b.iter().all(|b| *b == 0);
    let mut src = File::open(from)?;
    let mut dst = File::create(to)?;
    let mut buf = vec![0u8; CHUNK];
    loop {
        let mut got = 0;
        while got < CHUNK {
            match src.read(&mut buf[got..])? {
                0 => break,
                n => got += n,
            }
        }
        if got == 0 {
            break;
        }
        // Neighbouring blocks of one kind go in one seek or one write.
        let mut at = 0;
        while at < got {
            let zero = is_zero(&buf[at..got.min(at + BLOCK)]);
            let mut end = got.min(at + BLOCK);
            while end < got && is_zero(&buf[end..got.min(end + BLOCK)]) == zero {
                end = got.min(end + BLOCK);
            }
            if zero {
                dst.seek(SeekFrom::Current((end - at) as i64))?;
            } else {
                dst.write_all(&buf[at..end])?;
            }
            at = end;
        }
        if got < CHUNK {
            break;
        }
    }
    dst.set_len(src.metadata()?.len())
}

/// How `copy_file` copied a file.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Copied {
    /// A copy-on-write clone.
    Clone,
    /// A copy that keeps the holes of the source.
    #[cfg_attr(target_os = "macos", allow(dead_code))]
    Sparse,
}

/// The copy of one file: an APFS clone on macOS; on Linux a clone (`FICLONE`) where the file
/// system can, as XFS and Btrfs can, else a sparse copy; a sparse copy elsewhere.
#[cfg(target_os = "macos")]
pub(crate) fn copy_file(from: &Path, to: &Path) -> io::Result<Copied> {
    fs::copy(from, to).map(|_| Copied::Clone)
}

#[cfg(target_os = "linux")]
pub(crate) fn copy_file(from: &Path, to: &Path) -> io::Result<Copied> {
    let source = File::open(from)?;
    if wasmkernel::ficlone(&source, &File::create(to)?)? {
        return Ok(Copied::Clone);
    }
    sparse_copy(from, to).map(|()| Copied::Sparse)
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
pub(crate) fn copy_file(from: &Path, to: &Path) -> io::Result<Copied> {
    sparse_copy(from, to).map(|()| Copied::Sparse)
}

/// Copies `from` to `to` through a temporary name and a rename, and gives the copy the source's
/// modification time: a restore checks it to the nanosecond.
fn clone_one(from: &Path, to: &Path) -> io::Result<()> {
    static N: AtomicU64 = AtomicU64::new(0);
    let name = to.file_name().unwrap_or_default().to_string_lossy();
    let n = N.fetch_add(1, Ordering::Relaxed);
    let tmp = to.with_file_name(format!(".{name}.{}.{n}.tmp", std::process::id()));
    let done = (|| {
        copy_file(from, &tmp)?;
        let mtime = fs::metadata(from)?.modified()?;
        let copy = fs::OpenOptions::new().write(true).open(&tmp)?;
        copy.set_times(FileTimes::new().set_modified(mtime))?;
        drop(copy);
        fs::rename(&tmp, to)
    })();
    if done.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    done
}

/// Clones the disk `from` and its sidecar to `to`; the sidecar goes last, so a failure leaves a
/// copy that restores nothing rather than a pair that does.
pub(crate) fn clone(from: &Path, to: &Path) -> io::Result<()> {
    if FAIL_DISK_CLONE.fires(to) {
        return Err(io::Error::other("a test hook failed the copy"));
    }
    clone_one(from, to)?;
    if let Err(e) = clone_one(&sidecar(from), &sidecar(to)) {
        let _ = fs::remove_file(to);
        return Err(e);
    }
    Ok(())
}

/// Moves the disk `from` and its sidecar to `to`; a move keeps the modification time a restore
/// checks. The sidecar goes last: when it cannot move, the disk moves back.
pub(crate) fn rename(from: &Path, to: &Path) -> io::Result<()> {
    fs::rename(from, to)?;
    if let Err(e) = fs::rename(sidecar(from), sidecar(to)) {
        let _ = fs::rename(to, from);
        return Err(e);
    }
    Ok(())
}

/// Syncs the disk and its sidecar to the host's storage.
pub(crate) fn sync(path: &Path) -> io::Result<()> {
    for file in [path.to_path_buf(), sidecar(path)] {
        File::open(&file)?.sync_all()?;
    }
    Ok(())
}

/// True when the disk and its sidecar are both there.
pub(crate) fn exists(path: &Path) -> bool {
    path.is_file() && sidecar(path).is_file()
}

/// True when the disk or its sidecar is there.
pub(crate) fn taken(path: &Path) -> bool {
    path.symlink_metadata().is_ok() || sidecar(path).symlink_metadata().is_ok()
}

/// Removes the disk and its sidecar; a missing file is fine.
pub(crate) fn remove(path: &Path) {
    for file in [path.to_path_buf(), sidecar(path)] {
        if let Err(e) = fs::remove_file(&file)
            && e.kind() != io::ErrorKind::NotFound
        {
            tracing::warn!("the disk file {} was not removed: {e}", file.display());
        }
    }
}

/// What the file takes on the host: its allocated blocks, not its length.
pub(crate) fn allocated_bytes(path: &Path) -> io::Result<u64> {
    Ok(File::open(path)?.metadata()?.blocks() * 512)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dir(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("wks-disk-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn make_patches_the_size_and_keeps_the_rest() {
        let d = dir("make");
        let (a, b) = (d.join("a.kwsparse"), d.join("b.kwsparse"));
        make(&a, 1024).unwrap();
        make(&b, 4096).unwrap();
        let (a, b) = (fs::read(a).unwrap(), fs::read(b).unwrap());
        assert_eq!(&a[..8], b"KWSPARS1");
        assert_eq!(a[SIZE_AT], (1u64 << 30).to_le_bytes()[..]);
        assert_eq!(b[SIZE_AT], (4u64 << 30).to_le_bytes()[..]);
        assert_eq!(a[16..], b[16..]);
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn make_refuses_a_size_below_the_template() {
        let d = dir("below");
        let e = make(&d.join("x"), 1023).unwrap_err();
        assert!(
            e.to_string().contains("below the template's 1024 MiB"),
            "{e}"
        );
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn clone_keeps_content_and_mtime_of_both_files() {
        let d = dir("clone");
        let (src, dst) = (d.join("s.kwdisk"), d.join("d.kwdisk"));
        fs::write(&src, b"disk").unwrap();
        fs::write(sidecar(&src), b"{\"uid\":\"x\",\"gen\":1}").unwrap();
        // Later than the files' own times: a copy that is not stamped cannot match by chance.
        let old = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::new(1_700_000_000, 123);
        for f in [src.clone(), sidecar(&src)] {
            let h = fs::OpenOptions::new().write(true).open(f).unwrap();
            h.set_times(FileTimes::new().set_modified(old)).unwrap();
        }
        clone(&src, &dst).unwrap();
        assert_eq!(fs::read(&dst).unwrap(), b"disk");
        assert_eq!(
            fs::read(sidecar(&dst)).unwrap(),
            fs::read(sidecar(&src)).unwrap()
        );
        for f in [&dst, &sidecar(&dst)] {
            assert_eq!(fs::metadata(f).unwrap().modified().unwrap(), old);
        }
        assert_eq!(
            fs::read_dir(&d).unwrap().count(),
            4,
            "no temporary file is left"
        );
        fs::write(&dst, b"changed").unwrap();
        assert_eq!(fs::read(&src).unwrap(), b"disk");
        remove(&dst);
        remove(&dst);
        assert!(!dst.exists() && !sidecar(&dst).exists());
        assert!(src.exists());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn sparse_copy_keeps_holes_and_content() {
        let d = dir("sparse");
        let (src, dst) = (d.join("src"), d.join("dst"));
        let f = File::create(&src).unwrap();
        f.set_len(64 << 20).unwrap();
        std::os::unix::fs::FileExt::write_all_at(&f, &vec![0xa5; 1 << 20], 32 << 20).unwrap();
        let old = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::new(1_700_000_000, 456);
        f.set_times(FileTimes::new().set_modified(old)).unwrap();
        drop(f);
        sparse_copy(&src, &dst).unwrap();
        let mtime = fs::metadata(&src).unwrap().modified().unwrap();
        let copy = fs::OpenOptions::new().write(true).open(&dst).unwrap();
        copy.set_times(FileTimes::new().set_modified(mtime))
            .unwrap();
        drop(copy);
        assert!(
            fs::read(&src).unwrap() == fs::read(&dst).unwrap(),
            "bytes differ"
        );
        assert!(allocated_bytes(&dst).unwrap() < 4 << 20);
        assert_eq!(fs::metadata(&dst).unwrap().modified().unwrap(), old);
        let _ = fs::remove_dir_all(&d);
    }

    /// A new ext4 has a few small blocks far apart; each must not cost the copy a whole read.
    #[test]
    fn sparse_copy_of_small_blocks_far_apart_stays_small() {
        let d = dir("sparse-blocks");
        let (src, dst) = (d.join("src"), d.join("dst"));
        let f = File::create(&src).unwrap();
        f.set_len((64 << 20) + 100).unwrap();
        let put = |at: u64, bytes: &[u8]| {
            std::os::unix::fs::FileExt::write_all_at(&f, bytes, at).unwrap();
        };
        for mib in (0..64).step_by(4) {
            put((mib << 20) + (300 << 10), &[7; 4096]);
        }
        put((64 << 20) + 99, &[9]);
        drop(f);
        sparse_copy(&src, &dst).unwrap();
        assert!(
            fs::read(&src).unwrap() == fs::read(&dst).unwrap(),
            "bytes differ"
        );
        let (from, to) = (
            allocated_bytes(&src).unwrap(),
            allocated_bytes(&dst).unwrap(),
        );
        assert!(to <= from + (1 << 20), "{to} against {from}");
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn clone_without_a_sidecar_fails_and_leaves_nothing() {
        let d = dir("nosidecar");
        let (src, dst) = (d.join("s"), d.join("d"));
        fs::write(&src, b"disk").unwrap();
        assert!(clone(&src, &dst).is_err());
        assert!(!dst.exists());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn rename_moves_both_files_and_keeps_their_times() {
        let d = dir("rename");
        let (src, dst) = (d.join("s.kwdisk"), d.join("d.kwdisk"));
        fs::write(&src, b"disk").unwrap();
        fs::write(sidecar(&src), b"{}").unwrap();
        let old = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::new(1_700_000_000, 789);
        let h = fs::OpenOptions::new().write(true).open(&src).unwrap();
        h.set_times(FileTimes::new().set_modified(old)).unwrap();
        drop(h);
        assert!(taken(&src) && !taken(&dst));
        rename(&src, &dst).unwrap();
        sync(&dst).unwrap();
        assert!(!taken(&src) && exists(&dst));
        assert_eq!(fs::metadata(&dst).unwrap().modified().unwrap(), old);
        // Without its sidecar the disk stays where it was.
        fs::remove_file(sidecar(&dst)).unwrap();
        assert!(rename(&dst, &src).is_err());
        assert!(dst.is_file() && !src.exists());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_copy_into_an_armed_folder_fails_once() {
        let d = dir("armed");
        let (src, dst) = (d.join("s"), d.join("sub").join("d"));
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::write(&src, b"disk").unwrap();
        fs::write(sidecar(&src), b"{}").unwrap();
        FAIL_DISK_CLONE.arm(&d.join("sub"));
        assert!(FAIL_DISK_CLONE.armed(&d.join("sub")));
        assert!(
            clone(&src, &d.join("other")).is_ok(),
            "a copy elsewhere fails"
        );
        assert!(clone(&src, &dst).is_err());
        assert!(!FAIL_DISK_CLONE.armed(&d.join("sub")));
        assert!(!dst.exists());
        clone(&src, &dst).unwrap();
        assert_eq!(fs::read(&dst).unwrap(), b"disk");
        let _ = fs::remove_dir_all(&d);
    }

    /// The file system of `dir`, as `stat -f -c %T` names it on Linux.
    #[cfg(target_os = "linux")]
    fn fs_type(dir: &Path) -> String {
        let out = std::process::Command::new("stat")
            .args(["-f", "-c", "%T"])
            .arg(dir)
            .output()
            .unwrap();
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    /// In the test's temporary folder (in the Linux container, on its volume) and in a tmpfs,
    /// which has no `FICLONE`.
    #[test]
    fn a_clone_keeps_content_on_any_file_system() {
        let mut dirs = vec![dir("anyfs")];
        if cfg!(target_os = "linux") && Path::new("/dev/shm").is_dir() {
            let shm = Path::new("/dev/shm").join(format!("wks-disk-anyfs-{}", std::process::id()));
            let _ = fs::remove_dir_all(&shm);
            fs::create_dir_all(&shm).unwrap();
            dirs.push(shm);
        }
        for d in dirs {
            let (src, dst) = (d.join("s.kwdisk"), d.join("d.kwdisk"));
            let f = File::create(&src).unwrap();
            f.set_len(16 << 20).unwrap();
            std::os::unix::fs::FileExt::write_all_at(&f, &[0x5a; 1 << 20], 8 << 20).unwrap();
            drop(f);
            let copied = copy_file(&src, &dst).unwrap();
            assert!(
                fs::read(&src).unwrap() == fs::read(&dst).unwrap(),
                "{}",
                d.display()
            );
            // The holes of the source stay holes (APFS may fill them in the source already).
            let (have, got) = (
                allocated_bytes(&src).unwrap(),
                allocated_bytes(&dst).unwrap(),
            );
            assert!(got <= have + (1 << 20), "{}: {got} > {have}", d.display());
            #[cfg(target_os = "linux")]
            {
                let kind = fs_type(&d);
                println!("COPY {}: {kind}: {copied:?}", d.display());
                match kind.as_str() {
                    "btrfs" | "xfs" => assert_eq!(copied, Copied::Clone, "{kind}"),
                    "tmpfs" => assert_eq!(copied, Copied::Sparse, "{kind}"),
                    _ => {}
                }
            }
            #[cfg(target_os = "macos")]
            assert_eq!(copied, Copied::Clone);
            let _ = fs::remove_dir_all(&d);
        }
    }

    #[test]
    fn allocated_bytes_counts_blocks_not_length() {
        let d = dir("alloc");
        let f = d.join("sparse");
        File::create(&f).unwrap().set_len(64 << 20).unwrap();
        assert!(allocated_bytes(&f).unwrap() < 1 << 20);
        let _ = fs::remove_dir_all(&d);
    }
}
