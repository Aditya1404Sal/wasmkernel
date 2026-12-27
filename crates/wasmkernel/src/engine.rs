// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The engine settings and the compile cache of the kernel.

use std::collections::BTreeMap;
use std::fs::File;
use std::hash::{Hash, Hasher};
use std::io::{self, Read, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard, PoisonError};

use sha2::{Digest, Sha256};

use crate::tmpfile::Temp;

/// Wasm stack 1 MiB, fiber stack 4 MiB, Cranelift at speed, no native unwind info (it cost
/// macOS about 150 ms at exit). Wasm backtraces keep wasmtime's default of 20 frames.
pub(crate) fn config() -> wasmtime::Config {
    let mut cfg = wasmtime::Config::new();
    cfg.max_wasm_stack(1 << 20)
        .async_stack_size(4 << 20)
        .cranelift_opt_level(wasmtime::OptLevel::Speed)
        .native_unwind_info(false)
        .shared_memory(true)
        .wasm_wide_arithmetic(true)
        // A GC collection would suspend the fiber outside wasm_switch_to.
        .gc_support(false)
        .wasm_exceptions(false);
    cfg
}

pub(crate) fn euid() -> u32 {
    // SAFETY: geteuid has no preconditions and cannot fail.
    unsafe { libc::geteuid() }
}

/// Ours or root's, and neither the group nor others can write it: a cache that the image of a
/// container brings (root's) is read, and nothing can be written there.
fn trusted(uid: u32, mode: u32) -> bool {
    (uid == euid() || uid == 0) && mode & 0o022 == 0
}

/// Only a real directory (not a symlink) that is trusted is used.
pub(crate) fn dir_is_safe(dir: &Path) -> bool {
    let Ok(md) = std::fs::symlink_metadata(dir) else {
        return false;
    };
    md.is_dir() && trusted(md.uid(), md.mode())
}

/// A cache file is loaded only when it is a regular file (not a symlink) that is trusted.
pub(crate) fn file_is_safe(file: &Path) -> bool {
    std::fs::symlink_metadata(file).is_ok_and(|md| md.is_file() && trusted(md.uid(), md.mode()))
}

/// A file as `fstat` saw it. The same values before and after a read mean that the bytes read
/// are the file's; a change of the file changes one of them.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct FileId {
    path: PathBuf,
    dev: u64,
    ino: u64,
    len: u64,
    mtime: (i64, i64),
    ctime: (i64, i64),
}

impl FileId {
    fn of(path: PathBuf, md: &std::fs::Metadata) -> FileId {
        FileId {
            path,
            dev: md.dev(),
            ino: md.ino(),
            len: md.len(),
            mtime: (md.mtime(), md.mtime_nsec()),
            ctime: (md.ctime(), md.ctime_nsec()),
        }
    }
}

/// Reads the file at `path`; its id too when the file did not change while it was read.
pub(crate) fn read_with_id(path: &Path) -> io::Result<(Vec<u8>, Option<FileId>)> {
    let mut file = File::open(path)?;
    let before = file.metadata()?;
    let mut bytes = Vec::new();
    let _ = bytes.try_reserve_exact(usize::try_from(before.len()).unwrap_or(0));
    file.read_to_end(&mut bytes)?;
    let after = file.metadata()?;
    let id = std::fs::canonicalize(path).ok().and_then(|real| {
        let id = FileId::of(real.clone(), &before);
        let whole = id.len == bytes.len() as u64;
        (whole && id == FileId::of(real, &after)).then_some(id)
    });
    Ok((bytes, id))
}

/// Where a kernel's wasm came from: a file, and whether the bundle's SMP kernel was asked of it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Origin {
    pub(crate) file: FileId,
    pub(crate) smp: bool,
}

/// The files hashed so far, for the tests that count the hashes of their own file.
#[cfg(test)]
pub(crate) static HASHED: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The SHA-256 hex of the wasm of each origin this process has hashed.
static DIGESTS: Mutex<BTreeMap<Origin, String>> = Mutex::new(BTreeMap::new());

/// The SHA-256 hex of `wasm`, which came from `origin`: hashed once per process for an origin.
fn digest(wasm: &[u8], origin: Option<&Origin>) -> String {
    if let Some(known) = origin.and_then(|o| lock(&DIGESTS).get(o).cloned()) {
        return known;
    }
    #[cfg(test)]
    if let Some(o) = origin {
        lock(&HASHED).push(o.file.path.clone());
    }
    let sha: String = Sha256::digest(wasm)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    if let Some(o) = origin {
        lock(&DIGESTS).insert(o.clone(), sha.clone());
    }
    sha
}

fn cache_file(
    engine: &wasmtime::Engine,
    wasm: &[u8],
    origin: Option<&Origin>,
    dir: &Path,
) -> PathBuf {
    let sha = digest(wasm, origin);
    let mut h = std::collections::hash_map::DefaultHasher::new();
    engine.precompile_compatibility_hash().hash(&mut h);
    dir.join(format!("{sha}-{:016x}.cwasm", h.finish()))
}

/// Where `kernel_module` got the kernel's code from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Source {
    /// The cache file.
    Cache,
    /// A compile; stored in the cache when there is one.
    Compiled,
    /// A compile: this cache file was not a regular file of ours, or others could write it.
    Refused(PathBuf),
    /// A compile that the cache could not store, for this reason.
    Unstored(String),
}

/// Compiles the kernel, or loads it from the cache: `<cache_dir>/<sha256 of wasm>-<Engine::precompile_compatibility_hash>.cwasm`.
pub(crate) fn kernel_module(
    engine: &wasmtime::Engine,
    wasm: &[u8],
    origin: Option<&Origin>,
    cache_dir: Option<&Path>,
) -> wasmtime::Result<(wasmtime::Module, Source)> {
    let Some(dir) = cache_dir.filter(|d| dir_is_safe(d)) else {
        return Ok((wasmtime::Module::new(engine, wasm)?, Source::Compiled));
    };
    let file = cache_file(engine, wasm, origin, dir);
    let mut source = Source::Compiled;
    if file_is_safe(&file) {
        // SAFETY: a regular file we own, not writable by others, in a directory we own; written by Module::serialize.
        match unsafe { wasmtime::Module::deserialize_file(engine, &file) } {
            Ok(m) => return Ok((m, Source::Cache)),
            Err(_) => {
                let _ = std::fs::remove_file(&file);
            }
        }
    } else if std::fs::symlink_metadata(&file).is_ok() {
        source = Source::Refused(file.clone());
    }
    let module = wasmtime::Module::new(engine, wasm)?;
    // A failed serialize or write only costs the next start a compile.
    if let Ok(bytes) = module.serialize()
        && let Err(e) = store(&file, &bytes, 0o600)
        && source == Source::Compiled
    {
        source = Source::Unstored(e.to_string());
    }
    Ok((module, source))
}

/// Writes the cache file of `wasm` into `dir`, mode 0644, unless one of that mode loads; its
/// path. For a cache that other uids only read.
pub(crate) fn precompile_into(
    engine: &wasmtime::Engine,
    wasm: &[u8],
    origin: Option<&Origin>,
    dir: &Path,
) -> Result<PathBuf, String> {
    let file = cache_file(engine, wasm, origin, dir);
    let shared = std::fs::symlink_metadata(&file).is_ok_and(|md| md.mode() & 0o777 == 0o644);
    // SAFETY: as in `kernel_module`: a regular file that is trusted, written by Module::serialize.
    if shared
        && file_is_safe(&file)
        && unsafe { wasmtime::Module::deserialize_file(engine, &file) }.is_ok()
    {
        return Ok(file);
    }
    let module = wasmtime::Module::new(engine, wasm).map_err(|e| format!("{e:#}"))?;
    let bytes = module.serialize().map_err(|e| format!("{e:#}"))?;
    store(&file, &bytes, 0o644).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
    Ok(file)
}

/// Writes `file` through a new temporary file of `mode` and a rename, whatever the umask.
pub(crate) fn store(file: &Path, bytes: &[u8], mode: u32) -> io::Result<()> {
    let mut tmp = Temp::new(file, ".tmp-", mode)?;
    tmp.file()
        .set_permissions(std::fs::Permissions::from_mode(mode))?;
    tmp.file().write_all(bytes)?;
    tmp.file().sync_all()?;
    tmp.rename(file)
}

/// The choice of the cache path; a relative or empty `XDG_CACHE_HOME` is ignored, as the XDG spec says.
fn cache_dir_from(xdg: Option<PathBuf>, home: Option<PathBuf>, macos: bool) -> Option<PathBuf> {
    let abs = |p: PathBuf| p.is_absolute().then_some(p);
    let base = match xdg.and_then(abs) {
        Some(x) => x,
        None => {
            let home = home.and_then(abs)?;
            if macos {
                home.join("Library/Caches")
            } else {
                home.join(".cache")
            }
        }
    };
    Some(base.join("wasmkernel"))
}

/// `$XDG_CACHE_HOME/wasmkernel`, else `~/Library/Caches/wasmkernel` (macOS) or `~/.cache/wasmkernel`. None when there is no home. The CLI's compile cache folder.
pub fn default_cache_dir() -> Option<PathBuf> {
    let var = |k: &str| std::env::var_os(k).map(PathBuf::from);
    cache_dir_from(
        var("XDG_CACHE_HOME"),
        var("HOME"),
        cfg!(target_os = "macos"),
    )
}

/// Makes `dir` and its missing parents with mode 0700; an existing one is left as it is.
pub(crate) fn make_cache_dir(dir: &Path) {
    let _ = std::fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(dir);
}

/// Makes `dir` and its missing parents with mode 0755, whatever the umask; an existing one is
/// left as it is.
pub(crate) fn make_shared_dir(dir: &Path) -> io::Result<()> {
    let missing: Vec<&Path> = dir
        .ancestors()
        .take_while(|d| !d.as_os_str().is_empty() && std::fs::symlink_metadata(d).is_err())
        .collect();
    for d in missing.into_iter().rev() {
        match std::fs::DirBuilder::new().mode(0o755).create(d) {
            Ok(()) => std::fs::set_permissions(d, std::fs::Permissions::from_mode(0o755))?,
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};

    use crate::testdir::TempDir;

    fn wasm(v: i32) -> Vec<u8> {
        wat::parse_str(format!(
            r#"(module (func (export "f") (result i32) (i32.const {v})))"#
        ))
        .unwrap()
    }
    fn engine() -> wasmtime::Engine {
        wasmtime::Engine::new(&config()).unwrap()
    }
    /// The file's (inode, mtime): the same after a load that came from it.
    fn stamp(f: &Path) -> (u64, i64, i64) {
        let md = std::fs::symlink_metadata(f).unwrap();
        (md.ino(), md.mtime(), md.mtime_nsec())
    }
    fn mode(f: &Path) -> u32 {
        std::fs::symlink_metadata(f).unwrap().mode() & 0o777
    }
    fn list(d: &Path) -> Vec<String> {
        std::fs::read_dir(d)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect()
    }
    fn call_f(e: &wasmtime::Engine, m: &wasmtime::Module) -> i32 {
        let mut s = wasmtime::Store::new(e, ());
        let i = wasmtime::Instance::new(&mut s, m, &[]).unwrap();
        i.get_typed_func::<(), i32>(&mut s, "f")
            .unwrap()
            .call(&mut s, ())
            .unwrap()
    }

    #[test]
    fn second_load_comes_from_the_cache() {
        let (e, small, t) = (engine(), wasm(7), TempDir::new());
        let dir = t.cache();
        assert_eq!(
            kernel_module(&e, &small, None, Some(&dir)).unwrap().1,
            Source::Compiled
        );
        let files = list(&dir);
        assert_eq!(files.len(), 1);
        assert!(files[0].ends_with(".cwasm"));
        let f = dir.join(&files[0]);
        let before = stamp(&f);
        let (m, source) = kernel_module(&e, &small, None, Some(&dir)).unwrap();
        assert_eq!(call_f(&e, &m), 7);
        assert_eq!(source, Source::Cache);
        assert_eq!(stamp(&f), before, "the file was written again");
        assert_eq!(list(&dir).len(), 1);
    }
    #[test]
    fn a_cache_written_under_umask_002_is_used() {
        let (e, small, t) = (engine(), wasm(9), TempDir::new());
        let dir = t.cache();
        // The cache files never depend on the umask, so this does not disturb the other tests.
        // SAFETY: umask has no preconditions; the old mask is put back right after the call.
        let old = unsafe { libc::umask(0o002) };
        let first = kernel_module(&e, &small, None, Some(&dir));
        // SAFETY: as above.
        unsafe { libc::umask(old) };
        assert_eq!(first.unwrap().1, Source::Compiled);
        let f = dir.join(&list(&dir)[0]);
        assert_eq!(mode(&f), 0o600);
        let before = stamp(&f);
        let (m, source) = kernel_module(&e, &small, None, Some(&dir)).unwrap();
        assert_eq!((call_f(&e, &m), source), (9, Source::Cache));
        assert_eq!(stamp(&f), before, "the file was written again");
    }
    #[test]
    fn a_cache_that_cannot_be_written_still_starts_and_says_why() {
        if euid() == 0 {
            eprintln!("skipped: modes do not stop root");
            return;
        }
        let (e, small, t) = (engine(), wasm(5), TempDir::new());
        let dir = t.cache();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        let (m, source) = kernel_module(&e, &small, None, Some(&dir)).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(call_f(&e, &m), 5);
        assert!(
            matches!(&source, Source::Unstored(why) if why.contains("denied")),
            "{source:?}"
        );
        assert!(list(&dir).is_empty());
    }
    #[test]
    fn a_broken_cache_file_is_replaced() {
        let (e, small, t) = (engine(), wasm(7), TempDir::new());
        let dir = t.cache();
        kernel_module(&e, &small, None, Some(&dir)).unwrap();
        let f = dir.join(&list(&dir)[0]);
        std::fs::write(&f, b"junk").unwrap();
        let (m, source) = kernel_module(&e, &small, None, Some(&dir)).unwrap();
        assert_eq!((call_f(&e, &m), source), (7, Source::Compiled));
        assert_ne!(std::fs::read(&f).unwrap(), b"junk");
        assert_eq!(
            kernel_module(&e, &small, None, Some(&dir)).unwrap().1,
            Source::Cache
        );
    }
    #[test]
    fn another_kernel_gets_another_file() {
        let (e, t) = (engine(), TempDir::new());
        let dir = t.cache();
        let a = kernel_module(&e, &wasm(7), None, Some(&dir)).unwrap().0;
        let b = kernel_module(&e, &wasm(8), None, Some(&dir)).unwrap().0;
        assert_eq!(list(&dir).len(), 2);
        assert_eq!((call_f(&e, &a), call_f(&e, &b)), (7, 8));
    }
    #[test]
    fn a_cache_directory_that_others_can_write_is_not_used() {
        let (e, t) = (engine(), TempDir::new());
        let dir = t.cache();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o777)).unwrap();
        let (m, source) = kernel_module(&e, &wasm(7), None, Some(&dir)).unwrap();
        assert_eq!((call_f(&e, &m), source), (7, Source::Compiled));
        assert!(list(&dir).is_empty());
    }
    #[test]
    fn a_cache_directory_that_is_a_symlink_is_not_used() {
        let (e, real, base) = (engine(), TempDir::new(), TempDir::new());
        let link = base.0.join("link");
        std::os::unix::fs::symlink(real.cache(), &link).unwrap();
        let (m, source) = kernel_module(&e, &wasm(7), None, Some(&link)).unwrap();
        assert_eq!((call_f(&e, &m), source), (7, Source::Compiled));
        assert!(list(&real.cache()).is_empty());
    }
    #[test]
    fn a_cache_file_that_is_a_symlink_is_not_loaded() {
        let (e, t) = (engine(), TempDir::new());
        let dir = t.cache();
        kernel_module(&e, &wasm(7), None, Some(&dir)).unwrap();
        let f = dir.join(&list(&dir)[0]);
        let target = dir.join("target");
        std::fs::rename(&f, &target).unwrap();
        std::os::unix::fs::symlink(&target, &f).unwrap();
        let (m, source) = kernel_module(&e, &wasm(7), None, Some(&dir)).unwrap();
        assert_eq!((call_f(&e, &m), source), (7, Source::Refused(f.clone())));
        // The link is replaced by a file of ours; its target is left alone.
        assert!(std::fs::symlink_metadata(&f).unwrap().is_file());
        assert_eq!(mode(&f), 0o600);
        assert_eq!(
            kernel_module(&e, &wasm(7), None, Some(&dir)).unwrap().1,
            Source::Cache
        );
    }
    #[test]
    fn a_cache_file_that_others_can_write_is_refused_and_replaced() {
        let (e, t) = (engine(), TempDir::new());
        let dir = t.cache();
        kernel_module(&e, &wasm(7), None, Some(&dir)).unwrap();
        let f = dir.join(&list(&dir)[0]);
        std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o664)).unwrap();
        let (m, source) = kernel_module(&e, &wasm(7), None, Some(&dir)).unwrap();
        assert_eq!((call_f(&e, &m), source), (7, Source::Refused(f.clone())));
        assert_eq!(mode(&f), 0o600);
        assert_eq!(list(&dir).len(), 1, "no temporary file is left");
    }
    #[test]
    fn a_failed_cache_write_leaves_no_file_and_the_load_works() {
        let (e, t) = (engine(), TempDir::new());
        let dir = t.cache();
        // The cache file's name is a directory: the rename fails.
        let name = cache_file(&e, &wasm(7), None, &dir);
        std::fs::create_dir(&name).unwrap();
        std::fs::write(name.join("x"), b"x").unwrap();
        let (m, _) = kernel_module(&e, &wasm(7), None, Some(&dir)).unwrap();
        assert_eq!(call_f(&e, &m), 7);
        assert_eq!(list(&dir), [name.file_name().unwrap().to_str().unwrap()]);
    }
    #[test]
    fn a_cache_of_root_is_trusted_when_others_cannot_write_it() {
        // Root's files cannot be made without root: the system's are used, where they are
        // root's and not writable by the group or others (a symlink on some systems).
        fn roots(paths: &[&'static str], dir: bool) -> Option<&'static Path> {
            paths.iter().map(|p| Path::new(*p)).find(|p| {
                std::fs::symlink_metadata(p).is_ok_and(|m| {
                    m.uid() == 0 && m.mode() & 0o022 == 0 && m.is_dir() == dir && !m.is_symlink()
                })
            })
        }
        let dir = roots(&["/", "/usr"], true);
        let file = roots(&["/usr/bin/env", "/bin/sh", "/etc/passwd"], false);
        assert!(
            dir.is_some() && file.is_some(),
            "no file of root's to look at"
        );
        assert!(dir_is_safe(dir.unwrap()) && file_is_safe(file.unwrap()));
        // The rule itself: ours or root's, and neither the group nor others can write.
        let me = euid();
        let other = me.wrapping_add(1).max(1);
        for (uid, mode, ok) in [
            (me, 0o700, true),
            (0, 0o755, true),
            (me, 0o720, false),
            (0, 0o757, false),
            (other, 0o700, other == me),
        ] {
            assert_eq!(trusted(uid, mode), ok, "uid {uid} mode {mode:o}");
        }
    }

    /// The hashes of the file `k` in this process so far.
    fn hashes_of(k: &Path) -> usize {
        let real = std::fs::canonicalize(k).unwrap();
        lock(&HASHED).iter().filter(|p| **p == real).count()
    }
    /// The cache file name of the kernel file `k`, read as a start reads it; `smp` stands for the
    /// derived SMP kernel `derived`.
    fn name_of(e: &wasmtime::Engine, k: &Path, derived: Option<&[u8]>) -> PathBuf {
        let (bytes, file) = read_with_id(k).unwrap();
        let origin = file.map(|file| Origin {
            file,
            smp: derived.is_some(),
        });
        cache_file(
            e,
            derived.unwrap_or(&bytes),
            origin.as_ref(),
            Path::new("/c"),
        )
    }

    #[test]
    fn a_kernel_file_is_hashed_once_per_process() {
        let (e, t) = (engine(), TempDir::new());
        let k = t.0.join("k.wasm");
        std::fs::write(&k, wasm(7)).unwrap();
        let first = name_of(&e, &k, None);
        assert_eq!(hashes_of(&k), 1);
        assert_eq!(name_of(&e, &k, None), first);
        assert_eq!(hashes_of(&k), 1, "hashed again");
        // Still the SHA-256 of the bytes, as a kernel with no file is named.
        assert_eq!(first, cache_file(&e, &wasm(7), None, Path::new("/c")));
        // The SMP kernel derived from the same file has a name of its own.
        let smp = name_of(&e, &k, Some(&wasm(9)));
        assert_eq!(smp, cache_file(&e, &wasm(9), None, Path::new("/c")));
        assert_eq!(name_of(&e, &k, Some(&wasm(9))), smp);
        assert_eq!(hashes_of(&k), 2);
    }

    #[test]
    fn a_changed_kernel_file_gets_a_new_name() {
        let (e, t) = (engine(), TempDir::new());
        let k = t.0.join("k.wasm");
        let name = |w: &[u8]| cache_file(&e, w, None, Path::new("/c"));
        std::fs::write(&k, wasm(7)).unwrap();
        assert_eq!(name_of(&e, &k, None), name(&wasm(7)));
        // Past a coarse clock's tick: the same length in place, the modification time put back.
        std::thread::sleep(std::time::Duration::from_millis(20));
        let mtime = std::fs::metadata(&k).unwrap().modified().unwrap();
        assert_eq!(wasm(8).len(), wasm(7).len());
        std::fs::write(&k, wasm(8)).unwrap();
        File::options()
            .write(true)
            .open(&k)
            .unwrap()
            .set_modified(mtime)
            .unwrap();
        assert_eq!(name_of(&e, &k, None), name(&wasm(8)));
        // Another length in place, and a new file under the name.
        std::fs::write(&k, wasm(70_000)).unwrap();
        assert_eq!(name_of(&e, &k, None), name(&wasm(70_000)));
        let new = t.0.join("k.new");
        std::fs::write(&new, wasm(9)).unwrap();
        std::fs::rename(&new, &k).unwrap();
        assert_eq!(name_of(&e, &k, None), name(&wasm(9)));
    }

    #[test]
    fn precompile_writes_the_file_a_start_loads() {
        let (e, t) = (engine(), TempDir::new());
        let k = t.0.join("k.wasm");
        std::fs::write(&k, wasm(7)).unwrap();
        let (shared, dir) = (t.0.join("shared"), t.0.join("shared").join("cache"));
        let opts = crate::Options {
            kernel: Some(k),
            cache_dir: Some(dir.clone()),
            cpus: 1,
            ..crate::Options::default()
        };
        let file = crate::precompile(&opts).unwrap();
        assert_eq!(file.parent(), Some(dir.as_path()));
        assert_eq!(list(&dir), [file.file_name().unwrap().to_str().unwrap()]);
        // Made for other uids to read: the folders 0755, the file 0644.
        assert_eq!(
            (mode(&shared), mode(&dir), mode(&file)),
            (0o755, 0o755, 0o644)
        );
        let before = stamp(&file);
        // A start with equal options loads it and writes nothing.
        let (wasm, origin) = crate::machine::kernel_wasm(&opts).unwrap();
        let (m, source) = kernel_module(&e, &wasm, origin.as_ref(), Some(&dir)).unwrap();
        assert_eq!((call_f(&e, &m), source), (7, Source::Cache));
        assert_eq!(list(&dir).len(), 1);
        assert_eq!(stamp(&file), before);
        // Again: the file is kept.
        assert_eq!(crate::precompile(&opts).unwrap(), file);
        assert_eq!(stamp(&file), before);
    }

    #[test]
    fn precompile_replaces_a_cache_file_only_its_uid_reads() {
        let (e, t) = (engine(), TempDir::new());
        let k = t.0.join("k.wasm");
        std::fs::write(&k, wasm(7)).unwrap();
        let dir = t.cache();
        let (_, origin) = read_with_id(&k).unwrap();
        let origin = origin.map(|file| Origin { file, smp: false });
        // A start's own file, 0600: other uids could not read it.
        kernel_module(&e, &wasm(7), origin.as_ref(), Some(&dir)).unwrap();
        assert_eq!(mode(&dir.join(&list(&dir)[0])), 0o600);
        let opts = crate::Options {
            kernel: Some(k),
            cache_dir: Some(dir.clone()),
            cpus: 1,
            ..crate::Options::default()
        };
        let file = crate::precompile(&opts).unwrap();
        assert_eq!((list(&dir).len(), mode(&file)), (1, 0o644));
        // The folder was there: its mode stays.
        assert_eq!(mode(&dir), 0o700);
        let none = crate::Options {
            cache_dir: None,
            ..opts
        };
        let e = crate::precompile(&none).unwrap_err();
        assert!(e.contains("cache_dir"), "{e}");
    }

    #[test]
    fn the_engine_refuses_a_gc_type() {
        let wasm = wat::parse_str("(module (type (struct (field i32))))").unwrap();
        assert!(wasmtime::Module::new(&engine(), wasm).is_err());
    }

    #[test]
    fn the_engine_refuses_exceptions() {
        let wasm = wat::parse_str("(module (tag $t) (func (throw $t)))").unwrap();
        assert!(wasmtime::Module::new(&engine(), wasm).is_err());
    }

    #[test]
    fn a_relative_xdg_cache_home_is_ignored() {
        let p = |s: &str| Some(PathBuf::from(s));
        assert_eq!(
            cache_dir_from(p("rel/x"), p("/h"), false),
            p("/h/.cache/wasmkernel")
        );
        assert_eq!(
            cache_dir_from(p(""), p("/h"), true),
            p("/h/Library/Caches/wasmkernel")
        );
        assert_eq!(cache_dir_from(p("/x"), p("/h"), false), p("/x/wasmkernel"));
        assert_eq!(cache_dir_from(None, None, false), None);
    }
    #[test]
    fn default_cache_dir_is_the_clis() {
        let var = |k: &str| std::env::var_os(k).map(PathBuf::from);
        let want = cache_dir_from(
            var("XDG_CACHE_HOME"),
            var("HOME"),
            cfg!(target_os = "macos"),
        );
        assert_eq!(default_cache_dir(), want);
        assert_eq!(crate::default_cache_dir(), want);
        assert_eq!(crate::Options::default().cache_dir, want);
    }

    #[test]
    fn the_cache_key_follows_the_unwind_setting() {
        let mut with_unwind = config();
        with_unwind.native_unwind_info(true);
        let other = wasmtime::Engine::new(&with_unwind).unwrap();
        let (dir, w) = (Path::new("/c"), wasm(7));
        assert_ne!(
            cache_file(&engine(), &w, None, dir),
            cache_file(&other, &w, None, dir)
        );
    }
    #[test]
    fn the_cache_file_does_not_change_with_shared_memory() {
        let mut off = config();
        off.shared_memory(false);
        let other = wasmtime::Engine::new(&off).unwrap();
        let (dir, w) = (Path::new("/c"), wasm(7));
        assert_eq!(
            cache_file(&engine(), &w, None, dir),
            cache_file(&other, &w, None, dir)
        );
    }
    #[test]
    fn the_engine_makes_a_shared_memory() {
        let t = wasmtime::MemoryType::shared(1, 1);
        assert!(wasmtime::SharedMemory::new(&engine(), t).is_ok());
    }
    #[test]
    fn no_cache_directory_still_compiles() {
        let e = engine();
        let (m, source) = kernel_module(&e, &wasm(7), None, None).unwrap();
        assert_eq!((call_f(&e, &m), source), (7, Source::Compiled));
    }
}
