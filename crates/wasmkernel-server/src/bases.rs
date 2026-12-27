// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The pod's shared kernel cache and bases, in `<state_dir>/shared/`. The supervisor compiles
//! the cache (`cache/`) before any guest code runs. A builder process (`wasmkernel-server
//! builder`, as the builders' uid when the pod confines) builds a profile's base in a folder of
//! its own, `<state_dir>/builds/<builder uid>/<profile id>/`, and the supervisor installs a copy
//! of each file into `bases/`, its own, mode 0644: only the builder's own regular files, opened
//! without following a link. Workers only read both, and nothing is ever chowned.

use std::collections::HashMap;
use std::ffi::{CStr, CString};
use std::fs::{self, File, FileTimes, Permissions};
use std::future::Future;
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};

use serde::{Deserialize, Serialize};
use tokio::sync::watch;
use wasmkernel_sandbox::{Config, Error as LibError, KernelSet, Kernels, Sandboxes};

use crate::config::{Mode, ServerConfig};
use crate::egress::{self, Refusals, Rule};
use crate::egress_table::EgressTable;
use crate::profiles::{self, CpuEngine, Dirs, ProfileKey};
use crate::service::ServiceError;
use crate::settings;
use crate::testing::FAIL_BASE_INSTALL;

/// The library's folder of base files in a `base_dir`.
const BASE_FILES: &str = "v1/base";
/// A base's snapshot, which a reader takes only with the other files: it is installed last.
const SNAPSHOT_SUFFIX: &str = ".kwsnap.zst";
/// ENOSPC in an error's text: 28 on Linux and macOS.
const ENOSPC_TEXT: &str = "(os error 28)";
const ENOSPC_WORDS: &str = "No space left on device";
/// A create's answer when the volume is full.
pub const NO_SPACE: &str = "no space left on the sandbox host to build the base of this profile";

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// `<state_dir>/shared`.
pub fn shared_dir(state_dir: &Path) -> PathBuf {
    state_dir.join("shared")
}

/// The folder of the base of `key` that a builder of `uid` builds.
pub fn build_dir(state_dir: &Path, uid: u32, key: &ProfileKey) -> PathBuf {
    state_dir
        .join("builds")
        .join(uid.to_string())
        .join(key.id())
}

/// The profile of a warm template: the default settings, with the config's kernel set.
pub fn warm_key(cfg: &ServerConfig, template: &str) -> ProfileKey {
    ProfileKey {
        template: template.to_string(),
        cpus: settings::DEFAULT_CPUS,
        memory_mib: settings::DEFAULT_MEMORY_MIB,
        disk_mib: settings::DEFAULT_DISK_MIB,
        kernel_set: cfg.kernel_set.clone(),
        cpu_engine: CpuEngine::Default,
    }
}

/// Compiles the kernel of each kernel set into `<shared>/cache` (folders 0755, files 0644). The
/// config's own set must compile; another one that fails is logged.
pub fn precompile(cfg: &ServerConfig, shared: &Path) -> Result<(), String> {
    let cache = profiles::shared_cache(shared);
    for (name, dir) in &cfg.kernel_sets {
        let compiled = KernelSet::from_dir(dir)
            .map_err(|e| e.to_string())
            .and_then(|set| {
                let config = Config {
                    kernels: Kernels::Set(set),
                    cpus: settings::DEFAULT_CPUS,
                    memory_mib: settings::DEFAULT_MEMORY_MIB,
                    cache_dir: Some(cache.clone()),
                    ..Config::default()
                };
                Sandboxes::precompile(config).map_err(|e| e.to_string())
            });
        match compiled {
            Ok(_) => {}
            Err(e) if *name == cfg.kernel_set => {
                return Err(format!(
                    "the kernel of set {name} did not compile into {}: {e}",
                    cache.display()
                ));
            }
            Err(e) => eprintln!(
                "wasmkernel-server: warning: the kernel of set {name} did not compile: {e}"
            ),
        }
    }
    Ok(())
}

/// A builder's command line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuilderArgs {
    pub config: PathBuf,
    pub profile: ProfileKey,
    /// The folder it makes and builds in.
    pub out: PathBuf,
}

/// A builder's one line on stdout to its supervisor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Report {
    /// The shared bases have it already.
    Present,
    /// Built in its folder, whose files it left 0644 and folders 0755.
    Built,
    Failed {
        no_space: bool,
        message: String,
    },
}

/// `wasmkernel-server builder`: unless the shared bases have it, the base of `args.profile` is
/// built in `args.out`, which it holds from its start, confined to it when the pod confines;
/// then the report. A built folder is removed once stdin closes (the supervisor has its copy),
/// any other at once. The exit code: 0, or 1 after a failure.
pub fn builder(args: &BuilderArgs) -> u8 {
    let mut held = None;
    let report = ready(args)
        .and_then(|(cfg, own)| {
            held = Some(own);
            build_in(args, &cfg)
        })
        .unwrap_or_else(|message| Report::Failed {
            no_space: message.contains(ENOSPC_TEXT) || message.contains(ENOSPC_WORDS),
            message,
        });
    // A folder held by another builder is not this one's to remove.
    if report != Report::Built && held.is_some() {
        remove_build_folder(&args.out);
    }
    let line = serde_json::to_string(&report).unwrap_or_default();
    let mut out = io::stdout().lock();
    let told = writeln!(out, "{line}").and_then(|()| out.flush());
    drop(out);
    if report == Report::Built {
        let _ = io::stdin().read_to_end(&mut Vec::new());
        remove_build_folder(&args.out);
    }
    drop(held);
    match (&report, told) {
        (Report::Failed { .. }, _) | (_, Err(_)) => 1,
        _ => 0,
    }
}

/// The builder's config, its folder (held), and its confinement, before any build.
fn ready(args: &BuilderArgs) -> Result<(ServerConfig, File), String> {
    let cfg = ServerConfig::load_for(&args.config, Mode::Sandboxes).map_err(|e| e.to_string())?;
    let own = own_build_folder(&args.out)?;
    crate::worker::resolvers(&cfg)?;
    let confine = cfg.sandboxes.as_ref().is_some_and(|s| s.confine);
    #[cfg(target_os = "linux")]
    crate::worker::confined(confine, || crate::confine::Rules::builder(&cfg, &args.out))?;
    #[cfg(not(target_os = "linux"))]
    crate::worker::confined(confine)?;
    Ok((cfg, own))
}

fn remove_build_folder(out: &Path) {
    if let Err(e) = fs::remove_dir_all(out)
        && e.kind() != io::ErrorKind::NotFound
    {
        eprintln!(
            "wasmkernel-server: warning: the build folder {} was not removed: {e}",
            out.display()
        );
    }
}

/// The builder's work in its folder, before its report.
fn build_in(args: &BuilderArgs, cfg: &ServerConfig) -> Result<Report, String> {
    let shared = shared_dir(&cfg.state_dir);
    let config = |base_dir: PathBuf, build_base: bool| {
        let dirs = Dirs {
            save_dir: args.out.clone(),
            cache_dir: profiles::shared_cache(&shared),
            base_dir: Some(base_dir),
            build_base,
        };
        // The base belongs to no owner: its egress reaches the mirrors only.
        let egress = egress::policy(Rule::new(EgressTable::new()), Refusals::new());
        profiles::profile_config(cfg, &args.profile, dirs, egress).map_err(|e| format!("{e:?}"))
    };
    let installed = Sandboxes::new(config(profiles::shared_bases(&shared), false)?)
        .map_err(|e| e.to_string())?;
    let have = installed.prepare();
    installed.shutdown();
    match have {
        Ok(()) => return Ok(Report::Present),
        Err(LibError::NoBase(_)) => {}
        Err(e) => return Err(e.to_string()),
    }
    let sandboxes = Sandboxes::new(config(args.out.clone(), true)?).map_err(|e| e.to_string())?;
    let made = sandboxes.prepare();
    sandboxes.shutdown();
    made.map_err(|e| e.to_string())?;
    open_up(&args.out).map_err(|e| format!("{}: {e}", args.out.display()))?;
    Ok(Report::Built)
}

/// The builder's folder `out`, made fresh (mode 0700) and held, by a lock, until the builder
/// ends. First each other folder beside it that no builder holds goes: a builder that was killed
/// leaves its folder, of GiBs. Its parent, the builders' own folder, is made (0755) if missing.
pub fn own_build_folder(out: &Path) -> Result<File, String> {
    let at = |p: &Path, e: io::Error| format!("{}: {e}", p.display());
    let parent = out
        .parent()
        .ok_or_else(|| format!("{} has no parent", out.display()))?;
    match fs::DirBuilder::new().mode(0o755).create(parent) {
        Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(at(parent, e)),
        _ => {}
    }
    let held = folder_of(parent).map_err(|e| at(parent, e))?;
    let meta = held.metadata().map_err(|e| at(parent, e))?;
    // SAFETY: geteuid has no preconditions.
    if meta.uid() != unsafe { libc::geteuid() } {
        return Err(format!("{} is not this uid's", parent.display()));
    }
    if meta.mode() & 0o7777 != 0o755 {
        fs::set_permissions(parent, Permissions::from_mode(0o755)).map_err(|e| at(parent, e))?;
    }
    // One builder at a time sweeps, or makes and locks its folder.
    held.lock().map_err(|e| at(parent, e))?;
    for entry in fs::read_dir(parent).map_err(|e| at(parent, e))? {
        let path = entry.map_err(|e| at(parent, e))?.path();
        if path.file_name() == out.file_name() {
            continue;
        }
        if let Ok(stale) = folder_of(&path)
            && stale.try_lock().is_ok()
        {
            remove_build_folder(&path);
        }
    }
    match folder_of(out) {
        Ok(left) if left.try_lock().is_err() => {
            return Err(format!(
                "another builder of this profile runs in {}",
                out.display()
            ));
        }
        Ok(_) => fs::remove_dir_all(out).map_err(|e| at(out, e))?,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(_) => return Err(format!("{} is there and not a folder", out.display())),
    }
    fs::DirBuilder::new()
        .mode(0o700)
        .create(out)
        .map_err(|e| at(out, e))?;
    let own = folder_of(out).map_err(|e| at(out, e))?;
    own.lock().map_err(|e| at(out, e))?;
    Ok(own)
}

/// The folder `path` opened, not through a link.
fn folder_of(path: &Path) -> io::Result<File> {
    fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(path)
}

/// Folders 0755 and files 0644 under `dir`, so that the supervisor, another uid without DAC
/// capabilities, can read them.
fn open_up(dir: &Path) -> io::Result<()> {
    fs::set_permissions(dir, Permissions::from_mode(0o755))?;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_dir() {
            open_up(&entry.path())?;
        } else if kind.is_file() {
            fs::set_permissions(entry.path(), Permissions::from_mode(0o644))?;
        }
    }
    Ok(())
}

/// The library's name of the base of `key`: its files are `v1/base/<name>.*`.
pub fn base_name(cfg: &ServerConfig, key: &ProfileKey) -> Result<String, ServiceError> {
    let dirs = Dirs {
        save_dir: PathBuf::from("/"),
        cache_dir: PathBuf::from("/"),
        base_dir: None,
        build_base: false,
    };
    let config = profiles::profile_config(cfg, key, dirs, Default::default())?;
    Sandboxes::base_name(&config)
        .map_err(|e| ServiceError::Internal(format!("profile {}: {e}", key.id())))
}

/// Installs a copy of the files of the base `name` that a builder of uid `owner` left in
/// `built`, below the supervisor's own folder `builds`, into `bases`: owned by this process, mode
/// 0644, each through a temporary name and a rename, the snapshot last. Any other name there
/// fails the install, so a builder cannot replace another profile's base. Each folder below
/// `builds` and each file is opened without following a link and must be the builder's own (a
/// folder, or a regular file), so a builder cannot have this process copy a file that only it
/// can read. A base whose snapshot is there already stays as it is. A failure removes what it put
/// there.
pub fn install(
    builds: &Path,
    built: &Path,
    bases: &Path,
    owner: u32,
    name: &str,
) -> io::Result<()> {
    if FAIL_BASE_INSTALL.fires(bases) {
        return Err(io::Error::new(
            io::ErrorKind::StorageFull,
            format!("a test hook: no space left on device {ENOSPC_TEXT}"),
        ));
    }
    let below = built.strip_prefix(builds).map_err(|_| {
        io::Error::other(format!(
            "{} is not below {}",
            built.display(),
            builds.display()
        ))
    })?;
    let mut from = File::open(builds)?;
    for name in below.components().chain(Path::new(BASE_FILES).components()) {
        from = own_at(&from, name.as_os_str().as_ref(), true, owner)?;
    }
    let to = bases.join(BASE_FILES);
    let (prefix, snapshot) = (format!("{name}."), format!("{name}{SNAPSHOT_SUFFIX}"));
    let mut names = names_in(&from)?;
    if let Some(other) = names.iter().find(|n| !n.starts_with(&prefix)) {
        return Err(io::Error::other(format!(
            "the builder left {other:?}, which is not a file of the base {name}"
        )));
    }
    if !names.contains(&snapshot) {
        return Err(io::Error::other(format!(
            "the builder left no base snapshot {snapshot}"
        )));
    }
    names.sort_by_key(|n| (*n == snapshot, n.clone()));
    if to.join(&snapshot).is_file() {
        return Ok(());
    }
    let mut made = Vec::new();
    let mut put = Vec::new();
    let copied = (|| {
        let files: Vec<File> = names
            .iter()
            .map(|name| own_at(&from, Path::new(name), false, owner))
            .collect::<io::Result<_>>()?;
        for dir in [bases.to_path_buf(), bases.join("v1"), to.clone()] {
            if shared_folder(&dir)? {
                made.push(dir);
            }
        }
        for (name, file) in names.iter().zip(&files) {
            copy_in(file, &to.join(name))?;
            put.push(to.join(name));
        }
        Ok::<(), io::Error>(())
    })();
    if copied.is_err() {
        for file in put {
            let _ = fs::remove_file(file);
        }
        for dir in made.iter().rev() {
            let _ = fs::remove_dir(dir);
        }
    }
    copied?;
    File::open(&to)?.sync_all()
}

/// `name` in the folder `dir`, opened without following a link (and without waiting on a FIFO):
/// a folder when `folder`, else a regular file, and of uid `owner`.
fn own_at(dir: &File, name: &Path, folder: bool, owner: u32) -> io::Result<File> {
    let named = |e: io::Error| io::Error::new(e.kind(), format!("{}: {e}", name.display()));
    let c = CString::new(name.as_os_str().as_bytes()).map_err(|e| named(e.into()))?;
    let kind = if folder { libc::O_DIRECTORY } else { 0 };
    let flags = libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC | kind;
    // SAFETY: an open folder and a NUL-terminated name; the new fd is owned by the File.
    let file = match unsafe { libc::openat(dir.as_raw_fd(), c.as_ptr(), flags) } {
        -1 => return Err(named(io::Error::last_os_error())),
        fd => unsafe { File::from_raw_fd(fd) },
    };
    let meta = file.metadata().map_err(named)?;
    let (is, what) = match folder {
        true => (meta.is_dir(), "folder"),
        false => (meta.is_file(), "regular file"),
    };
    if !is || meta.uid() != owner {
        return Err(io::Error::other(format!(
            "{} is not a {what} of the builder: a {} of uid {}, not of uid {owner}",
            name.display(),
            if meta.is_dir() { "folder" } else { "file" },
            meta.uid()
        )));
    }
    Ok(file)
}

/// The names in the open folder `dir`, without `.` and `..`; macOS lists no folder by its fd path.
fn names_in(dir: &File) -> io::Result<Vec<String>> {
    // SAFETY: fdopendir owns the duplicate fd on success, and closedir closes it.
    let fd = unsafe { libc::dup(dir.as_raw_fd()) };
    if fd < 0 {
        return Err(io::Error::last_os_error());
    }
    let stream = unsafe { libc::fdopendir(fd) };
    if stream.is_null() {
        let e = io::Error::last_os_error();
        unsafe { libc::close(fd) };
        return Err(e);
    }
    let mut names = Vec::new();
    let listed = loop {
        clear_errno();
        // SAFETY: an open stream; the entry stays valid until the next readdir.
        let entry = unsafe { libc::readdir(stream) };
        if entry.is_null() {
            let e = io::Error::last_os_error();
            break if e.raw_os_error() == Some(0) {
                Ok(())
            } else {
                Err(e)
            };
        }
        let name = unsafe { CStr::from_ptr((*entry).d_name.as_ptr()) }.to_bytes();
        if name != b"." && name != b".." {
            names.push(String::from_utf8_lossy(name).into_owned());
        }
    };
    unsafe { libc::closedir(stream) };
    listed.map(|()| names)
}

/// Sets errno to 0, which tells the end of a folder from a failed `readdir`.
fn clear_errno() {
    // SAFETY: errno is the calling thread's own.
    #[cfg(target_os = "linux")]
    unsafe {
        *libc::__errno_location() = 0
    };
    #[cfg(target_os = "macos")]
    unsafe {
        *libc::__error() = 0
    };
}

/// A path that opens the very file of `file`, whatever happens to its name.
fn fd_path(file: &File) -> PathBuf {
    let dir = if cfg!(target_os = "linux") {
        "/proc/self/fd"
    } else {
        "/dev/fd"
    };
    Path::new(dir).join(file.as_raw_fd().to_string())
}

/// `dir` made with mode 0755 whatever the umask, unless it is there: whether it was made.
fn shared_folder(dir: &Path) -> io::Result<bool> {
    match fs::DirBuilder::new().mode(0o755).create(dir) {
        Ok(()) => fs::set_permissions(dir, Permissions::from_mode(0o755)).map(|()| true),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => Ok(false),
        Err(e) => Err(e),
    }
}

/// A copy of the open file `from` at `to`, mode 0644, with its modification time, which a
/// restore checks for a data disk. A clone where the file system can.
fn copy_in(from: &File, to: &Path) -> io::Result<()> {
    let name = to.file_name().unwrap_or_default().to_string_lossy();
    let tmp = to.with_file_name(format!(".{name}.{}.tmp", std::process::id()));
    let done = (|| {
        let _ = fs::remove_file(&tmp);
        wasmkernel_sandbox::copy_file(&fd_path(from), &tmp)?;
        fs::set_permissions(&tmp, Permissions::from_mode(0o644))?;
        let mtime = from.metadata()?.modified()?;
        let copy = fs::OpenOptions::new().write(true).open(&tmp)?;
        copy.set_times(FileTimes::new().set_modified(mtime))?;
        copy.sync_all()?;
        fs::rename(&tmp, to)
    })();
    if done.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    done
}

/// Whether an install failed because the volume is full.
pub fn no_space(e: &io::Error) -> bool {
    e.kind() == io::ErrorKind::StorageFull || e.raw_os_error() == Some(28)
}

type Built = Option<Result<(), ServiceError>>;

/// The supervisor's builds: one at a time per profile, the installs one at a time.
#[derive(Default)]
pub struct Builds {
    running: Mutex<HashMap<String, watch::Receiver<Built>>>,
    /// Held by an install, so that two never write one base's files at once.
    pub(crate) installing: Mutex<()>,
    built: AtomicU64,
}

/// Takes a finished build out of `running`, also when its task panics.
struct Running {
    builds: Arc<Builds>,
    id: String,
}

impl Drop for Running {
    fn drop(&mut self) {
        lock(&self.builds.running).remove(&self.id);
    }
}

impl Builds {
    /// The bases built so far; a builder that found its base installed built none.
    pub fn built(&self) -> u64 {
        self.built.load(Ordering::SeqCst)
    }

    pub(crate) fn count_built(&self) {
        self.built.fetch_add(1, Ordering::SeqCst);
    }

    /// `run`'s result, or that of the build of profile `id` that runs already. `run` runs on a
    /// task of its own: a caller that goes does not cut it.
    pub(crate) async fn once<F>(self: &Arc<Self>, id: String, run: F) -> Result<(), ServiceError>
    where
        F: Future<Output = Result<(), ServiceError>> + Send + 'static,
    {
        let mut done = {
            let mut running = lock(&self.running);
            match running.get(&id) {
                Some(done) => done.clone(),
                None => {
                    let (tx, rx) = watch::channel(None);
                    running.insert(id.clone(), rx.clone());
                    let gone = Running {
                        builds: self.clone(),
                        id,
                    };
                    tokio::spawn(async move {
                        let built = run.await;
                        drop(gone);
                        tx.send_replace(Some(built));
                    });
                    rx
                }
            }
        };
        let unanswered = || ServiceError::Internal("a base build ended with no result".into());
        let built = done
            .wait_for(Option::is_some)
            .await
            .map_err(|_| unanswered())?;
        built.clone().unwrap_or_else(|| Err(unanswered()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::MetadataExt;

    fn tmp(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("wks-bases-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    fn mode(p: &Path) -> u32 {
        fs::symlink_metadata(p).unwrap().mode() & 0o7777
    }

    fn me() -> u32 {
        // SAFETY: geteuid has no preconditions.
        unsafe { libc::geteuid() }
    }

    /// A built base in `d/built`: its files folder.
    fn built_base(d: &Path) -> PathBuf {
        let files = d.join("built").join(BASE_FILES);
        fs::create_dir_all(&files).unwrap();
        fs::write(files.join("k.json"), "{}").unwrap();
        fs::write(files.join("k.kwsnap.zst"), "snap").unwrap();
        files
    }

    #[test]
    fn an_install_copies_only_the_builders_own_files_and_follows_no_link() {
        let d = tmp("links");
        let secret = d.join("secret");
        fs::write(&secret, "root only").unwrap();
        fs::set_permissions(&secret, Permissions::from_mode(0o600)).unwrap();
        let (built, bases) = (d.join("built"), d.join("bases"));
        let files = built_base(&d);
        let refused = |why: &str| {
            let e = install(&d, &built, &bases, me(), "k").unwrap_err();
            assert!(e.to_string().contains(why), "{e}");
            assert_eq!(
                fs::read_dir(bases.join(BASE_FILES))
                    .map(Iterator::count)
                    .unwrap_or(0),
                0
            );
        };
        // A file swapped for a link to a file the builder cannot read: nothing is installed.
        fs::remove_file(files.join("k.json")).unwrap();
        std::os::unix::fs::symlink(&secret, files.join("k.json")).unwrap();
        refused("k.json");
        fs::remove_file(files.join("k.json")).unwrap();
        // A folder on the way that is a link.
        fs::rename(&files, d.join("real")).unwrap();
        std::os::unix::fs::symlink(d.join("real"), &files).unwrap();
        refused("base");
        fs::remove_file(&files).unwrap();
        fs::rename(d.join("real"), &files).unwrap();
        // A file of another uid than the builder's.
        let e = install(&d, &built, &bases, me() + 1, "k").unwrap_err();
        assert!(
            e.to_string().contains(&format!("not of uid {}", me() + 1)),
            "{e}"
        );
        assert!(!bases.join(BASE_FILES).join("k.kwsnap.zst").exists());
        // The builder's own files install.
        install(&d, &built, &bases, me(), "k").unwrap();
        assert_eq!(
            fs::read(bases.join(BASE_FILES).join("k.kwsnap.zst")).unwrap(),
            b"snap"
        );
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn an_install_takes_only_the_files_of_its_own_base() {
        let d = tmp("foreign");
        let (built, bases) = (d.join("built"), d.join("bases"));
        let files = built_base(&d);
        let to = bases.join(BASE_FILES);
        // A file of another base, or of none: the install fails and puts nothing in.
        for foreign in ["k2.kwsnap.zst", "other.json", "k"] {
            fs::write(files.join(foreign), "x").unwrap();
            let e = install(&d, &built, &bases, me(), "k").unwrap_err();
            assert!(e.to_string().contains(foreign), "{e}");
            assert!(!to.join("k.kwsnap.zst").exists() && !to.join(foreign).exists());
            fs::remove_file(files.join(foreign)).unwrap();
        }
        // Another snapshot of its own name is not its snapshot.
        fs::rename(files.join("k.kwsnap.zst"), files.join("k.x.kwsnap.zst")).unwrap();
        let e = install(&d, &built, &bases, me(), "k").unwrap_err();
        assert!(e.to_string().contains("k.kwsnap.zst"), "{e}");
        assert!(!to.join("k.x.kwsnap.zst").exists());
        fs::rename(files.join("k.x.kwsnap.zst"), files.join("k.kwsnap.zst")).unwrap();
        install(&d, &built, &bases, me(), "k").unwrap();
        assert!(to.join("k.kwsnap.zst").is_file());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_builder_sweeps_the_build_folders_that_no_builder_holds() {
        let d = tmp("sweep");
        let mine = d.join("9999");
        for name in ["stale", "held"] {
            fs::create_dir_all(mine.join(name).join("v1")).unwrap();
            fs::write(mine.join(name).join("v1/disk"), "x").unwrap();
        }
        // A running build holds its folder's lock.
        let held = File::open(mine.join("held")).unwrap();
        held.lock().unwrap();
        let own = own_build_folder(&mine.join("new")).unwrap();
        assert!(!mine.join("stale").exists());
        assert!(mine.join("held/v1/disk").is_file());
        assert_eq!(mode(&mine.join("new")), 0o700);
        assert_eq!(mode(&mine), 0o755);
        // Another builder of a running build's profile does not start.
        let e = own_build_folder(&mine.join("held")).unwrap_err();
        assert!(e.contains("another builder"), "{e}");
        // Once its builder ends, the next builder sweeps the folder.
        drop(held);
        drop(own);
        let _again = own_build_folder(&mine.join("other")).unwrap();
        assert!(!mine.join("held").exists() && !mine.join("new").exists());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn an_install_copies_the_files_as_its_own_snapshot_last_and_keeps_an_installed_base() {
        let d = tmp("install");
        let (built, bases) = (d.join("built"), d.join("bases"));
        let files = built.join(BASE_FILES);
        fs::create_dir_all(&files).unwrap();
        let old = std::time::SystemTime::UNIX_EPOCH + std::time::Duration::new(1_700_000_000, 7);
        for (name, text) in [
            ("k.kwsnap.zst", "snap"),
            ("k.json", "{}"),
            ("k.kwdisk", "disk"),
            ("k.kwdisk.kwsnap", "side"),
        ] {
            fs::write(files.join(name), text).unwrap();
            let f = fs::OpenOptions::new()
                .write(true)
                .open(files.join(name))
                .unwrap();
            f.set_times(FileTimes::new().set_modified(old)).unwrap();
        }
        install(&d, &built, &bases, me(), "k").unwrap();
        let to = bases.join(BASE_FILES);
        for dir in [&bases, &bases.join("v1"), &to] {
            assert_eq!(mode(dir), 0o755, "{}", dir.display());
        }
        let mut names: Vec<String> = fs::read_dir(&to)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(
            names,
            ["k.json", "k.kwdisk", "k.kwdisk.kwsnap", "k.kwsnap.zst"]
        );
        for name in &names {
            let f = to.join(name);
            assert_eq!(mode(&f), 0o644, "{name}");
            assert_eq!(fs::metadata(&f).unwrap().modified().unwrap(), old, "{name}");
        }
        assert_eq!(fs::read(to.join("k.kwdisk")).unwrap(), b"disk");
        // An installed base stays: another build's files do not replace it.
        fs::write(files.join("k.kwdisk"), "other").unwrap();
        install(&d, &built, &bases, me(), "k").unwrap();
        assert_eq!(fs::read(to.join("k.kwdisk")).unwrap(), b"disk");
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_failed_install_leaves_nothing() {
        let d = tmp("failed");
        let (built, bases) = (d.join("built"), d.join("bases"));
        let files = built.join(BASE_FILES);
        fs::create_dir_all(&files).unwrap();
        fs::write(files.join("k.json"), "{}").unwrap();
        fs::write(files.join("k.kwsnap.zst"), "snap").unwrap();
        // The snapshot, copied last, cannot be read: the json put before it goes again.
        fs::set_permissions(files.join("k.kwsnap.zst"), Permissions::from_mode(0o000)).unwrap();
        let unreadable = File::open(files.join("k.kwsnap.zst")).is_err();
        if unreadable {
            assert!(install(&d, &built, &bases, me(), "k").is_err());
            // Nor the folders it made.
            assert!(!bases.exists());
        }
        fs::set_permissions(files.join("k.kwsnap.zst"), Permissions::from_mode(0o644)).unwrap();
        // The hook fails it as a full volume does, before anything is written.
        FAIL_BASE_INSTALL.arm(&bases);
        let e = install(&d, &built, &bases, me(), "k").unwrap_err();
        assert!(no_space(&e), "{e}");
        assert!(!FAIL_BASE_INSTALL.armed(&bases));
        let left: Vec<_> = fs::read_dir(bases.join(BASE_FILES))
            .map(|d| d.collect::<Vec<_>>())
            .unwrap_or_default();
        assert!(left.is_empty(), "{left:?}");
        // No snapshot: nothing to install.
        fs::remove_file(files.join("k.kwsnap.zst")).unwrap();
        assert!(install(&d, &built, &bases, me(), "k").is_err());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_builders_report_is_one_json_line() {
        let failed = Report::Failed {
            no_space: true,
            message: "x".into(),
        };
        for (report, text) in [
            (Report::Present, r#""present""#),
            (Report::Built, r#""built""#),
            (
                failed.clone(),
                r#"{"failed":{"no_space":true,"message":"x"}}"#,
            ),
        ] {
            assert_eq!(serde_json::to_string(&report).unwrap(), text);
            assert_eq!(serde_json::from_str::<Report>(text).unwrap(), report);
        }
    }

    #[test]
    fn callers_of_one_profile_share_its_build() {
        let rt = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .enable_time()
            .build()
            .unwrap();
        let builds = Arc::new(Builds::default());
        let runs = Arc::new(AtomicU64::new(0));
        let run = |runs: Arc<AtomicU64>| async move {
            runs.fetch_add(1, Ordering::SeqCst);
            tokio::time::sleep(std::time::Duration::from_millis(200)).await;
            Err(ServiceError::ServerFull(NO_SPACE.into()))
        };
        let (a, b) = rt.block_on(async {
            let (b1, b2) = (builds.clone(), builds.clone());
            let (r1, r2) = (runs.clone(), runs.clone());
            tokio::join!(b1.once("p".into(), run(r1)), b2.once("p".into(), run(r2)))
        });
        // One build, and both callers have its answer.
        assert_eq!(runs.load(Ordering::SeqCst), 1);
        assert_eq!(a, b);
        assert_eq!(a, Err(ServiceError::ServerFull(NO_SPACE.into())));
        // Once it has ended, the next caller builds again.
        let c = rt.block_on(builds.once("p".into(), run(runs.clone())));
        assert!(c.is_err());
        assert_eq!(runs.load(Ordering::SeqCst), 2);
    }
}
