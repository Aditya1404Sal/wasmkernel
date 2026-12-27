// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The pod's shared kernel cache and bases, in `<state_dir>/shared/`. The supervisor compiles
//! the cache (`cache/`) before any guest code runs. A builder process (`wasmkernel-server
//! builder`) builds a profile's base in a folder of its own, `<state_dir>/builds/<profile id>/`,
//! and the supervisor installs a copy of each file into `bases/`, its own, mode 0644. Workers
//! only read both, and nothing is ever chowned.

use std::collections::HashMap;
use std::fs::{self, File, FileTimes, Permissions};
use std::future::Future;
use std::io::{self, Read, Write};
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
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

/// The builder's own folder for the base of `key`.
pub fn build_dir(state_dir: &Path, key: &ProfileKey) -> PathBuf {
    state_dir.join("builds").join(key.id())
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
/// built in `args.out`; then the report. A built folder is removed once stdin closes (the
/// supervisor has its copy), any other at once. The exit code: 0, or 1 after a failure.
pub fn builder(args: &BuilderArgs) -> u8 {
    let report = build_in(args).unwrap_or_else(|message| Report::Failed {
        no_space: message.contains(ENOSPC_TEXT) || message.contains(ENOSPC_WORDS),
        message,
    });
    if report != Report::Built {
        let _ = fs::remove_dir_all(&args.out);
    }
    let line = serde_json::to_string(&report).unwrap_or_default();
    let mut out = io::stdout().lock();
    let told = writeln!(out, "{line}").and_then(|()| out.flush());
    drop(out);
    if report == Report::Built {
        let _ = io::stdin().read_to_end(&mut Vec::new());
        let _ = fs::remove_dir_all(&args.out);
    }
    match (&report, told) {
        (Report::Failed { .. }, _) | (_, Err(_)) => 1,
        _ => 0,
    }
}

/// The builder's work, before its report.
fn build_in(args: &BuilderArgs) -> Result<Report, String> {
    let cfg = ServerConfig::load_for(&args.config, Mode::Sandboxes).map_err(|e| e.to_string())?;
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
        profiles::profile_config(&cfg, &args.profile, dirs, egress).map_err(|e| format!("{e:?}"))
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
    fresh_folder(&args.out)?;
    let sandboxes = Sandboxes::new(config(args.out.clone(), true)?).map_err(|e| e.to_string())?;
    let made = sandboxes.prepare();
    sandboxes.shutdown();
    made.map_err(|e| e.to_string())?;
    open_up(&args.out).map_err(|e| format!("{}: {e}", args.out.display()))?;
    Ok(Report::Built)
}

/// Makes `dir` (0700), after the removal of a leftover of an earlier builder.
fn fresh_folder(dir: &Path) -> Result<(), String> {
    let cannot = |e: io::Error| format!("cannot make {}: {e}", dir.display());
    match fs::symlink_metadata(dir) {
        Ok(md) if md.is_dir() => fs::remove_dir_all(dir).map_err(cannot)?,
        Ok(_) => return Err(format!("{} is there and not a folder", dir.display())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(cannot(e)),
    }
    fs::DirBuilder::new()
        .mode(0o700)
        .create(dir)
        .map_err(cannot)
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

/// Installs a copy of the base files a builder left in `built` into `bases`: owned by this
/// process, mode 0644, each through a temporary name and a rename, the snapshot last. A base
/// whose snapshot is there already stays as it is. A failure removes what it put there.
pub fn install(built: &Path, bases: &Path) -> io::Result<()> {
    if FAIL_BASE_INSTALL.fires(bases) {
        return Err(io::Error::new(
            io::ErrorKind::StorageFull,
            format!("a test hook: no space left on device {ENOSPC_TEXT}"),
        ));
    }
    let (from, to) = (built.join(BASE_FILES), bases.join(BASE_FILES));
    let mut names: Vec<String> = fs::read_dir(&from)?
        .filter_map(Result::ok)
        .filter(|e| e.file_type().is_ok_and(|t| t.is_file()))
        .filter_map(|e| e.file_name().into_string().ok())
        .collect();
    names.sort_by_key(|n| (n.ends_with(SNAPSHOT_SUFFIX), n.clone()));
    let Some(snapshot) = names.iter().find(|n| n.ends_with(SNAPSHOT_SUFFIX)) else {
        return Err(io::Error::other("the builder left no base snapshot"));
    };
    if to.join(snapshot).is_file() {
        return Ok(());
    }
    let mut made = Vec::new();
    let mut put = Vec::new();
    let copied = (|| {
        for dir in [bases.to_path_buf(), bases.join("v1"), to.clone()] {
            if shared_folder(&dir)? {
                made.push(dir);
            }
        }
        for name in &names {
            copy_in(&from.join(name), &to.join(name))?;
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

/// `dir` made with mode 0755 whatever the umask, unless it is there: whether it was made.
fn shared_folder(dir: &Path) -> io::Result<bool> {
    match fs::DirBuilder::new().mode(0o755).create(dir) {
        Ok(()) => fs::set_permissions(dir, Permissions::from_mode(0o755)).map(|()| true),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => Ok(false),
        Err(e) => Err(e),
    }
}

/// A copy of `from` at `to`, mode 0644, with its modification time, which a restore checks for
/// a data disk. A clone where the file system can.
fn copy_in(from: &Path, to: &Path) -> io::Result<()> {
    let name = to.file_name().unwrap_or_default().to_string_lossy();
    let tmp = to.with_file_name(format!(".{name}.{}.tmp", std::process::id()));
    let done = (|| {
        let _ = fs::remove_file(&tmp);
        wasmkernel_sandbox::copy_file(from, &tmp)?;
        fs::set_permissions(&tmp, Permissions::from_mode(0o644))?;
        let mtime = fs::metadata(from)?.modified()?;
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
        install(&built, &bases).unwrap();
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
        install(&built, &bases).unwrap();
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
            assert!(install(&built, &bases).is_err());
            // Nor the folders it made.
            assert!(!bases.exists());
        }
        fs::set_permissions(files.join("k.kwsnap.zst"), Permissions::from_mode(0o644)).unwrap();
        // The hook fails it as a full volume does, before anything is written.
        FAIL_BASE_INSTALL.arm(&bases);
        let e = install(&built, &bases).unwrap_err();
        assert!(no_space(&e), "{e}");
        assert!(!FAIL_BASE_INSTALL.armed(&bases));
        let left: Vec<_> = fs::read_dir(bases.join(BASE_FILES))
            .map(|d| d.collect::<Vec<_>>())
            .unwrap_or_default();
        assert!(left.is_empty(), "{left:?}");
        // No snapshot: nothing to install.
        fs::remove_file(files.join("k.kwsnap.zst")).unwrap();
        assert!(install(&built, &bases).is_err());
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
