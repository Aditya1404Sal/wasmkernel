// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! `wasmkernel-server worker`: the sandboxes of one account, in a process of its own that the
//! supervisor started. It serves the internal API on the listener the supervisor handed it as
//! fd 3, over its own `LocalMachines` in `<state_dir>/workers/<uid>/`, for its account only. Once
//! it has had no live sandbox and no call running for `worker_idle_secs`, or at SIGTERM, it
//! saves its running sandboxes known as kept, shuts its profiles down and ends; suspended and
//! saved sandboxes stay for the next worker.

use std::fs;
use std::io;
use std::os::fd::{FromRawFd, RawFd};
use std::os::unix::fs::{DirBuilderExt, FileTypeExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::clock::SystemClock;
use crate::config::{Mode, ServerConfig};
use crate::internal::{self, InternalApi};
use crate::lifetime::{self, Ticks};
use crate::local::LocalMachines;
use crate::supervisor::{StartError, sys};

/// How often a worker looks at its sandboxes and at its parent.
const LOOK_EVERY: Duration = Duration::from_millis(500);

/// The command line of a worker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerArgs {
    pub config: PathBuf,
    pub account: String,
    pub uid: u32,
    pub socket_fd: RawFd,
}

/// The worker, until it is idle or a signal stops it.
pub async fn run(args: WorkerArgs) -> Result<(), StartError> {
    let failed = |e: String| StartError::Failed(e);
    let mut cfg =
        ServerConfig::load_for(&args.config, Mode::Sandboxes).map_err(|e| failed(e.to_string()))?;
    let idle = cfg.sandboxes.as_ref().map_or(600, |s| s.worker_idle_secs);
    let folder = cfg.state_dir.join("workers").join(args.uid.to_string());
    own_folder(&folder).map_err(StartError::Refused)?;
    let listener = take_listener(args.socket_fd).map_err(StartError::Refused)?;
    cfg.state_dir = folder;
    let cfg = Arc::new(cfg);
    let started =
        tokio::task::spawn_blocking(move || LocalMachines::start(cfg, Arc::new(SystemClock)));
    let local = Arc::new(
        started
            .await
            .map_err(|e| failed(format!("the sandboxes did not start: {e}")))?,
    );
    let api = InternalApi::worker(local.clone(), &args.account);
    let ticks = Ticks::closing_idle(local.clone()).map_err(|e| failed(format!("no sweep: {e}")))?;
    let quiet = quiet_for(
        api.clone(),
        local,
        Duration::from_secs(idle),
        args.account.clone(),
    );
    let stop = async move {
        tokio::select! {
            () = lifetime::stop_signal() => {}
            () = quiet => {}
        }
    };
    let served = internal::serve(listener, api.clone(), stop).await;
    let down = tokio::task::spawn_blocking(move || {
        ticks.stop();
        api.shutdown();
    });
    let down = down.await;
    served.map_err(|e| failed(e.to_string()))?;
    down.map_err(|e| failed(format!("the shutdown failed: {e}")))
}

/// Returns once the worker has had no live sandbox and no call running for `idle`. If its
/// parent, the supervisor, ends first, the worker ends at once: the next one starts another.
async fn quiet_for(
    api: Arc<InternalApi>,
    local: Arc<LocalMachines>,
    idle: Duration,
    account: String,
) {
    let parent = std::os::unix::process::parent_id();
    let mut quiet_since: Option<Instant> = None;
    let mut every = tokio::time::interval(LOOK_EVERY);
    loop {
        every.tick().await;
        if std::os::unix::process::parent_id() != parent {
            eprintln!(
                "wasmkernel-server: the worker of account {account} lost its supervisor; it ends"
            );
            std::process::exit(1);
        }
        if api.busy() || local.profiles().busy() {
            quiet_since = None;
            continue;
        }
        if quiet_since.get_or_insert_with(Instant::now).elapsed() >= idle {
            return;
        }
    }
}

/// Makes `dir`, the worker's own folder (mode 0700), unless it is there: then it must be a real
/// folder of this uid with that mode.
fn own_folder(dir: &Path) -> Result<(), String> {
    match fs::DirBuilder::new().mode(0o700).create(dir) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => {
            return Err(format!(
                "cannot make the worker's folder {}: {e}",
                dir.display()
            ));
        }
    }
    let meta = fs::symlink_metadata(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mode = meta.permissions().mode() & 0o7777;
    if !meta.is_dir() || meta.uid() != sys::euid() || mode != 0o700 {
        return Err(format!(
            "{} is not the worker's own folder of mode 0700: a {} of uid {}, mode {mode:o}",
            dir.display(),
            match meta.file_type() {
                t if t.is_symlink() => "link",
                t if t.is_dir() => "folder",
                _ => "file",
            },
            meta.uid()
        ));
    }
    Ok(())
}

/// The listener the supervisor handed over as `fd`; checked open and a socket before it is
/// taken.
fn take_listener(fd: RawFd) -> Result<tokio::net::UnixListener, String> {
    let meta = fs::metadata(format!("/dev/fd/{fd}"))
        .map_err(|e| format!("--socket-fd {fd} is not open: {e}"))?;
    if !meta.file_type().is_socket() {
        return Err(format!("--socket-fd {fd} is not a socket"));
    }
    // SAFETY: `fd` is open, and nothing else in this process owns it: it came from the spawn.
    let listener = unsafe { std::os::unix::net::UnixListener::from_raw_fd(fd) };
    listener
        .set_nonblocking(true)
        .and_then(|()| tokio::net::UnixListener::from_std(listener))
        .map_err(|e| format!("--socket-fd {fd} is not a listener: {e}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_worker_takes_only_its_own_folder_of_mode_0700() {
        let tmp = std::env::temp_dir().join(format!("wks-own-{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let own = tmp.join("10000");
        own_folder(&own).unwrap();
        assert_eq!(
            fs::metadata(&own).unwrap().permissions().mode() & 0o7777,
            0o700
        );
        own_folder(&own).unwrap();
        // Another mode, a link to a good folder, or a file: refused, and the worker exits 2.
        let open = tmp.join("10001");
        fs::DirBuilder::new().mode(0o755).create(&open).unwrap();
        let e = own_folder(&open).unwrap_err();
        assert!(e.ends_with("mode 755"), "{e}");
        let link = tmp.join("10002");
        std::os::unix::fs::symlink(&own, &link).unwrap();
        let e = own_folder(&link).unwrap_err();
        assert!(
            e.contains("is not the worker's own folder of mode 0700: a link"),
            "{e}"
        );
        let file = tmp.join("10003");
        fs::write(&file, b"").unwrap();
        assert!(own_folder(&file).is_err());
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn a_socket_fd_that_is_not_an_open_socket_is_refused() {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_io()
            .build()
            .unwrap();
        let _in = rt.enter();
        let e = take_listener(1_000_000).unwrap_err();
        assert!(e.starts_with("--socket-fd 1000000 is not open"), "{e}");
        let file = fs::File::open(concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml")).unwrap();
        let fd = std::os::fd::AsRawFd::as_raw_fd(&file);
        assert_eq!(
            take_listener(fd).unwrap_err(),
            format!("--socket-fd {fd} is not a socket")
        );
    }
}
