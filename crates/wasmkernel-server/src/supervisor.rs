// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The `sandboxes` process of a pod. It serves the internal API to the router and runs each
//! account's sandboxes in a worker process of its own (`wasmkernel-server worker`), started on
//! the account's first call and again on the call after it ended. It answers `boot_id`,
//! `set_egress` and `synced` itself and holds the sync gate; it proxies every other call, by its
//! account header, to that account's worker, over a Unix socket in a folder only it can reach.
//! It ends a worker that has been quiet for `worker_idle_secs` with no call in flight; a call
//! that comes meanwhile waits for that end and starts another. At its start it compiles the
//! shared kernel cache, then builds the bases of `warm_profiles`; a worker's `start` that finds
//! no base has its profile's built by a `wasmkernel-server builder` process and is sent again,
//! once (`bases`). One thread, as long-lived as the supervisor, spawns and reaps the workers and
//! the builders.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::OsString;
use std::fmt::{self, Debug};
use std::fs::{self, Permissions};
use std::future::Future;
use std::io::{self, BufRead, BufReader};
use std::net::SocketAddr;
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::os::unix::net::UnixListener as StdUnixListener;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Arc, Mutex, MutexGuard, RwLock, RwLockReadGuard, RwLockWriteGuard, Weak};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use axum::Router;
use axum::body::Body;
use axum::extract::{Path as UrlPath, Request, State};
use axum::http::Request as HttpRequest;
use axum::http::header::{CONTENT_LENGTH, CONTENT_TYPE, HOST};
use axum::http::{HeaderMap, HeaderValue, Method, StatusCode};
use axum::middleware::{self, Next};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post};
use axum::serve::Listener;
use hyper::body::Incoming;
use hyper::client::conn::http1;
use hyper_util::rt::TokioIo;
use serde::Serialize;
use serde_json::json;
use sha2::{Digest, Sha256};
use tokio::io::unix::AsyncFd;
use tokio::net::{TcpListener, TcpStream, UnixStream};
use tokio::sync::{oneshot, watch};
use tokio::time::MissedTickBehavior;

use crate::b64;
use crate::bases::{self, Builds, Report};
use crate::caller;
use crate::cgroup::{self, Cgroups};
use crate::config::{self, Mode, Network, SandboxesConfig, ServerConfig};
use crate::internal::{
    self, ACCOUNT_HEADER, BOOT_HEADER, BootAnswer, CALL_HEADER, CALL_PATH, ENTRIES_HEADER, Empty,
    ErrorAnswer, INTERNAL_ANSWER_LIMIT, On, PLAN_HEADER, QUIET_PATH, QuietAnswer, SetEgressCall,
    StateWire, StatesAnswer, StatesCall, SyncedCall,
};
use crate::names;
use crate::profiles::{self, ProfileKey};
use crate::service::ServiceError;
use crate::uids::Uids;

/// The worker's listener, as its `--socket-fd`.
pub const WORKER_SOCKET_FD: i32 = 3;
/// How often the spawner thread reaps.
const REAP_EVERY: Duration = Duration::from_millis(100);
/// A worker's answer to a call the supervisor makes itself: its first one, and each list.
const WORKER_CALL_TIME: Duration = Duration::from_secs(60);
/// The wait for a worker's exit before another uses its folder, and again after a SIGKILL.
const EXIT_WAIT: Duration = Duration::from_secs(30);
/// The wait for the workers at a stop, inside the pod's 120 s grace.
const STOP_WAIT: Duration = Duration::from_secs(100);
/// The most time between two looks at the workers' quiet times; a quarter of the idle time if
/// that is less.
const LOOK_AT_MOST: Duration = Duration::from_secs(1);
/// A worker's answer to a look at its quiet time.
const QUIET_CALL_TIME: Duration = Duration::from_secs(2);
/// The answer of a call that a worker that ended took with it.
const RESTARTED: &str = "the account's worker restarted; try again";
/// The most bytes of a worker's error answer, which the supervisor reads to check its kind.
const ERROR_ANSWER_LIMIT: usize = 64 << 10;
/// The warning of a pod on Linux that does not confine.
const UNCONFINED: &str =
    "confine = false: the workers run as the supervisor's uid, with no landlock and no seccomp";

/// Why a supervisor or a worker did not start. A refusal exits 2.
#[derive(Debug)]
pub enum StartError {
    Refused(String),
    Failed(String),
}

impl StartError {
    pub fn exit_code(&self) -> u8 {
        match self {
            StartError::Refused(_) => 2,
            StartError::Failed(_) => 1,
        }
    }
}

impl fmt::Display for StartError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StartError::Refused(why) | StartError::Failed(why) => f.write_str(why),
        }
    }
}

/// The libc calls of the spawn, the signals and the folder check.
pub(crate) mod sys {
    use std::ffi::c_int;
    use std::io;

    pub const SIGKILL: c_int = libc::SIGKILL;
    pub const SIGTERM: c_int = libc::SIGTERM;

    /// `old` as `new` too, without close-on-exec. In a child before its exec only.
    ///
    /// # Safety
    /// `new` is closed first if open; nothing in the process may still use it.
    pub unsafe fn dup_onto(old: c_int, new: c_int) -> io::Result<()> {
        // SAFETY: the caller's contract.
        match unsafe { libc::dup2(old, new) } {
            -1 => Err(io::Error::last_os_error()),
            _ => Ok(()),
        }
    }

    pub fn signal(pid: u32, sig: c_int) -> io::Result<()> {
        let pid = libc::pid_t::try_from(pid).map_err(io::Error::other)?;
        // SAFETY: kill takes no memory.
        match unsafe { libc::kill(pid, sig) } {
            -1 => Err(io::Error::last_os_error()),
            _ => Ok(()),
        }
    }

    /// `signal` sent as `uid`, which a process of its own uid needs from a sender without
    /// CAP_KILL: this thread takes `uid` as its effective uid while it signals. The raw call
    /// changes this thread's credentials only, where the C library's would change every thread's.
    #[cfg(target_os = "linux")]
    pub fn signal_as(pid: u32, sig: c_int, uid: u32) -> io::Result<()> {
        let me = euid();
        if uid == me {
            return signal(pid, sig);
        }
        thread_euid(uid)?;
        let sent = signal(pid, sig);
        if let Err(e) = thread_euid(me) {
            eprintln!("wasmkernel-server: the spawner thread did not take uid {me} back: {e}");
            std::process::abort();
        }
        sent
    }

    #[cfg(target_os = "linux")]
    fn thread_euid(uid: u32) -> io::Result<()> {
        let keep = libc::c_long::from(libc::uid_t::MAX);
        // SAFETY: setresuid takes integers; -1 keeps the real and saved uids.
        match unsafe { libc::syscall(libc::SYS_setresuid, keep, libc::c_long::from(uid), keep) } {
            0 => Ok(()),
            _ => Err(io::Error::last_os_error()),
        }
    }

    pub fn euid() -> u32 {
        // SAFETY: geteuid has no preconditions.
        unsafe { libc::geteuid() }
    }

    pub fn uid() -> u32 {
        // SAFETY: getuid has no preconditions.
        unsafe { libc::getuid() }
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// macOS gives a new socket close-on-exec only after it exists, so a spawn in between would hand
/// it to the child: a spawn holds this for writing, the making of a socket for reading. Linux
/// makes every fd with close-on-exec at once.
static FDS: RwLock<()> = RwLock::new(());

/// While a socket is made.
fn making_fds() -> Option<RwLockReadGuard<'static, ()>> {
    cfg!(target_os = "macos").then(|| FDS.read().unwrap_or_else(|e| e.into_inner()))
}

/// While a child is spawned.
fn spawning() -> Option<RwLockWriteGuard<'static, ()>> {
    cfg!(target_os = "macos").then(|| FDS.write().unwrap_or_else(|e| e.into_inner()))
}

/// A worker that answered its first call and took every list of its account.
#[derive(Debug, Clone)]
struct Worker {
    uid: u32,
    pid: u32,
    /// Which start made it.
    start: u64,
    socket: PathBuf,
    started_at: SystemTime,
    /// The calls sent to it whose answer's head has not come yet.
    in_flight: usize,
    /// The calls sent to it so far.
    calls: u64,
}

#[derive(Default)]
struct Table {
    workers: BTreeMap<String, Worker>,
    /// Each account's worker process from its spawn until it is reaped: it holds the account's
    /// folder while it starts, runs and ends, so no other may start meanwhile.
    holders: HashMap<String, u32>,
    /// One start at a time per account; `set_egress` holds it too, so a start's lists are the
    /// latest.
    gates: HashMap<String, Arc<tokio::sync::Mutex<()>>>,
    /// The latest list of each owner key.
    egress: BTreeMap<String, (Network, Vec<String>)>,
    /// The builder processes from their spawn until they are reaped.
    builders: HashSet<u32>,
    stopping: bool,
    starts: u64,
}

/// What the supervisor and its spawner thread share.
struct Shared {
    table: Mutex<Table>,
    /// Bumped at each reaped exit.
    exits: watch::Sender<u64>,
}

impl Shared {
    fn exited(&self, pid: u32, status: ExitStatus) {
        let mut state = lock(&self.table);
        // A builder's end is in its report, which its build logs.
        let builder = state.builders.remove(&pid);
        let account = state
            .holders
            .iter()
            .find(|(_, p)| **p == pid)
            .map(|(account, _)| account.clone());
        if let Some(account) = &account {
            state.holders.remove(account);
            if state.workers.get(account).is_some_and(|w| w.pid == pid) {
                state.workers.remove(account);
            }
        }
        drop(state);
        if !status.success() && !builder {
            let whose = account.map_or_else(String::new, |a| format!(" of account {a}"));
            eprintln!("wasmkernel-server: the worker{whose} (pid {pid}) ended: {status}");
        }
        self.exits.send_modify(|n| *n += 1);
    }
}

/// How a child starts: as a uid of its own when the pod confines, and in a cgroup when the pod
/// has them.
#[derive(Debug, Clone, Default)]
struct Start {
    uid: Option<u32>,
    /// Its cgroup's `cgroup.procs`.
    #[cfg_attr(not(target_os = "linux"), allow(dead_code))]
    cgroup: Option<PathBuf>,
}

/// An order to the spawner thread.
enum Order {
    Spawn {
        account: String,
        args: Vec<OsString>,
        listener: StdUnixListener,
        start: Start,
        /// For the `Spawned` it answers.
        orders: mpsc::Sender<Order>,
        done: oneshot::Sender<io::Result<Spawned>>,
    },
    /// A builder with `args`, its stdin and stdout piped.
    Build {
        args: Vec<OsString>,
        start: Start,
        done: oneshot::Sender<io::Result<Builder>>,
    },
    Signal(u32, i32),
}

/// A spawned builder: its stdout carries its report, and the close of its stdin tells it that
/// its base is installed.
struct Builder {
    pid: u32,
    stdin: Option<ChildStdin>,
    stdout: Option<ChildStdout>,
}

/// A spawned worker that no start has claimed yet: it gets SIGKILL when this drops, also unread
/// in its channel, so a start that is cut off leaves no process behind.
struct Spawned {
    pid: u32,
    claimed: bool,
    orders: mpsc::Sender<Order>,
}

impl Spawned {
    fn claim(mut self) {
        self.claimed = true;
    }
}

impl Drop for Spawned {
    fn drop(&mut self) {
        if !self.claimed {
            let _ = self.orders.send(Order::Signal(self.pid, sys::SIGKILL));
        }
    }
}

/// The spawner thread's orders. When the supervisor goes, the thread kills what it spawned.
struct Spawner {
    orders: mpsc::Sender<Order>,
}

impl Spawner {
    fn start(exe: PathBuf, shared: Arc<Shared>) -> io::Result<Spawner> {
        let (orders, taken) = mpsc::channel();
        thread::Builder::new()
            .name("wks-spawner".into())
            .spawn(move || spawner(&exe, &taken, &shared))?;
        Ok(Spawner { orders })
    }

    /// A worker of `account` with `args` and `listener` as its fd 3, its folder's holder.
    async fn spawn(
        &self,
        account: &str,
        args: Vec<OsString>,
        listener: StdUnixListener,
        start: Start,
    ) -> io::Result<Spawned> {
        let (done, spawned) = oneshot::channel();
        let order = Order::Spawn {
            account: account.to_string(),
            args,
            listener,
            start,
            orders: self.orders.clone(),
            done,
        };
        self.orders
            .send(order)
            .map_err(|_| io::Error::other("the spawner thread ended"))?;
        spawned
            .await
            .map_err(|_| io::Error::other("the spawner thread ended"))?
    }

    /// A builder with `args`.
    async fn build(&self, args: Vec<OsString>, start: Start) -> io::Result<Builder> {
        let (done, built) = oneshot::channel();
        self.orders
            .send(Order::Build { args, start, done })
            .map_err(|_| io::Error::other("the spawner thread ended"))?;
        built
            .await
            .map_err(|_| io::Error::other("the spawner thread ended"))?
    }

    /// `sig` to `pid` if it is a child not yet reaped, so its pid is not another process's.
    fn signal(&self, pid: u32, sig: i32) {
        if self.orders.send(Order::Signal(pid, sig)).is_err() {
            eprintln!(
                "wasmkernel-server: warning: signal {sig} to pid {pid} was not sent: the spawner \
                 thread ended"
            );
        }
    }
}

/// A child of the spawner thread and the uid it runs as, if its own.
type Kid = (Child, Option<u32>);

/// The spawner thread: it takes orders and reaps its children until the supervisor goes.
fn spawner(exe: &Path, orders: &mpsc::Receiver<Order>, shared: &Shared) {
    let mut children: Vec<Kid> = Vec::new();
    loop {
        match orders.recv_timeout(REAP_EVERY) {
            Ok(Order::Spawn {
                account,
                args,
                listener,
                start,
                orders,
                done,
            }) => {
                let spawned = spawn(exe, &args, listener, &start).map(|child| {
                    let pid = child.id();
                    lock(&shared.table).holders.insert(account, pid);
                    children.push((child, start.uid));
                    Spawned {
                        pid,
                        claimed: false,
                        orders,
                    }
                });
                // A start already gone: its child ends before the next order, so that no later
                // start of the account runs beside it.
                if let Err(Ok(mut lost)) = done.send(spawned) {
                    lost.claimed = true;
                    end_now(&mut children, lost.pid, shared);
                }
            }
            Ok(Order::Build { args, start, done }) => {
                let built = spawn_builder(exe, &args, &start).map(|mut child| {
                    let pid = child.id();
                    lock(&shared.table).builders.insert(pid);
                    let builder = Builder {
                        pid,
                        stdin: child.stdin.take(),
                        stdout: child.stdout.take(),
                    };
                    children.push((child, start.uid));
                    builder
                });
                if let Err(Ok(lost)) = done.send(built) {
                    end_now(&mut children, lost.pid, shared);
                }
            }
            Ok(Order::Signal(pid, sig)) => {
                if let Some(kid) = children.iter().find(|(c, _)| c.id() == pid)
                    && let Err(e) = signal(kid, sig)
                {
                    eprintln!("wasmkernel-server: warning: signal {sig} to worker {pid}: {e}");
                }
            }
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => {
                for kid in &children {
                    let _ = signal(kid, sys::SIGKILL);
                }
                for (mut child, _) in children {
                    if let Ok(status) = child.wait() {
                        shared.exited(child.id(), status);
                    }
                }
                return;
            }
        }
        children.retain_mut(|(child, _)| match child.try_wait() {
            Ok(Some(status)) => {
                shared.exited(child.id(), status);
                false
            }
            _ => true,
        });
    }
}

/// `sig` to a child not yet reaped, as its own uid when it has one.
fn signal((child, uid): &Kid, sig: i32) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    if let Some(uid) = *uid {
        return sys::signal_as(child.id(), sig, uid);
    }
    let _ = uid;
    sys::signal(child.id(), sig)
}

/// Kills and reaps the child `pid` at once.
fn end_now(children: &mut Vec<Kid>, pid: u32, shared: &Shared) {
    if let Some(i) = children.iter().position(|(c, _)| c.id() == pid) {
        let kid = children.swap_remove(i);
        let _ = signal(&kid, sys::SIGKILL);
        let (mut child, _) = kid;
        if let Ok(status) = child.wait() {
            shared.exited(pid, status);
        }
    }
}

/// `exe` with `args`, its stdin and stdout piped.
fn spawn_builder(exe: &Path, args: &[OsString], start: &Start) -> io::Result<Child> {
    let mut cmd = Command::new(exe);
    cmd.args(args).stdin(Stdio::piped()).stdout(Stdio::piped());
    child_start(&mut cmd, start, None)?;
    let _spawning = spawning();
    cmd.spawn()
}

/// `exe` with `args`, `listener` as its fd 3; the parent's copy closes on return.
fn spawn(
    exe: &Path,
    args: &[OsString],
    listener: StdUnixListener,
    start: &Start,
) -> io::Result<Child> {
    // A dup2 onto its own number would keep close-on-exec, so fd 3 itself is never handed over.
    let listener = match listener.as_raw_fd() == WORKER_SOCKET_FD {
        true => listener.try_clone()?,
        false => listener,
    };
    let mut cmd = Command::new(exe);
    cmd.args(args).stdin(Stdio::null());
    child_start(&mut cmd, start, Some(listener.as_raw_fd()))?;
    let _spawning = spawning();
    cmd.spawn()
}

/// The child's steps before its exec: its cgroup, its uid, its end with the supervisor's
/// spawner thread, `no_new_privs`, and `socket` as fd 3.
#[cfg(target_os = "linux")]
fn child_start(cmd: &mut Command, start: &Start, socket: Option<i32>) -> io::Result<()> {
    use std::os::unix::ffi::OsStrExt;
    let procs = start.cgroup.as_ref();
    let procs = procs
        .map(|p| std::ffi::CString::new(p.as_os_str().as_bytes()))
        .transpose()?;
    let (uid, parent) = (start.uid, std::process::id());
    // SAFETY: the closure makes async-signal-safe calls only (open, write, close, setgroups,
    // setresgid, setresuid, prctl, getppid, _exit, dup2), on memory made before the fork; fd 3
    // belongs to no one in the child.
    unsafe {
        cmd.pre_exec(move || {
            if let Some(procs) = &procs {
                crate::cgroup::enter(procs)?;
            }
            if let Some(uid) = uid {
                crate::confine::drop_to(uid)?;
            }
            crate::confine::die_with(parent)?;
            if uid.is_some() {
                crate::confine::no_new_privs()?;
            }
            match socket {
                Some(fd) => sys::dup_onto(fd, WORKER_SOCKET_FD),
                None => Ok(()),
            }
        });
    }
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn child_start(cmd: &mut Command, _start: &Start, socket: Option<i32>) -> io::Result<()> {
    if let Some(fd) = socket {
        // SAFETY: the closure runs dup2 alone, which is async-signal-safe, and fd 3 belongs to no
        // one in the child.
        unsafe {
            cmd.pre_exec(move || sys::dup_onto(fd, WORKER_SOCKET_FD));
        }
    }
    Ok(())
}

/// `path` as a real folder of `mode` and of uid `owner`, made if missing. A folder of another
/// uid is refused: another uid could have made it to read what goes in.
fn folder(path: &Path, mode: u32, owner: u32) -> Result<(), StartError> {
    let failed = |e: String| StartError::Failed(e);
    match fs::DirBuilder::new().mode(mode & 0o777).create(path) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(failed(format!("cannot make {}: {e}", path.display()))),
    }
    let meta =
        fs::symlink_metadata(path).map_err(|e| failed(format!("{}: {e}", path.display())))?;
    if !meta.is_dir() {
        return Err(StartError::Refused(format!(
            "{} is not a folder",
            path.display()
        )));
    }
    if meta.uid() != owner {
        return Err(StartError::Refused(format!(
            "{} is a folder of uid {}; the supervisor needs its own, of uid {owner}",
            path.display(),
            meta.uid()
        )));
    }
    if meta.permissions().mode() & 0o7777 != mode {
        fs::set_permissions(path, Permissions::from_mode(mode))
            .map_err(|e| failed(format!("cannot set the mode of {}: {e}", path.display())))?;
    }
    Ok(())
}

/// The refusals of a start that would not confine as the config says: with `confine = true`, a
/// supervisor that is not uid 0 or a kernel without landlock ABI 4; with `confine = false` on
/// Linux, no `allow_unconfined`.
fn check_confinement(s: &SandboxesConfig) -> Result<(), StartError> {
    let refused = |why: String| Err(StartError::Refused(why));
    match (s.confine, cfg!(target_os = "linux")) {
        (true, false) => refused("[sandboxes] confine = true needs Linux; set it false".into()),
        (true, true) => {
            let uid = sys::euid();
            if uid != 0 {
                return refused(format!(
                    "[sandboxes] confine = true needs the supervisor to run as uid 0, not {uid}: \
                     it starts each worker as a uid of its own"
                ));
            }
            #[cfg(target_os = "linux")]
            crate::confine::check_abi().map_err(StartError::Refused)?;
            Ok(())
        }
        (false, true) if !s.allow_unconfined => refused(
            "[sandboxes] confine = false on Linux needs allow_unconfined = true: the workers \
             would run as the supervisor's uid, with no landlock and no seccomp"
                .into(),
        ),
        (false, true) => {
            eprintln!("wasmkernel-server: warning: {UNCONFINED}");
            Ok(())
        }
        (false, false) => Ok(()),
    }
}

/// With confinement each worker runs as its own uid, which the pod's user namespace must map.
#[cfg(target_os = "linux")]
fn check_uid_map(first: u32, count: u32) -> Result<(), StartError> {
    const MAP: &str = "/proc/self/uid_map";
    let map = fs::read_to_string(MAP)
        .map_err(|e| StartError::Refused(format!("cannot read {MAP}: {e}")))?;
    if let Some(warning) = crate::uids::identity_warning(MAP, &map) {
        eprintln!("wasmkernel-server: warning: {warning}");
    }
    crate::uids::check_mapped(MAP, &map, first, count).map_err(StartError::Refused)
}

#[cfg(not(target_os = "linux"))]
fn check_uid_map(_first: u32, _count: u32) -> Result<(), StartError> {
    Ok(())
}

/// The supervisor of one pod's workers.
pub struct Supervisor {
    cfg: ServerConfig,
    config: PathBuf,
    /// The SHA-256 of the internal secret.
    secret: [u8; 32],
    /// The pod's boot id: a worker that starts again is not a new pod.
    boot: String,
    synced: AtomicBool,
    /// `worker_idle_secs`.
    idle: Duration,
    uids: Arc<Uids>,
    shared: Arc<Shared>,
    spawner: Spawner,
    /// `<state_dir>/shared`: the kernel cache and the bases that workers read.
    shared_dir: PathBuf,
    builds: Arc<Builds>,
    /// Each worker and builder runs as a uid of its own.
    confined: bool,
    /// The builders' uid, whose files an install takes: `first_uid - 1`, or this process's.
    builder_uid: u32,
    /// The workers' cgroups, when the pod's cgroup is delegated.
    cgroups: Option<Cgroups>,
}

impl Supervisor {
    /// The supervisor of the sandboxes config at `config`, whose workers and builders run `exe`.
    /// It refuses a start that would not confine as the config says, then makes
    /// `<state_dir>/workers` and `builds` (mode 1733: others may make a folder there, not list
    /// it) and `run` (0700, the workers' sockets), all its own, and compiles the kernel cache in
    /// `shared/cache`: a kernel of the config's own set that does not compile fails the start.
    pub fn new(config: &Path, exe: PathBuf) -> Result<Arc<Supervisor>, StartError> {
        let failed = |e: String| StartError::Failed(e);
        let cfg =
            ServerConfig::load_for(config, Mode::Sandboxes).map_err(|e| failed(e.to_string()))?;
        let Some(sandboxes) = cfg.sandboxes.clone() else {
            return Err(failed("sandboxes mode needs [sandboxes]".into()));
        };
        check_confinement(&sandboxes)?;
        let secret = config::read_secret(&sandboxes.internal_secret_file)
            .map_err(|e| failed(e.to_string()))?;
        let confined = sandboxes.confine;
        if confined {
            check_uid_map(sandboxes.first_uid, sandboxes.uid_count)?;
        }
        let (state_dir, me) = (&cfg.state_dir, sys::euid());
        fs::create_dir_all(state_dir)
            .map_err(|e| failed(format!("cannot make {}: {e}", state_dir.display())))?;
        folder(&state_dir.join("workers"), 0o1733, me)?;
        folder(&state_dir.join("builds"), 0o1733, me)?;
        folder(&state_dir.join("run"), 0o700, me)?;
        let uids =
            Uids::load(state_dir, sandboxes.first_uid, sandboxes.uid_count).map_err(failed)?;
        uids.check_range().map_err(StartError::Refused)?;
        let shared_dir = bases::shared_dir(state_dir);
        bases::precompile(&cfg, &shared_dir).map_err(failed)?;
        let cgroups = match confined.then(Cgroups::find) {
            Some(Ok(cgroups)) => Some(cgroups),
            Some(Err(why)) => {
                eprintln!(
                    "wasmkernel-server: no delegated cgroup; plan caps and pod limits bound the \
                     workers ({why})"
                );
                None
            }
            None => None,
        };
        let shared = Arc::new(Shared {
            table: Mutex::new(Table::default()),
            exits: watch::Sender::new(0),
        });
        let spawner = Spawner::start(exe, shared.clone())
            .map_err(|e| failed(format!("no spawner thread: {e}")))?;
        Ok(Arc::new(Supervisor {
            secret: Sha256::digest(secret.as_bytes()).into(),
            boot: names::random_hex(8),
            synced: AtomicBool::new(false),
            idle: Duration::from_secs(sandboxes.worker_idle_secs),
            uids: Arc::new(uids),
            shared,
            spawner,
            shared_dir,
            builds: Arc::new(Builds::default()),
            confined,
            builder_uid: if confined {
                sandboxes.first_uid - 1
            } else {
                me
            },
            cgroups,
            cfg,
            config: config.to_path_buf(),
        }))
    }

    /// The config it was started with.
    pub fn config(&self) -> &ServerConfig {
        &self.cfg
    }

    /// The bases its builders built so far.
    pub fn builds(&self) -> u64 {
        self.builds.built()
    }

    fn router(self: &Arc<Self>) -> Router {
        Router::new()
            .route("/internal/v1/_workers", get(workers))
            .route("/internal/v1/{method}", post(call))
            .fallback(|| async {
                internal::error_answer(StatusCode::NOT_FOUND, "internal", "no such internal route")
            })
            .layer(middleware::from_fn_with_state(self.clone(), guard))
            .with_state(self.clone())
    }

    fn table(&self) -> MutexGuard<'_, Table> {
        lock(&self.shared.table)
    }

    fn gate(&self, account: &str) -> Arc<tokio::sync::Mutex<()>> {
        let mut state = self.table();
        state.gates.entry(account.to_string()).or_default().clone()
    }

    fn running(&self, account: &str) -> Option<Worker> {
        self.table().workers.get(account).cloned()
    }

    /// Waits until `done` holds, for up to `within`; whether it holds.
    async fn until(&self, done: impl Fn(&Table) -> bool, within: Duration) -> bool {
        let mut exits = self.shared.exits.subscribe();
        let deadline = tokio::time::Instant::now() + within;
        loop {
            if done(&self.table()) {
                return true;
            }
            if !matches!(
                tokio::time::timeout_at(deadline, exits.changed()).await,
                Ok(Ok(()))
            ) {
                return done(&self.table());
            }
        }
    }

    /// Waits for the exit of `pid`, a worker or a builder, killing it if it does not end in time:
    /// whether it ended.
    async fn ended(&self, pid: u32) -> bool {
        let gone = |state: &Table| {
            !state.holders.values().any(|p| *p == pid) && !state.builders.contains(&pid)
        };
        if self.until(gone, EXIT_WAIT).await {
            return true;
        }
        self.spawner.signal(pid, sys::SIGKILL);
        self.until(gone, EXIT_WAIT).await
    }

    /// The worker of `account` for one call, started if there is none. `stale` is a start whose
    /// worker a call found gone. Before a start the account's last process ends (one gone stale,
    /// one leaving, or one whose start was cut off), as the next one uses its folder.
    async fn worker(
        &self,
        account: &str,
        plan: Option<&str>,
        stale: Option<u64>,
    ) -> Result<Picked<'_>, ServiceError> {
        let gate = self.gate(account);
        let _starting = gate.lock().await;
        let holder = {
            let mut state = self.table();
            if let Some(worker) = state.workers.get_mut(account)
                && Some(worker.start) != stale
            {
                worker.in_flight += 1;
                worker.calls += 1;
                return Ok(self.picked(account, worker.clone()));
            }
            state.holders.get(account).copied()
        };
        if let Some(pid) = holder
            && !self.ended(pid).await
        {
            return Err(ServiceError::Internal(format!(
                "the worker of account {account} (pid {pid}) did not end"
            )));
        }
        let worker = self.start(account, plan).await?;
        Ok(self.picked(account, worker))
    }

    fn picked(&self, account: &str, worker: Worker) -> Picked<'_> {
        Picked {
            sup: self,
            account: account.to_string(),
            worker,
        }
    }

    /// A new worker of `account`, under its gate: spawned, its first answer, then each list of
    /// the account, before any call reaches it. It counts the call that started it in flight.
    /// Its cgroup, if the pod has them, gets the caps of `plan`, the plan of that call.
    async fn start(&self, account: &str, plan: Option<&str>) -> Result<Worker, ServiceError> {
        if self.table().stopping {
            return Err(ServiceError::ServerFull(
                "the sandboxes are stopping".into(),
            ));
        }
        let uids = self.uids.clone();
        let owner = account.to_string();
        let uid = tokio::task::spawn_blocking(move || uids.of(&owner))
            .await
            .map_err(|e| ServiceError::Internal(format!("the uid lookup failed: {e}")))??;
        let socket = self.cfg.state_dir.join("run").join(format!("{uid}.sock"));
        let not_started = |why: String| {
            ServiceError::Internal(format!(
                "the worker of account {account} did not start: {why}"
            ))
        };
        if let Err(e) = fs::remove_file(&socket)
            && e.kind() != io::ErrorKind::NotFound
        {
            return Err(not_started(format!("{}: {e}", socket.display())));
        }
        let made = making_fds();
        let listener = StdUnixListener::bind(&socket);
        drop(made);
        let listener = listener.map_err(|e| not_started(format!("{}: {e}", socket.display())))?;
        let args: Vec<OsString> = vec![
            "worker".into(),
            "--config".into(),
            self.config.clone().into(),
            "--account".into(),
            account.into(),
            "--uid".into(),
            uid.to_string().into(),
            "--socket-fd".into(),
            WORKER_SOCKET_FD.to_string().into(),
        ];
        let start = self
            .child(uid, account, plan)
            .map_err(|e| not_started(format!("its cgroup: {e}")))?;
        let spawned = self
            .spawner
            .spawn(account, args, listener, start)
            .await
            .map_err(|e| not_started(e.to_string()))?;
        let pid = spawned.pid;
        let worker = {
            let mut state = self.table();
            state.starts += 1;
            Worker {
                uid,
                pid,
                start: state.starts,
                socket,
                started_at: SystemTime::now(),
                in_flight: 1,
                calls: 1,
            }
        };
        if let Err(why) = self.ready(&worker, account).await {
            drop(spawned);
            self.ended(pid).await;
            return Err(not_started(why));
        }
        let mut state = self.table();
        if state.holders.get(account) != Some(&pid) {
            return Err(not_started("it ended as it started".into()));
        }
        state.workers.insert(account.to_string(), worker.clone());
        spawned.claim();
        Ok(worker)
    }

    /// How the worker of `account`, of `uid`, starts: as `uid` when the pod confines, in its
    /// cgroup with the caps of `plan` when the pod has them; a plan not in `[plans]` gets the
    /// server's.
    fn child(&self, uid: u32, account: &str, plan: Option<&str>) -> io::Result<Start> {
        if !self.confined && cfg!(target_os = "linux") {
            eprintln!(
                "wasmkernel-server: warning: the worker of account {account} runs unconfined"
            );
        }
        let cgroup = match &self.cgroups {
            Some(cgroups) => {
                let (memory, cpus) = match plan.and_then(|p| self.cfg.plans.get(p)) {
                    Some(p) => cgroup::limits(p.max_memory_mib, p.max_cpus, p.max_live),
                    None => {
                        eprintln!(
                            "wasmkernel-server: the plan {plan:?} of account {account} is not in \
                             [plans]: its worker's cgroup gets the server's caps"
                        );
                        let server = &self.cfg.server;
                        cgroup::limits(server.max_memory_mib, server.max_cpus, 1)
                    }
                };
                Some(cgroups.prepare(uid, memory, cpus)?)
            }
            None => None,
        };
        Ok(Start {
            uid: self.confined.then_some(uid),
            cgroup,
        })
    }

    /// A new worker's first answer, then every list of its account.
    async fn ready(&self, worker: &Worker, account: &str) -> Result<(), String> {
        worker_call(worker, account, "boot_id", br#"{"host":"worker"}"#.to_vec()).await?;
        let lists: Vec<SetEgressCall> = self
            .table()
            .egress
            .iter()
            .filter(|(key, _)| caller::split_owner_key(key).0 == account)
            .map(|(key, (network, hosts))| SetEgressCall {
                owner_key: key.clone(),
                network: *network,
                hosts: hosts.clone(),
            })
            .collect();
        for list in lists {
            let body = serde_json::to_vec(&list).map_err(|e| e.to_string())?;
            worker_call(worker, account, "set_egress", body).await?;
        }
        Ok(())
    }

    /// `account`'s worker leaves if it is still `seen`, with no call sent to it since and none in
    /// flight: out of the table, so that calls wait for its end, then SIGTERM, which saves its
    /// kept sandboxes. It holds its folder until it is reaped.
    fn retire(&self, account: &str, seen: &Worker) {
        let gate = self.gate(account);
        let Ok(_retiring) = gate.try_lock() else {
            return;
        };
        let mut state = self.table();
        let unchanged = state
            .workers
            .get(account)
            .is_some_and(|w| w.start == seen.start && w.calls == seen.calls && w.in_flight == 0);
        if !unchanged || state.stopping {
            return;
        }
        state.workers.remove(account);
        drop(state);
        self.spawner.signal(seen.pid, sys::SIGTERM);
    }

    fn synced_call(&self, body: &[u8]) -> Result<Response, ServiceError> {
        let c: SyncedCall = internal::parse(body, "body")?;
        if let Some(e) = internal::not_this_boot(&self.boot, &c) {
            return Err(e);
        }
        self.synced.store(true, Ordering::SeqCst);
        json_answer(&Empty {})
    }

    /// Stored, and sent to the account's worker when one runs; a new one gets it at its start.
    async fn set_egress(&self, headers: &HeaderMap, body: &[u8]) -> Result<Response, ServiceError> {
        let c: SetEgressCall = internal::parse(body, "body")?;
        internal::check_account(headers, &c.owner_key)?;
        let account = caller::split_owner_key(&c.owner_key).0;
        let gate = self.gate(account);
        let _sending = gate.lock().await;
        let list = (c.network, c.hosts.clone());
        self.table().egress.insert(c.owner_key.clone(), list);
        if let Some(worker) = self.running(account)
            && let Err(e) = worker_call(&worker, account, "set_egress", body.to_vec()).await
        {
            return Err(ServiceError::Busy(format!(
                "the worker of account {account} did not take the list of {}: {e}",
                c.owner_key
            )));
        }
        json_answer(&Empty {})
    }

    /// Through the account's running worker, in flight from before its body comes; an account
    /// with none has nothing live, as every name rests on disk, and no worker starts for it.
    async fn states(&self, req: Request) -> Result<Response, ServiceError> {
        let account = account_of(req.headers())?;
        let (parts, body) = req.into_parts();
        let running = self.table().workers.get_mut(&account).map(|worker| {
            worker.in_flight += 1;
            worker.calls += 1;
            worker.clone()
        });
        if let Some(worker) = running {
            let picked = self.picked(&account, worker);
            if let Ok(stream) = connect(&picked.worker.socket).await {
                return self
                    .forward("states", &parts.headers, body, picked, stream)
                    .await;
            }
        }
        let body = read_body(body).await?;
        let c: StatesCall = internal::parse(&body, "body")?;
        internal::check_account(&parts.headers, &c.at.owner_key)?;
        json_answer(&StatesAnswer {
            states: vec![StateWire::Suspended; c.names.len()],
        })
    }

    /// `start`, whose small body is kept: a worker that finds no base for its profile answers
    /// `no-base` with the profile, whose base a builder then builds before the one resend. The
    /// profile built is the one in the router's body; a worker that names another is refused.
    async fn start_call(self: &Arc<Self>, req: Request) -> Result<Response, ServiceError> {
        let (parts, body) = req.into_parts();
        let body = read_body(body).await?;
        let first = self
            .proxy("start", &parts.headers, Body::from(body.clone()))
            .await?;
        let named = match no_base(first).await? {
            Ok(answer) => return Ok(answer),
            Err(profile) => profile,
        };
        let key = internal::parse::<On>(&body, "body")?.at.profile;
        if ProfileKey::from_canonical(&named).as_ref() != Some(&key) {
            let account = account_of(&parts.headers)?;
            return Err(ServiceError::Internal(format!(
                "the worker of account {account} answered no-base for {named:?}, not the call's \
                 profile {}",
                key.id()
            )));
        }
        self.build_base(&key).await?;
        let again = self
            .proxy("start", &parts.headers, Body::from(body))
            .await?;
        match no_base(again).await? {
            Ok(answer) => Ok(answer),
            Err(_) => Err(ServiceError::Internal(format!(
                "profile {} had no base after its build",
                key.id()
            ))),
        }
    }

    /// The base of `key` in `shared/bases`, by one builder however many calls wait for it.
    async fn build_base(self: &Arc<Self>, key: &ProfileKey) -> Result<(), ServiceError> {
        let (sup, k) = (self.clone(), key.clone());
        self.builds
            .once(key.id(), async move { sup.run_build(&k).await })
            .await
    }

    /// A builder for `key`, its report, the install of what it built, then its end.
    async fn run_build(&self, key: &ProfileKey) -> Result<(), ServiceError> {
        if self.table().stopping {
            return Err(ServiceError::ServerFull(
                "the sandboxes are stopping".into(),
            ));
        }
        let failed = |why: String| {
            ServiceError::Internal(format!("the base of profile {}: {why}", key.id()))
        };
        let out = bases::build_dir(&self.cfg.state_dir, self.builder_uid, key);
        let args: Vec<OsString> = vec![
            "builder".into(),
            "--config".into(),
            self.config.clone().into(),
            "--profile".into(),
            b64::encode(key.canonical().as_bytes()).into(),
            "--out".into(),
            out.clone().into(),
        ];
        let start = Start {
            uid: self.confined.then_some(self.builder_uid),
            cgroup: None,
        };
        let mut builder = self
            .spawner
            .build(args, start)
            .await
            .map_err(|e| failed(format!("no builder: {e}")))?;
        let stdout = builder.stdout.take();
        let report = tokio::task::spawn_blocking(move || read_report(stdout))
            .await
            .map_err(|e| failed(e.to_string()))
            .and_then(|r| r.map_err(failed));
        let done = match report {
            Ok(Report::Present) => Ok(()),
            Ok(Report::Built) => {
                self.builds.count_built();
                let (builds, bases) = (
                    self.builds.clone(),
                    profiles::shared_bases(&self.shared_dir),
                );
                let (from, owner) = (self.cfg.state_dir.join("builds"), self.builder_uid);
                let (cfg, profile) = (self.cfg.clone(), key.clone());
                let installed = tokio::task::spawn_blocking(move || {
                    let name = bases::base_name(&cfg, &profile)
                        .map_err(|e| io::Error::other(e.to_string()))?;
                    let _one = lock(&builds.installing);
                    bases::install(&from, &out, &bases, owner, &name)
                })
                .await
                .unwrap_or_else(|e| Err(io::Error::other(e.to_string())));
                match installed {
                    Ok(()) => Ok(()),
                    Err(e) if bases::no_space(&e) => {
                        eprintln!(
                            "wasmkernel-server: the base of profile {} was not installed: {e}",
                            key.id()
                        );
                        Err(ServiceError::ServerFull(bases::NO_SPACE.into()))
                    }
                    Err(e) => Err(failed(format!("not installed: {e}"))),
                }
            }
            Ok(Report::Failed {
                no_space: true,
                message,
            }) => {
                eprintln!(
                    "wasmkernel-server: the base of profile {} was not built: {message}",
                    key.id()
                );
                Err(ServiceError::ServerFull(bases::NO_SPACE.into()))
            }
            Ok(Report::Failed { message, .. }) => Err(failed(format!("not built: {message}"))),
            Err(e) => Err(e),
        };
        // The close of its stdin: the builder removes its folder and ends.
        drop(builder.stdin.take());
        if !self.ended(builder.pid).await {
            eprintln!(
                "wasmkernel-server: warning: the builder of profile {} (pid {}) did not end",
                key.id(),
                builder.pid
            );
        }
        done
    }

    /// `method` on the worker of the call's account, `body` sent as it comes and the answer
    /// streamed. A worker found gone before the call reached it is started again; one that ends
    /// during the call makes it `Busy`, which the router stores, as the call may have run.
    async fn proxy(
        &self,
        method: &str,
        headers: &HeaderMap,
        body: Body,
    ) -> Result<Response, ServiceError> {
        let account = account_of(headers)?;
        let plan = headers.get(PLAN_HEADER).and_then(|v| v.to_str().ok());
        let mut stale = None;
        let (picked, stream) = loop {
            let picked = self.worker(&account, plan, stale).await?;
            match connect(&picked.worker.socket).await {
                Ok(stream) => break (picked, stream),
                Err(_) if stale.is_none() => stale = Some(picked.worker.start),
                Err(e) => {
                    return Err(ServiceError::Internal(format!(
                        "the new worker of account {account} took no call: {e}"
                    )));
                }
            }
        };
        self.forward(method, headers, body, picked, stream).await
    }

    /// The call on `picked`'s worker over `stream`.
    async fn forward(
        &self,
        method: &str,
        headers: &HeaderMap,
        body: Body,
        picked: Picked<'_>,
        stream: UnixStream,
    ) -> Result<Response, ServiceError> {
        let account = picked.account.clone();
        let mut to_worker =
            HttpRequest::post(format!("{CALL_PATH}{method}")).header(HOST, "worker");
        for name in [
            "content-type",
            "content-length",
            ACCOUNT_HEADER,
            CALL_HEADER,
        ] {
            if let Some(value) = headers.get(name) {
                to_worker = to_worker.header(name, value);
            }
        }
        let to_worker = to_worker.body(body).map_err(|e| {
            ServiceError::Internal(format!("a call to a worker did not build: {e}"))
        })?;
        let sent = send(stream, to_worker).await;
        // The answer's head came, or none will: the call is no longer in flight.
        let pid = picked.worker.pid;
        drop(picked);
        let answer = match sent {
            Ok(answer) => answer,
            Err(e) => {
                eprintln!(
                    "wasmkernel-server: {method} on the worker of account {account} (pid {pid}) \
                     had no answer: {e}"
                );
                return Err(ServiceError::Busy(RESTARTED.into()));
            }
        };
        let (parts, incoming) = answer.into_parts();
        let length = parts.headers.get(CONTENT_LENGTH);
        let length = length.and_then(|v| v.to_str().ok()?.parse::<u64>().ok());
        if length.is_none_or(|n| n > INTERNAL_ANSWER_LIMIT) {
            return Err(ServiceError::Internal(format!(
                "the worker of account {account} (pid {pid}) answered {method} with {length:?} \
                 bytes; at most {INTERNAL_ANSWER_LIMIT} are taken"
            )));
        }
        let mut resp = Response::new(Body::new(incoming));
        *resp.status_mut() = parts.status;
        for name in ["content-type", "content-length", ENTRIES_HEADER] {
            if let Some(value) = parts.headers.get(name) {
                resp.headers_mut().insert(name, value.clone());
            }
        }
        match resp.status().is_success() {
            true => Ok(resp),
            false => no_new_boot(resp, &account).await,
        }
    }

    /// No new worker or builder from now on; each one running ends as at SIGTERM, a worker
    /// saving its kept sandboxes.
    fn begin_stop(&self) {
        let pids: Vec<u32> = {
            let mut state = self.table();
            state.stopping = true;
            let builders = state.builders.iter().copied();
            state.holders.values().copied().chain(builders).collect()
        };
        for pid in pids {
            self.spawner.signal(pid, sys::SIGTERM);
        }
    }

    /// The end of a stop: every worker has ended, the last ones killed after `STOP_WAIT`.
    async fn finish_stop(&self) {
        self.begin_stop();
        let none = |state: &Table| state.holders.is_empty() && state.builders.is_empty();
        if self.until(none, STOP_WAIT).await {
            return;
        }
        let pids: Vec<u32> = {
            let state = self.table();
            let builders = state.builders.iter().copied();
            state.holders.values().copied().chain(builders).collect()
        };
        eprintln!(
            "wasmkernel-server: warning: {} process(es) did not end within {} s; they are killed",
            pids.len(),
            STOP_WAIT.as_secs()
        );
        for pid in pids {
            self.spawner.signal(pid, sys::SIGKILL);
        }
        self.until(none, EXIT_WAIT).await;
    }
}

/// A call's worker, counted in its `in_flight` until this drops: when the answer's head came,
/// or when the call is dropped.
struct Picked<'a> {
    sup: &'a Supervisor,
    account: String,
    worker: Worker,
}

impl Drop for Picked<'_> {
    fn drop(&mut self) {
        let mut state = self.sup.table();
        if let Some(w) = state.workers.get_mut(&self.account)
            && w.start == self.worker.start
        {
            w.in_flight = w.in_flight.saturating_sub(1);
        }
    }
}

/// Retires each worker that has been quiet for `idle`, looking every quarter of it, at most
/// `LOOK_AT_MOST` apart, while the supervisor lasts.
async fn retire_idle(sup: Weak<Supervisor>, idle: Duration) {
    let mut every = tokio::time::interval((idle / 4).min(LOOK_AT_MOST));
    every.set_missed_tick_behavior(MissedTickBehavior::Delay);
    loop {
        every.tick().await;
        let Some(sup) = sup.upgrade() else {
            return;
        };
        let seen: Vec<(String, Worker)> = sup
            .table()
            .workers
            .iter()
            .filter(|(_, w)| w.in_flight == 0)
            .map(|(account, w)| (account.clone(), w.clone()))
            .collect();
        for (account, worker) in seen {
            if quiet_of(&worker, &account).await.is_ok_and(|q| q >= idle) {
                sup.retire(&account, &worker);
            }
        }
    }
}

/// The account a call is for, from its header.
fn account_of(headers: &HeaderMap) -> Result<String, ServiceError> {
    let account = headers
        .get(ACCOUNT_HEADER)
        .and_then(|v| std::str::from_utf8(v.as_bytes()).ok())
        .filter(|a| !a.is_empty());
    account.map(str::to_string).ok_or_else(|| {
        ServiceError::Internal(format!("the call has no account in {ACCOUNT_HEADER}"))
    })
}

async fn read_body(body: Body) -> Result<axum::body::Bytes, ServiceError> {
    axum::body::to_bytes(body, INTERNAL_ANSWER_LIMIT as usize)
        .await
        .map_err(|e| ServiceError::Internal(format!("the call's body was not read: {e}")))
}

fn json_answer(value: &impl Serialize) -> Result<Response, ServiceError> {
    let bytes = serde_json::to_vec(value)
        .map_err(|e| ServiceError::Internal(format!("an answer did not serialize: {e}")))?;
    Ok(([(CONTENT_TYPE, "application/json")], bytes).into_response())
}

/// A new connection to a worker's socket, made while no child is spawned. Blocking is safe here:
/// macOS refuses a connect to a full backlog at once.
#[cfg(target_os = "macos")]
async fn connect(socket: &Path) -> io::Result<UnixStream> {
    let made = making_fds();
    let stream = std::os::unix::net::UnixStream::connect(socket);
    drop(made);
    let stream = stream?;
    stream.set_nonblocking(true)?;
    UnixStream::from_std(stream)
}

/// A new connection to a worker's socket, close-on-exec from the start. Async: a blocking connect
/// to a full backlog would wait with no timeout and hold a runtime thread.
#[cfg(not(target_os = "macos"))]
async fn connect(socket: &Path) -> io::Result<UnixStream> {
    UnixStream::connect(socket).await
}

/// A worker's error answer, read whole. Only the supervisor answers `new-boot`, for the pod's
/// process: a worker's would make the router end every account's temporary sandboxes on the
/// host, so it is `internal`.
async fn no_new_boot(answer: Response, account: &str) -> Result<Response, ServiceError> {
    let (parts, body) = answer.into_parts();
    let bytes = axum::body::to_bytes(body, ERROR_ANSWER_LIMIT)
        .await
        .map_err(|e| {
            ServiceError::Internal(format!(
                "the error answer of the worker of account {account} was not read: {e}"
            ))
        })?;
    if serde_json::from_slice::<ErrorAnswer>(&bytes).is_ok_and(|e| e.error.kind == "new-boot") {
        return Err(ServiceError::Internal(format!(
            "the worker of account {account} answered new-boot, which only the supervisor answers"
        )));
    }
    Ok(Response::from_parts(parts, Body::from(bytes)))
}

/// `Err(profile)` if `answer` is a worker's `no-base`, else the answer as it came: from
/// `forward`, so never a worker's `new-boot`.
async fn no_base(answer: Response) -> Result<Result<Response, String>, ServiceError> {
    if answer.status() != StatusCode::SERVICE_UNAVAILABLE {
        return Ok(Ok(answer));
    }
    let (parts, body) = answer.into_parts();
    let bytes = read_body(body).await?;
    if let Ok(e) = serde_json::from_slice::<ErrorAnswer>(&bytes)
        && e.error.kind == "no-base"
    {
        return Ok(Err(e.error.message));
    }
    Ok(Ok(Response::from_parts(parts, Body::from(bytes))))
}

/// A builder's one report line.
fn read_report(stdout: Option<ChildStdout>) -> Result<Report, String> {
    let stdout = stdout.ok_or("the builder has no stdout")?;
    let mut line = String::new();
    BufReader::new(stdout)
        .read_line(&mut line)
        .map_err(|e| format!("the builder's report was not read: {e}"))?;
    serde_json::from_str(line.trim())
        .map_err(|e| format!("the builder ended with no report ({e}): {:?}", line.trim()))
}

/// Warm bases, one after another, while the supervisor lasts.
async fn build_warm(sup: Weak<Supervisor>, keys: Vec<ProfileKey>) {
    for key in keys {
        let Some(sup) = sup.upgrade() else {
            return;
        };
        if let Err(e) = sup.build_base(&key).await {
            eprintln!(
                "wasmkernel-server: warning: the warm base of template {} was not built: {e:?}",
                key.template
            );
        }
    }
}

/// One request on a new connection to a worker.
async fn send(stream: UnixStream, req: Request) -> Result<hyper::Response<Incoming>, hyper::Error> {
    let (mut sender, conn) = http1::handshake(TokioIo::new(stream)).await?;
    tokio::spawn(async move {
        let _ = conn.await;
    });
    sender.send_request(req).await
}

/// A call the supervisor makes itself on `worker`, with `body` as JSON: the answer's body.
async fn worker_call(
    worker: &Worker,
    account: &str,
    method: &str,
    body: Vec<u8>,
) -> Result<Vec<u8>, String> {
    let req = HttpRequest::post(format!("{CALL_PATH}{method}"))
        .header(HOST, "worker")
        .header(ACCOUNT_HEADER, account)
        .header(CONTENT_TYPE, "application/json")
        .body(Body::from(body))
        .map_err(|e| e.to_string())?;
    exchange(worker, req, method, WORKER_CALL_TIME).await
}

/// How long `worker` has been quiet, by its own answer.
async fn quiet_of(worker: &Worker, account: &str) -> Result<Duration, String> {
    let req = HttpRequest::get(QUIET_PATH)
        .header(HOST, "worker")
        .header(ACCOUNT_HEADER, account)
        .body(Body::empty())
        .map_err(|e| e.to_string())?;
    let bytes = exchange(worker, req, "_quiet", QUIET_CALL_TIME).await?;
    let answer: QuietAnswer = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    Ok(Duration::from_millis(answer.quiet_ms))
}

/// `req` on a new connection to `worker`, answered within `within`: the answer's body.
async fn exchange(
    worker: &Worker,
    req: Request,
    what: &str,
    within: Duration,
) -> Result<Vec<u8>, String> {
    let call = async {
        let stream = connect(&worker.socket)
            .await
            .map_err(|e| format!("{}: {e}", worker.socket.display()))?;
        let answer = send(stream, req).await.map_err(|e| e.to_string())?;
        let status = answer.status();
        let bytes = axum::body::to_bytes(Body::new(answer.into_body()), 1 << 20)
            .await
            .map_err(|e| e.to_string())?;
        match status.is_success() {
            true => Ok(bytes.to_vec()),
            false => Err(format!(
                "{what} answered {status}: {}",
                String::from_utf8_lossy(&bytes)
            )),
        }
    };
    match tokio::time::timeout(within, call).await {
        Ok(done) => done,
        Err(_) => Err(format!(
            "{what} had no answer within {} s",
            within.as_secs()
        )),
    }
}

/// The secret check and the sync gate before anything reads the body, and the pod's boot id
/// on every answer.
async fn guard(State(sup): State<Arc<Supervisor>>, req: Request, next: Next) -> Response {
    let refused = if !internal::has_secret(req.headers(), &sup.secret) {
        Some(internal::forbidden(
            "missing or wrong X-Wasmkernel-Internal",
        ))
    } else if req.method() == Method::POST && !sup.synced.load(Ordering::SeqCst) {
        internal::refused_before_sync(req.uri().path())
    } else {
        None
    };
    let mut resp = match refused {
        Some(refused) => refused,
        None => next.run(req).await,
    };
    if let Ok(boot) = HeaderValue::from_str(&sup.boot) {
        resp.headers_mut().insert(BOOT_HEADER, boot);
    }
    resp
}

async fn call(
    State(sup): State<Arc<Supervisor>>,
    UrlPath(method): UrlPath<String>,
    req: Request,
) -> Response {
    let done = match method.as_str() {
        "boot_id" => json_answer(&BootAnswer {
            boot_id: sup.boot.clone(),
        }),
        "synced" => match read_body(req.into_body()).await {
            Ok(body) => sup.synced_call(&body),
            Err(e) => Err(e),
        },
        "set_egress" => {
            let (parts, body) = req.into_parts();
            match read_body(body).await {
                Ok(body) => sup.set_egress(&parts.headers, &body).await,
                Err(e) => Err(e),
            }
        }
        "states" => sup.states(req).await,
        "start" => sup.start_call(req).await,
        method => {
            let (parts, body) = req.into_parts();
            sup.proxy(method, &parts.headers, body).await
        }
    };
    done.unwrap_or_else(|e| {
        if let ServiceError::Internal(detail) = &e {
            eprintln!("wasmkernel-server: internal error: {detail}");
        }
        internal::service_error(&e)
    })
}

/// The running workers, for tests and operators: `[{account, uid, pid, started_at}]`.
async fn workers(State(sup): State<Arc<Supervisor>>) -> Response {
    let rows: Vec<serde_json::Value> = sup
        .table()
        .workers
        .iter()
        .map(|(account, w)| {
            let started = w.started_at.duration_since(UNIX_EPOCH);
            json!({
                "account": account,
                "uid": w.uid,
                "pid": w.pid,
                "started_at": started.map_or(0, |d| d.as_secs()),
            })
        })
        .collect();
    axum::Json(rows).into_response()
}

/// The internal API's listener: on macOS each accept holds `making_fds`, so that a child spawned
/// meanwhile gets no copy of the new connection.
struct Accepts(AsyncFd<std::net::TcpListener>);

impl Accepts {
    fn new(listener: TcpListener) -> io::Result<Accepts> {
        let listener = listener.into_std()?;
        listener.set_nonblocking(true)?;
        // SAFETY: the AsyncFd owns the listener, so its fd stays open and the same while it lasts.
        let fd = unsafe { AsyncFd::register(listener) };
        Ok(Accepts(fd.map_err(io::Error::from)?))
    }

    async fn try_accept(&self) -> io::Result<(TcpStream, SocketAddr)> {
        loop {
            let mut ready = self.0.readable().await?;
            let made = making_fds();
            let accepted = ready.try_io(|l| l.get_ref().accept());
            drop(made);
            if let Ok(accepted) = accepted {
                let (stream, addr) = accepted?;
                stream.set_nonblocking(true)?;
                return Ok((TcpStream::from_std(stream)?, addr));
            }
        }
    }
}

impl Listener for Accepts {
    type Io = TcpStream;
    type Addr = SocketAddr;

    async fn accept(&mut self) -> (TcpStream, SocketAddr) {
        loop {
            match self.try_accept().await {
                Ok(accepted) => return accepted,
                // As axum's own TCP listener: a connection that went is skipped, any other
                // error waits a second.
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::ConnectionRefused
                            | io::ErrorKind::ConnectionAborted
                            | io::ErrorKind::ConnectionReset
                    ) => {}
                Err(e) => {
                    eprintln!("wasmkernel-server: warning: an accept failed: {e}");
                    tokio::time::sleep(Duration::from_secs(1)).await;
                }
            }
        }
    }

    fn local_addr(&self) -> io::Result<SocketAddr> {
        self.0.get_ref().local_addr()
    }
}

/// Serves the internal API on `listener` until `stop` completes; the open calls end first, then
/// every worker and builder, as at SIGTERM. Meanwhile the warm bases are built.
pub async fn serve(
    listener: TcpListener,
    sup: Arc<Supervisor>,
    stop: impl Future<Output = ()> + Send + 'static,
) -> io::Result<()> {
    let listener = Accepts::new(listener)?;
    let retiring = tokio::spawn(retire_idle(Arc::downgrade(&sup), sup.idle));
    let warm = sup.cfg.sandboxes.as_ref().map(|s| s.warm_profiles.clone());
    let warm = warm.unwrap_or_default();
    let keys = warm.iter().map(|t| bases::warm_key(&sup.cfg, t)).collect();
    let warming = tokio::spawn(build_warm(Arc::downgrade(&sup), keys));
    let stopping = sup.clone();
    let served = axum::serve(listener, sup.router())
        .with_graceful_shutdown(async move {
            stop.await;
            stopping.begin_stop();
        })
        .await;
    retiring.abort();
    warming.abort();
    sup.finish_stop().await;
    served
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_spawn_whose_start_is_gone_ends_before_the_next_order() {
        let dir = std::env::temp_dir().join(format!("wks-spawner-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let shared = Arc::new(Shared {
            table: Mutex::new(Table::default()),
            exits: watch::Sender::new(0),
        });
        let (orders, taken) = mpsc::channel();
        let order = |n: u32, done| Order::Spawn {
            account: "a".into(),
            args: vec!["30".into()],
            listener: StdUnixListener::bind(dir.join(format!("{n}.sock"))).unwrap(),
            start: Start::default(),
            orders: orders.clone(),
            done,
        };
        // Both orders wait before the thread runs: the first one's start is gone already.
        let (lost, _) = oneshot::channel();
        orders.send(order(1, lost)).unwrap();
        let (done, spawned) = oneshot::channel();
        orders.send(order(2, done)).unwrap();
        let thread = {
            let shared = shared.clone();
            thread::spawn(move || spawner(Path::new("/bin/sleep"), &taken, &shared))
        };
        let second = spawned.blocking_recv().unwrap().unwrap();
        // The first child was killed and reaped before the second spawn.
        assert_eq!(*shared.exits.borrow(), 1);
        let holders = lock(&shared.table).holders.clone();
        assert_eq!(holders, HashMap::from([("a".to_string(), second.pid)]));
        drop(second);
        drop(orders);
        thread.join().unwrap();
        assert!(lock(&shared.table).holders.is_empty());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_folder_of_another_owner_or_mode_is_refused() {
        let dir = std::env::temp_dir().join(format!("wks-folder-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let me = sys::euid();
        folder(&dir, 0o700, me).unwrap();
        folder(&dir, 0o700, me).unwrap();
        // A run/ that another uid made: refused, whatever its mode.
        let e = folder(&dir, 0o700, me + 1).unwrap_err();
        assert_eq!(e.exit_code(), 2);
        assert_eq!(
            e.to_string(),
            format!(
                "{} is a folder of uid {me}; the supervisor needs its own, of uid {}",
                dir.display(),
                me + 1
            )
        );
        let link = dir.with_extension("link");
        let _ = fs::remove_file(&link);
        std::os::unix::fs::symlink(&dir, &link).unwrap();
        let e = folder(&link, 0o700, me).unwrap_err().to_string();
        assert!(e.ends_with("is not a folder"), "{e}");
        let _ = fs::remove_file(&link);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_connect_to_a_worker_that_takes_no_call_returns() {
        let dir = std::env::temp_dir().join(format!("wks-backlog-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("w.sock");
        // Its own thread, so that a connect that blocks fails the test instead of hanging it.
        let (done, answered) = mpsc::channel();
        let socket = path.clone();
        thread::spawn(move || {
            let rt = tokio::runtime::Builder::new_current_thread()
                .enable_all()
                .build()
                .unwrap();
            rt.block_on(async {
                // A worker that takes no call: backlog 1, never an accept.
                let s = tokio::net::UnixSocket::new_stream().unwrap();
                s.bind(&socket).unwrap();
                let _listener = s.listen(1).unwrap();
                let mut kept = Vec::new();
                for _ in 0..3 {
                    kept.push(connect(&socket).await);
                }
                let _ = done.send(kept.iter().map(|c| c.is_ok()).collect::<Vec<_>>());
            });
        });
        let answers = answered.recv_timeout(Duration::from_secs(10));
        let _ = fs::remove_dir_all(&dir);
        // A full backlog is an error at once: EAGAIN on Linux, ECONNREFUSED on macOS.
        let answers = answers.expect("a connect to a full backlog blocked");
        assert_eq!(answers.last(), Some(&false), "{answers:?}");
    }
}
