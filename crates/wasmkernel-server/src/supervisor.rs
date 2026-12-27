// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The `sandboxes` process of a pod. It serves the internal API to the router and runs each
//! account's sandboxes in a worker process of its own (`wasmkernel-server worker`), started on
//! the account's first call and again on the call after it ended. It answers `boot_id`,
//! `set_egress` and `synced` itself and holds the sync gate; it proxies every other call, by its
//! account header, to that account's worker, over a Unix socket in a folder only it can reach.
//! It ends a worker that has been quiet for `worker_idle_secs` with no call in flight; a call
//! that comes meanwhile waits for that end and starts another. One thread, as long-lived as the
//! supervisor, spawns and reaps the workers.

use std::collections::{BTreeMap, HashMap};
use std::ffi::OsString;
use std::fmt::{self, Debug};
use std::fs::{self, Permissions};
use std::future::Future;
use std::io;
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::os::unix::net::UnixListener as StdUnixListener;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::sync::{Arc, Mutex, MutexGuard, Weak};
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
use tokio::net::UnixStream;
use tokio::sync::{oneshot, watch};
use tokio::time::MissedTickBehavior;

use crate::caller;
use crate::config::{self, Mode, Network, ServerConfig};
use crate::internal::{
    self, ACCOUNT_HEADER, BOOT_HEADER, BootAnswer, CALL_HEADER, CALL_PATH, ENTRIES_HEADER, Empty,
    INTERNAL_ANSWER_LIMIT, QUIET_PATH, QuietAnswer, SetEgressCall, StateWire, StatesAnswer,
    StatesCall, SyncedCall,
};
use crate::names;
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

/// The libc calls of the spawn and the folder check.
pub(crate) mod sys {
    use std::ffi::c_int;
    use std::io;

    pub const SIGKILL: c_int = 9;
    pub const SIGTERM: c_int = 15;

    unsafe extern "C" {
        fn dup2(old: c_int, new: c_int) -> c_int;
        safe fn kill(pid: c_int, sig: c_int) -> c_int;
        safe fn geteuid() -> u32;
    }

    /// `old` as `new` too, without close-on-exec. In a child before its exec only.
    ///
    /// # Safety
    /// `new` is closed first if open; nothing in the process may still use it.
    pub unsafe fn dup_onto(old: c_int, new: c_int) -> io::Result<()> {
        // SAFETY: the caller's contract.
        match unsafe { dup2(old, new) } {
            -1 => Err(io::Error::last_os_error()),
            _ => Ok(()),
        }
    }

    pub fn signal(pid: u32, sig: c_int) -> io::Result<()> {
        let pid = c_int::try_from(pid).map_err(io::Error::other)?;
        match kill(pid, sig) {
            -1 => Err(io::Error::last_os_error()),
            _ => Ok(()),
        }
    }

    pub fn euid() -> u32 {
        geteuid()
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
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
        if !status.success() {
            let whose = account.map_or_else(String::new, |a| format!(" of account {a}"));
            eprintln!("wasmkernel-server: the worker{whose} (pid {pid}) ended: {status}");
        }
        self.exits.send_modify(|n| *n += 1);
    }
}

/// An order to the spawner thread.
enum Order {
    Spawn {
        account: String,
        args: Vec<OsString>,
        listener: StdUnixListener,
        /// For the `Spawned` it answers.
        orders: mpsc::Sender<Order>,
        done: oneshot::Sender<io::Result<Spawned>>,
    },
    Signal(u32, i32),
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
    ) -> io::Result<Spawned> {
        let (done, spawned) = oneshot::channel();
        let order = Order::Spawn {
            account: account.to_string(),
            args,
            listener,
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

    /// `sig` to `pid` if it is a child not yet reaped, so its pid is not another process's.
    fn signal(&self, pid: u32, sig: i32) {
        let _ = self.orders.send(Order::Signal(pid, sig));
    }
}

/// The spawner thread: it takes orders and reaps its children until the supervisor goes.
fn spawner(exe: &Path, orders: &mpsc::Receiver<Order>, shared: &Shared) {
    let mut children: Vec<Child> = Vec::new();
    loop {
        match orders.recv_timeout(REAP_EVERY) {
            Ok(Order::Spawn {
                account,
                args,
                listener,
                orders,
                done,
            }) => {
                let spawned = spawn(exe, &args, listener).map(|child| {
                    let pid = child.id();
                    lock(&shared.table).holders.insert(account, pid);
                    children.push(child);
                    Spawned {
                        pid,
                        claimed: false,
                        orders,
                    }
                });
                // A start already gone drops the answer, and with it the child, killed.
                drop(done.send(spawned));
            }
            Ok(Order::Signal(pid, sig)) => {
                if children.iter().any(|c| c.id() == pid)
                    && let Err(e) = sys::signal(pid, sig)
                {
                    eprintln!("wasmkernel-server: warning: signal {sig} to worker {pid}: {e}");
                }
            }
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => {
                for child in &mut children {
                    let _ = child.kill();
                }
                for mut child in children {
                    if let Ok(status) = child.wait() {
                        shared.exited(child.id(), status);
                    }
                }
                return;
            }
        }
        children.retain_mut(|child| match child.try_wait() {
            Ok(Some(status)) => {
                shared.exited(child.id(), status);
                false
            }
            _ => true,
        });
    }
}

/// `exe` with `args`, `listener` as its fd 3; the parent's copy closes on return.
fn spawn(exe: &Path, args: &[OsString], listener: StdUnixListener) -> io::Result<Child> {
    // A dup2 onto its own number would keep close-on-exec, so fd 3 itself is never handed over.
    let listener = match listener.as_raw_fd() == WORKER_SOCKET_FD {
        true => listener.try_clone()?,
        false => listener,
    };
    let fd = listener.as_raw_fd();
    let mut cmd = Command::new(exe);
    cmd.args(args).stdin(Stdio::null());
    // SAFETY: the closure runs dup2 alone, which is async-signal-safe, and fd 3 belongs to no
    // one in the child.
    unsafe {
        cmd.pre_exec(move || sys::dup_onto(fd, WORKER_SOCKET_FD));
    }
    cmd.spawn()
}

/// `path` as a real folder of `mode`, made if missing.
fn folder(path: &Path, mode: u32) -> Result<(), String> {
    match fs::DirBuilder::new().mode(mode & 0o777).create(path) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(format!("cannot make {}: {e}", path.display())),
    }
    let meta = fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_dir() {
        return Err(format!("{} is not a folder", path.display()));
    }
    if meta.permissions().mode() & 0o7777 != mode {
        fs::set_permissions(path, Permissions::from_mode(mode))
            .map_err(|e| format!("cannot set the mode of {}: {e}", path.display()))?;
    }
    Ok(())
}

/// With confinement each worker runs as its own uid, which the pod's user namespace must map.
#[cfg(target_os = "linux")]
fn check_uid_map(first: u32, count: u32) -> Result<(), StartError> {
    const MAP: &str = "/proc/self/uid_map";
    let map = fs::read_to_string(MAP)
        .map_err(|e| StartError::Refused(format!("cannot read {MAP}: {e}")))?;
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
}

impl Supervisor {
    /// The supervisor of the sandboxes config at `config`, whose workers run `exe`. It makes
    /// `<state_dir>/workers` and `builds` (mode 1733: others may make a folder there, not list
    /// it) and `run` (0700, the workers' sockets).
    pub fn new(config: &Path, exe: PathBuf) -> Result<Arc<Supervisor>, StartError> {
        let failed = |e: String| StartError::Failed(e);
        let cfg =
            ServerConfig::load_for(config, Mode::Sandboxes).map_err(|e| failed(e.to_string()))?;
        let Some(sandboxes) = cfg.sandboxes.clone() else {
            return Err(failed("sandboxes mode needs [sandboxes]".into()));
        };
        let secret = config::read_secret(&sandboxes.internal_secret_file)
            .map_err(|e| failed(e.to_string()))?;
        if sandboxes.confine {
            check_uid_map(sandboxes.first_uid, sandboxes.uid_count)?;
        }
        let state_dir = &cfg.state_dir;
        fs::create_dir_all(state_dir)
            .map_err(|e| failed(format!("cannot make {}: {e}", state_dir.display())))?;
        folder(&state_dir.join("workers"), 0o1733).map_err(failed)?;
        folder(&state_dir.join("builds"), 0o1733).map_err(failed)?;
        folder(&state_dir.join("run"), 0o700).map_err(failed)?;
        let uids =
            Uids::load(state_dir, sandboxes.first_uid, sandboxes.uid_count).map_err(failed)?;
        let shared = Arc::new(Shared {
            table: Mutex::new(Table::default()),
            exits: watch::Sender::new(0),
        });
        let spawner = Spawner::start(exe, shared.clone())
            .map_err(|e| failed(format!("no spawner thread: {e}")))?;
        Ok(Arc::new(Supervisor {
            cfg,
            config: config.to_path_buf(),
            secret: Sha256::digest(secret.as_bytes()).into(),
            boot: names::random_hex(8),
            synced: AtomicBool::new(false),
            idle: Duration::from_secs(sandboxes.worker_idle_secs),
            uids: Arc::new(uids),
            shared,
            spawner,
        }))
    }

    /// The config it was started with.
    pub fn config(&self) -> &ServerConfig {
        &self.cfg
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

    /// Waits for `pid`'s exit, killing it if it does not end in time: whether it ended.
    async fn ended(&self, pid: u32) -> bool {
        let gone = |state: &Table| !state.holders.values().any(|p| *p == pid);
        if self.until(gone, EXIT_WAIT).await {
            return true;
        }
        self.spawner.signal(pid, sys::SIGKILL);
        self.until(gone, EXIT_WAIT).await
    }

    /// The worker of `account` for one call, started if there is none. `stale` is a start whose
    /// worker a call found gone. Before a start the account's last process ends (one gone stale,
    /// one leaving, or one whose start was cut off), as the next one uses its folder.
    async fn worker(&self, account: &str, stale: Option<u64>) -> Result<Picked<'_>, ServiceError> {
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
        let worker = self.start(account).await?;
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
    async fn start(&self, account: &str) -> Result<Worker, ServiceError> {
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
        let listener = StdUnixListener::bind(&socket)
            .map_err(|e| not_started(format!("{}: {e}", socket.display())))?;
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
        let spawned = self
            .spawner
            .spawn(account, args, listener)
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

    /// An account with no running worker has nothing live: every name rests on disk.
    async fn states(&self, req: Request) -> Result<Response, ServiceError> {
        let account = account_of(req.headers())?;
        if self.running(&account).is_some() {
            return self.proxy("states", req).await;
        }
        let (parts, body) = req.into_parts();
        let body = read_body(body).await?;
        let c: StatesCall = internal::parse(&body, "body")?;
        internal::check_account(&parts.headers, &c.at.owner_key)?;
        json_answer(&StatesAnswer {
            states: vec![StateWire::Suspended; c.names.len()],
        })
    }

    /// `method` on the worker of the call's account, its body and answer streamed. A worker
    /// found gone before the call reached it is started again; one that ends during the call
    /// makes it `Busy`, which the router stores, as the call may have run.
    async fn proxy(&self, method: &str, req: Request) -> Result<Response, ServiceError> {
        let account = account_of(req.headers())?;
        let (parts, body) = req.into_parts();
        let mut stale = None;
        let (picked, stream) = loop {
            let picked = self.worker(&account, stale).await?;
            match UnixStream::connect(&picked.worker.socket).await {
                Ok(stream) => break (picked, stream),
                Err(_) if stale.is_none() => stale = Some(picked.worker.start),
                Err(e) => {
                    return Err(ServiceError::Internal(format!(
                        "the new worker of account {account} took no call: {e}"
                    )));
                }
            }
        };
        let mut to_worker =
            HttpRequest::post(format!("{CALL_PATH}{method}")).header(HOST, "worker");
        for name in [
            "content-type",
            "content-length",
            ACCOUNT_HEADER,
            CALL_HEADER,
        ] {
            if let Some(value) = parts.headers.get(name) {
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
        let Ok(answer) = sent else {
            return Err(ServiceError::Busy(RESTARTED.into()));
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
        Ok(resp)
    }

    /// No new worker from now on; each one running ends as at SIGTERM, saving its kept
    /// sandboxes.
    fn begin_stop(&self) {
        let pids: Vec<u32> = {
            let mut state = self.table();
            state.stopping = true;
            state.holders.values().copied().collect()
        };
        for pid in pids {
            self.spawner.signal(pid, sys::SIGTERM);
        }
    }

    /// The end of a stop: every worker has ended, the last ones killed after `STOP_WAIT`.
    async fn finish_stop(&self) {
        self.begin_stop();
        let none = |state: &Table| state.holders.is_empty();
        if self.until(none, STOP_WAIT).await {
            return;
        }
        let pids: Vec<u32> = self.table().holders.values().copied().collect();
        eprintln!(
            "wasmkernel-server: warning: {} worker(s) did not end within {} s; they are killed",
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
        let stream = UnixStream::connect(&worker.socket)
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
        method => sup.proxy(method, req).await,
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

/// Serves the internal API on `listener` until `stop` completes; the open calls end first, then
/// every worker, as at SIGTERM.
pub async fn serve<L>(
    listener: L,
    sup: Arc<Supervisor>,
    stop: impl Future<Output = ()> + Send + 'static,
) -> io::Result<()>
where
    L: Listener,
    L::Addr: Debug,
{
    let retiring = tokio::spawn(retire_idle(Arc::downgrade(&sup), sup.idle));
    let stopping = sup.clone();
    let served = axum::serve(listener, sup.router())
        .with_graceful_shutdown(async move {
            stop.await;
            stopping.begin_stop();
        })
        .await;
    retiring.abort();
    sup.finish_stop().await;
    served
}
