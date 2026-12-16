// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The embedding API: the handle of a machine that runs on a thread of its own, and the
//! programs it runs in the guest through kwtty.

use std::fmt;
use std::io::{self, Write};
use std::net::{Shutdown, SocketAddr};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError, Weak};
use std::task::{Context, Poll, Waker};
use std::thread;
use std::time::{Duration, Instant};

use crate::chanloop::{ChanApi, Request, SessionKey};
use crate::commands::{
    CommandCode, CommandError, CommandHandler, CommandOptions, CommandSpec, check_command_name,
};
use crate::console::{Control, Exit};
use crate::disk::Log;
use crate::fetch::{FetchError, FetchRequest, FetchResponse, fetch_over};
use crate::forward::{ForwardId, connect_spec};
use crate::fs::{Errno, Fs};
use crate::machine::{Options, run_machine};
use crate::mounts::{Mount, MountCode, MountError, MountOptions, MountSpec, normalize_mount_path};
use crate::release::Lookup;
use crate::shm::{ShmError, ShmFile, ShmOp, ShmShared, ShmStats};
use crate::snapshot::{Snapshot, SnapshotError, SnapshotOptions};
use crate::stream::{
    Lost, PipeEnd, PipeRx, PipeTx, Read, Waiter, WakeFn, WrittenCount, oneshot, pipe, poll_front,
};
use crate::tasks::LiveTasks;
use crate::tty::{
    Cmd, End, Ends, Exec, OPEN_TIMEOUT, OpenOpts, OpenSpec, Opening, Output, PIPES_SIZE,
    SessionCode, SessionError, Sink, Size, TTY_PORT, User, aborted, kernel_gone, new_session_id,
    over_cap, signal_name,
};
use crate::vsock::ForwardSpec;
use crate::vsockapi::{VsockListener, VsockStats, VsockStream, kernel_exited_error};
use crate::vsockhost::{CONNECT_TIMEOUT, GUEST_CID, VsockCode, VsockError};
use crate::wasiexec::{WasiCore, WasiOptions, WasiServer};
use crate::ws::{GuestWebSocket, WebSocketError, WebSocketOptions, websocket_over};

/// The largest integer Node's numbers hold exactly; a shm size past it is refused as Node does.
const MAX_SAFE_INTEGER: u64 = (1 << 53) - 1;

/// The stack of the thread `cpu`: what the CLI's main thread gives `run`.
const CPU_STACK: usize = 8 << 20;

/// One running machine; any thread can wait on it or stop it. Dropping the last clone stops it:
/// an embedder that wants the machine to run on keeps a clone. What the machine keeps (a host
/// command, a route, a name policy, a mounted `Fs`, `out`, `log`) holds a `WeakMachine` instead:
/// a clone there would keep the machine running after the embedder's last one is gone.
#[derive(Clone)]
pub struct Machine(Arc<Inner>);

/// Why `Machine::start` gave no machine: the exit `run` would have given, and its kind.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StartError {
    pub kind: StartErrorKind,
    pub exit: Exit,
}

/// What kind of failure a `StartError` is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum StartErrorKind {
    /// A restore that does not fit this machine (its CPU count, disks, devices, mounts or
    /// kernel build): the same options are refused again.
    RestoreRefused,
    /// The `Control` was taken by another start (`this Control already ran a machine`).
    ControlUsed,
    /// The `Control` was stopped before the start: the exit is that stop.
    Stopped,
    /// Anything else: a file, a download, a compile, memory, a thread.
    Other,
}

impl fmt::Display for StartError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (code {})", self.exit.reason, self.exit.code)
    }
}

impl std::error::Error for StartError {}

/// A handle that does not keep the machine running (`Machine::downgrade`): what a callback the
/// machine keeps holds to call it.
#[derive(Clone)]
pub struct WeakMachine(Weak<Inner>);

impl WeakMachine {
    /// The machine, while a `Machine` of it lives; None once the last one was dropped.
    pub fn upgrade(&self) -> Option<Machine> {
        self.0.upgrade().map(Machine)
    }
}

impl fmt::Debug for WeakMachine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let alive = self.0.strong_count() > 0;
        f.debug_struct("WeakMachine")
            .field("alive", &alive)
            .finish()
    }
}

/// The CPU count and, once told, the exit.
impl fmt::Debug for Machine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let exit = self.0.exit.peek().and_then(Result::ok);
        f.debug_struct("Machine")
            .field("cpus", &self.0.cpus)
            .field("exit", &exit)
            .finish_non_exhaustive()
    }
}

/// What the clones share. No part of the machine holds it: the embedder's last clone drops it,
/// which stops the machine.
struct Inner {
    control: Arc<Control>,
    chan: Option<ChanApi>,
    shm: Option<Arc<ShmShared>>,
    cpus: u32,
    /// Told when the CPUs have ended.
    exit: Waiter<Exit>,
    /// Told when the machine's thread has returned: the channel and shm are closed.
    joined: Waiter<Exit>,
    wakers: Arc<ExitWakers>,
    default_user: Option<Arc<DefaultUser>>,
    live: Arc<LiveTasks>,
    left_running: Arc<AtomicU32>,
}

/// The wakers of `Machine::poll_wait`, one per task: all are woken at the exit. None after it.
struct ExitWakers(Mutex<Option<Vec<Waker>>>);

impl ExitWakers {
    /// Hooked to `exit`, the waiter's one hook.
    fn on(exit: &Waiter<Exit>) -> Arc<ExitWakers> {
        let w = Arc::new(ExitWakers(Mutex::new(Some(Vec::new()))));
        let hook = w.clone();
        exit.on_done(Arc::new(move || {
            let woken = lock(&hook.0).take();
            woken.into_iter().flatten().for_each(Waker::wake);
        }));
        w
    }

    /// Keeps `waker` unless the same task's is there, or the exit came.
    fn add(&self, waker: &Waker) {
        if let Some(list) = lock(&self.0).as_mut()
            && !list.iter().any(|w| w.will_wake(waker))
        {
            list.push(waker.clone());
        }
    }
}

/// The guest's default account (kwtty.c DEFAULT_USER); kwtty runs as root where /etc/passwd lacks it.
const DEFAULT_USER: &str = "user";
/// What kwtty answers an OPEN that names a user the image lacks.
const NO_USER: &str = "kwtty: no user user";
/// The least time a retry after the warning waits for kwtty.
const MIN_RETRY: Duration = Duration::from_millis(1);
const NO_ACCOUNT: &str = "[host] distro: the image has no account \"user\", so exec() and spawn() run programs as root; pass user: \"root\" to run as root without this warning, or add the account to the image";

/// Where to warn about a missing default account, and whether it is settled: a program asked
/// for it and got it, or the warning went out.
struct DefaultUser {
    log: Log,
    settled: AtomicBool,
}

impl Drop for Inner {
    /// Stops the machine without waiting for its end; a machine that has ended keeps its exit.
    fn drop(&mut self) {
        self.control.stop(Exit {
            code: 1,
            reason: "the last machine handle was dropped".into(),
        });
    }
}

impl Machine {
    /// Returns once the kernel is loaded, compiled and instantiated (with `Options::restore`, its
    /// snapshot restored); Err holds the exit `run` would have returned and its kind. `control`
    /// is this machine's alone: one another start took gives exit 1 `this Control already ran a
    /// machine` (`ControlUsed`), and one stopped before the start gives that stop (`Stopped`).
    /// `out` and `log` are called on the machine's threads and must not block; `log` also on an
    /// `exec` or `spawn` caller's thread, for the distro's missing-account warning. It has no
    /// timeout: a boot may download the kernel or a distro image before it compiles.
    pub fn start(
        opts: Options,
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        log: Box<dyn Write + Send>,
    ) -> Result<Machine, StartError> {
        let lookup = Lookup {
            cwd: opts.cwd.clone(),
            ..Lookup::from_env()
        };
        Machine::start_in(opts, lookup, control, out, log)
    }

    /// `start` with the release lookup `l`, whose `cwd` is `opts.cwd`. `out` and `log` are called
    /// on the machine's threads and must not block.
    pub(crate) fn start_in(
        opts: Options,
        l: Lookup,
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        log: Box<dyn Write + Send>,
    ) -> Result<Machine, StartError> {
        control.claim()?;
        let (done, exit) = oneshot();
        let (over, joined) = oneshot();
        let (booted, boot) = oneshot();
        let c = control.clone();
        let spawned = thread::Builder::new()
            .name("cpu".into())
            .stack_size(CPU_STACK)
            .spawn(move || {
                let on_boot = |b| booted.complete(b);
                let on_exit = |e: &Exit| done.complete(e.clone());
                over.complete(run_machine(opts, &l, c, out, log, on_boot, on_exit));
            });
        if let Err(e) = spawned {
            let exit = Exit {
                code: 1,
                reason: format!("cannot start the machine's thread: {e}"),
            };
            control.stop(exit.clone());
            let kind = StartErrorKind::Other;
            return Err(StartError { kind, exit });
        }
        match boot.wait(None) {
            Some(Ok(Ok(boot))) => Ok(Machine(Arc::new(Inner {
                control,
                chan: boot.chan,
                shm: boot.shm,
                cpus: boot.cpus,
                wakers: ExitWakers::on(&exit),
                exit,
                joined,
                default_user: boot.watch_user.map(|log| {
                    Arc::new(DefaultUser {
                        log,
                        settled: AtomicBool::new(false),
                    })
                }),
                live: boot.live,
                left_running: boot.left_running,
            }))),
            Some(Ok(Err(e))) => Err(e),
            // The thread ended before its boot was told.
            _ => Err(StartError {
                kind: StartErrorKind::Other,
                exit: exit_of(&exit),
            }),
        }
    }

    /// A handle for a callback the machine keeps: it calls the machine without keeping it running.
    pub fn downgrade(&self) -> WeakMachine {
        WeakMachine(Arc::downgrade(&self.0))
    }

    /// The machine's exit, once its CPUs have ended; any number of times, from any clone. A call
    /// that the end aborts (ECONNABORTED, `End::Lost`) returns after it.
    pub fn wait(&self) -> Exit {
        exit_of(&self.0.exit)
    }

    /// `wait` for at most `d`: None while the machine runs.
    pub fn wait_timeout(&self, d: Duration) -> Option<Exit> {
        self.0.exit.wait(Some(d)).map(ended)
    }

    /// `wait` without a thread: Pending until the exit, then every task that polled is woken.
    /// Each distinct waker stays until the exit: poll from long-lived tasks, not one per try.
    pub fn poll_wait(&self, cx: &mut Context<'_>) -> Poll<Exit> {
        let look = || self.0.exit.peek().map(ended);
        if let Some(e) = look() {
            return Poll::Ready(e);
        }
        self.0.wakers.add(cx.waker());
        look().map_or(Poll::Pending, Poll::Ready)
    }

    /// `wait`, then until the machine's own threads have ended too: the guest channel's (each
    /// mount's `Fs::close` called, its listeners closed), and shm is closed.
    pub fn join(&self) -> Exit {
        let _ = self.0.joined.wait(None);
        self.wait()
    }

    /// The CPUs the kernel runs on: `Options::cpus` (when 0, the snapshot's count at a restore)
    /// within what the kernel takes (one without SMP, at most 16), as the log's line about it says.
    pub fn cpus(&self) -> u32 {
        self.0.cpus
    }

    /// Live guest task stacks across the CPUs now.
    pub fn live_tasks(&self) -> u32 {
        self.0.live.count()
    }

    /// After the end, the CPUs that did not stop within 2 s (a kernel without the D7 fix) and
    /// were left running: each keeps its thread and the guest memory. 0 while the machine runs.
    pub fn cpus_left_running(&self) -> u32 {
        self.0.left_running.load(SeqCst)
    }

    /// Stops the machine with `exit` unless it has ended or another stop came first; its exit,
    /// once `join` returns. A CPU 0 that spins with interrupts off never ends: to bound the
    /// wait, stop through the `Control` given to `start` and call `wait_timeout`.
    pub fn stop(&self, exit: Exit) -> Exit {
        self.0.control.stop(exit);
        self.join()
    }

    /// Saves the machine at the kernel's consistent point (Node's `snapshot()`); with
    /// `opts.stop` it never runs after the copy. With `opts.commit` the kernel waits at the point
    /// while the commit stores the snapshot on a thread of its own (`snapshot-commit`): stored,
    /// the machine stops there (or `opts.hold` decides); else it runs on and this returns
    /// `SnapshotError::NotCommitted`. Blocks until the snapshot ends: never call it from `out`
    /// or `log`, which run on the machine's threads. A kernel that does not reach its point
    /// holds it until the machine ends, so a caller that needs a bound stops the machine.
    pub fn snapshot(&self, opts: SnapshotOptions) -> Result<Arc<Snapshot>, SnapshotError> {
        self.0.control.snapshot(opts)
    }

    /// Runs `cmd` on pipes to its end: its stdin bytes, then end of file, with both streams
    /// collected under the output cap.
    pub fn exec(&self, cmd: &Command) -> Result<Output, SessionError> {
        let api = self.channel("exec")?;
        if cmd.program.is_none() {
            return Err(range("kwtty: exec needs a program (file)"));
        }
        if cmd.discard_stdout || cmd.discard_stderr {
            return Err(range(
                "kwtty: exec collects both streams: discard_stdout and discard_stderr are for spawn",
            ));
        }
        let cap = cmd.cap(api);
        let exec = Exec {
            cap,
            run_timeout: cmd.run_timeout,
        };
        self.open_program(cmd, None, Some(exec), |spec| {
            let (ends, result, _) = Ends::exec(cmd.stdin.clone().unwrap_or_default(), cap);
            let _hook = open_session(api, spec, ends, cmd.cancel.as_ref())?;
            // Lost: the loop went away with the machine.
            result
                .wait(None)
                .and_then(Result::ok)
                .unwrap_or_else(|| Err(kernel_gone()))
        })
    }

    /// Opens the program of `cmd` with `open`. While the default account is unsettled, a command
    /// that names no user asks for it by name: "no user user" warns once, then opens as root.
    fn open_program<T>(
        &self,
        cmd: &Command,
        pty: Option<&PtyOpen>,
        exec: Option<Exec>,
        open: impl Fn(OpenSpec) -> Result<T, SessionError>,
    ) -> Result<T, SessionError> {
        let watch = self
            .0
            .default_user
            .as_ref()
            .filter(|w| cmd.user.is_none() && !w.settled.load(SeqCst));
        let Some(w) = watch else {
            return open(cmd.spec(pty, exec, false)?);
        };
        let start = Instant::now();
        match open(cmd.spec(pty, exec, true)?) {
            Ok(r) => {
                w.settled.store(true, SeqCst);
                Ok(r)
            }
            Err(e) if e.code == SessionCode::Eremote && e.message == NO_USER => {
                if !w.settled.swap(true, SeqCst) {
                    (w.log)(NO_ACCOUNT);
                }
                let mut spec = cmd.spec(pty, exec, false)?;
                spec.timeout = spec.timeout.saturating_sub(start.elapsed()).max(MIN_RETRY);
                open(spec)
            }
            Err(e) => Err(e),
        }
    }

    /// Starts `cmd` on pipes once kwtty has opened it; its streams are the `Process`'s.
    pub fn spawn(&self, cmd: &Command) -> Result<Process, SessionError> {
        let api = self.channel("spawn")?;
        if cmd.stdin.is_some() {
            return Err(range(
                "kwtty: spawn takes no stdin bytes: write them to Process.stdin",
            ));
        }
        if cmd.run_timeout.is_some() {
            return Err(range("kwtty: spawn takes no run timeout: kill the process"));
        }
        let pipe_size = api.limits().pipe;
        let (s, stdout, stderr) = self.open_program(cmd, None, None, |spec| {
            let (out, stdout) = output_stream(pipe_size, cmd.discard_stdout);
            let (err, stderr) = output_stream(pipe_size, cmd.discard_stderr);
            let s = open_streams(api, spec, out, err, cmd.cancel.as_ref())?;
            Ok((s, stdout, stderr))
        })?;
        Ok(Process {
            stdin: Some(StreamWriter::new(s.input)),
            stdout,
            stderr,
            pid: s.opening.pid,
            cap: cmd.cap(api),
            session: s.session,
        })
    }

    /// Connects to TCP `port` on the guest's 127.0.0.1 through kwtty (CONNECT); the guest has
    /// connected once it returns.
    pub fn connect(&self, port: u16, opts: &ConnectOptions) -> Result<GuestStream, SessionError> {
        let api = self.channel("connect")?;
        let spec = OpenSpec::connect(port, opts.tty_port, opts.timeout).map_err(range)?;
        let (out, rx) = pipe(api.limits().pipe);
        let cancel = opts.cancel.as_ref();
        let s = open_streams(api, spec, Sink::Pipe(out), Sink::Discard, cancel)?;
        let conn = Connection::new(s.session, rx, s.input, port);
        Ok(GuestStream(Arc::new(conn)))
    }

    /// Listens on host vsock `port`; the guest's connections wait for `accept` (Node's
    /// `vm.vsock.listen`, without the callback: it would run on the channel thread).
    pub fn vsock_listen(&self, port: u32) -> Result<VsockListener, VsockError> {
        let api = self.vsock_channel("vsock_listen")?;
        let (done, result) = oneshot();
        let sent = !api.is_down()
            && api.send(Request::Listen {
                port,
                sink: None,
                done,
            });
        match sent.then(|| result.wait(None)).flatten() {
            Some(Ok(Ok(id))) => Ok(VsockListener::new(id, port, api.clone())),
            Some(Ok(Err(e))) => Err(e),
            // Lost: the loop went away with the machine.
            _ => Err(kernel_exited_error()),
        }
    }

    /// Serves the WASI programs the guest's `kwwasi` hands over, on `opts.port`: each runs on a
    /// thread of its own, up to `opts.program_threads`. The server runs until the machine ends.
    pub fn serve_wasi(&self, opts: &WasiOptions) -> Result<WasiServer, VsockError> {
        let api = self.vsock_channel("serve_wasi")?;
        let log = api.log().ok_or_else(kernel_exited_error)?;
        let core = WasiCore::new(opts, log).map_err(|e| {
            let text = format!("cannot start the WASI engine: {e}");
            VsockError::new(VsockCode::Einval, text)
        })?;
        let (done, result) = oneshot();
        let sent = !api.is_down()
            && api.send(Request::Listen {
                port: opts.port,
                sink: Some(core.sink(api.clone())),
                done,
            });
        match sent.then(|| result.wait(None)).flatten() {
            Some(Ok(Ok(id))) => Ok(WasiServer::new(opts.port, id, core, api.clone())),
            Some(Ok(Err(e))) => Err(e),
            // Lost: the loop went away with the machine.
            _ => Err(kernel_exited_error()),
        }
    }

    /// Connects to the guest's vsock `port`; `timeout` None is 10 s, and one past `Instant`'s
    /// range never fires.
    pub fn vsock_connect(
        &self,
        port: u32,
        timeout: Option<Duration>,
    ) -> Result<VsockStream, VsockError> {
        let api = self.vsock_channel("vsock_connect")?;
        let (done, result) = oneshot();
        let timeout = timeout.unwrap_or(CONNECT_TIMEOUT);
        let sent = !api.is_down()
            && api.send(Request::RawConnect {
                port,
                timeout,
                done,
            });
        match sent.then(|| result.take(None)).flatten() {
            Some(Ok(Ok(parts))) => Ok(VsockStream::from_parts(parts, api.clone())),
            Some(Ok(Err(e))) => Err(e),
            _ => Err(kernel_exited_error()),
        }
    }

    /// The vsock counts; once `join` returns, the last counts.
    pub fn vsock_stats(&self) -> Result<VsockStats, VsockError> {
        let api = self.vsock_channel("vsock_stats")?;
        let (done, result) = oneshot();
        if !api.is_down()
            && api.send(Request::Stats(done))
            && let Some(Ok(stats)) = result.wait(None)
        {
            return Ok(stats.into());
        }
        api.last_stats()
            .map(VsockStats::from)
            .ok_or_else(kernel_exited_error)
    }

    /// The guest's vsock CID.
    pub fn guest_cid(&self) -> u32 {
        GUEST_CID as u32
    }

    fn vsock_channel(&self, what: &str) -> Result<&ChanApi, VsockError> {
        self.0.chan.as_ref().ok_or_else(|| {
            let text = format!(
                "{what} needs the vsock device, which this machine has not (Options.vsock is None)"
            );
            VsockError::new(VsockCode::Enodev, text)
        })
    }

    /// One HTTP/1.1 request to a server on a guest port, through `connect`; `bytes()` of the
    /// response is capped at the limits' `exec_output`.
    pub fn fetch(&self, req: &FetchRequest) -> Result<FetchResponse, FetchError> {
        let res = fetch_over(|port, opts| self.connect(port, opts), req)?;
        Ok(match &self.0.chan {
            Some(api) => res.capped(api.limits().exec_output),
            None => res,
        })
    }

    /// A WebSocket to a server on a guest port, through `connect` (Node's `websocketOver`): the
    /// URL's host goes only into the Host header.
    pub fn websocket(
        &self,
        url: &str,
        opts: &WebSocketOptions,
    ) -> Result<GuestWebSocket, WebSocketError> {
        websocket_over(|port, o| self.connect(port, o), url, opts)
    }

    /// Starts `cmd` on a new pty once kwtty has opened it (Node's `vm.spawn()`); no program: the
    /// user's login shell.
    pub fn spawn_pty(&self, cmd: &Command, opts: &PtyOptions) -> Result<Pty, SessionError> {
        let api = self.channel("spawn_pty")?;
        cmd.pty_only()?;
        let detach = match opts.detachable {
            true => {
                let ms = detach_ms(opts.detach_timeout)?;
                Some((new_session_id().map_err(no_session_id)?, ms))
            }
            false => None,
        };
        let pty = Some(&PtyOpen { opts, detach });
        self.open_program(cmd, pty, None, |spec| {
            Pty::open(api, spec, cmd.cancel.as_ref())
        })
    }

    /// Takes the live detachable session `id` over (Node's `vm.attach()`); the connection that
    /// had it is closed by the guest, and its `Pty` ends `End::Lost`.
    pub fn attach(&self, id: &str, opts: &AttachOptions) -> Result<Pty, SessionError> {
        let api = self.channel("attach")?;
        let size = opts.size.unwrap_or_default();
        let (replay, port) = (opts.replay, opts.tty_port);
        let spec = OpenSpec::attach(id, size, replay, port, opts.timeout).map_err(range)?;
        Pty::open(api, spec, opts.cancel.as_ref())
    }

    /// Forwards TCP connections to `host` (port 0 picks one) to `guest_port` on the guest's
    /// 127.0.0.1, each through a CONNECT session; a dropped `Forward` goes on until `join` returns.
    pub fn forward(&self, host: SocketAddr, guest_port: u16) -> io::Result<Forward> {
        let Some(api) = &self.0.chan else {
            return Err(io::Error::from_raw_os_error(libc::ENODEV));
        };
        connect_spec(guest_port)?;
        let ended = || io::Error::new(io::ErrorKind::ConnectionAborted, "the machine has ended");
        let (done, result) = oneshot();
        let spec = ForwardSpec { host, guest_port };
        if api.is_down() || !api.send(Request::Forward(spec, done)) {
            return Err(ended());
        }
        // Lost: the loop went away with the machine.
        match result.wait(None) {
            Some(Ok(Ok((id, addr)))) => Ok(Forward {
                id,
                api: api.clone(),
                addr,
            }),
            Some(Ok(Err(e))) => Err(e.into()),
            _ => Err(ended()),
        }
    }

    /// Serves `fs` and mounts it at `path` in the guest, through the guest's own kw9p; the
    /// guest has mounted it once this returns. A dropped `Mount` stays mounted. An `fs` that calls
    /// this machine holds a `WeakMachine`: the machine keeps it.
    pub fn mount(
        &self,
        path: &str,
        fs: Arc<dyn Fs>,
        opts: &MountOptions,
    ) -> Result<Mount, MountError> {
        let path = normalize_mount_path(path)?;
        let Some(api) = &self.0.chan else {
            let text =
                "mount needs the vsock device, which this machine has not (Options.vsock is None)";
            return Err(MountError::new(MountCode::Enodev, text));
        };
        let ended = || MountError::new(MountCode::Econnaborted, "the kernel exited");
        // Kept until this returns, so a request that the loop drops at its end never drops the
        // last clone on the loop.
        let kept = fs.clone();
        let (done, result) = oneshot();
        let spec = MountSpec {
            path,
            fs,
            opts: opts.clone(),
        };
        if api.is_down() || !api.send(Request::Mount { spec, done }) {
            return Err(ended());
        }
        // Lost: the loop went away with the machine.
        let r = result.wait(None);
        drop(kept);
        match r {
            Some(Ok(Ok(info))) => Ok(Mount::new(info, api.clone())),
            Some(Ok(Err(e))) => Err(e),
            _ => Err(ended()),
        }
    }

    /// The mounts in the order they were made, those still mounting too.
    pub fn mounts(&self) -> Vec<Mount> {
        let Some(api) = &self.0.chan else {
            return Vec::new();
        };
        let (done, result) = oneshot();
        if api.is_down() || !api.send(Request::Mounts(done)) {
            return Vec::new();
        }
        let list = result.wait(None).and_then(Result::ok).unwrap_or_default();
        list.into_iter()
            .map(|i| Mount::new(i, api.clone()))
            .collect()
    }

    /// Makes `name` a command of the guest that runs `handler` on a thread of its own, and waits
    /// until the guest has linked it. A name that is already a command gets the new handler at
    /// once (the guest has its link). A `handler` that calls this machine holds a `WeakMachine`
    /// (`downgrade`), not a clone: the machine keeps the handler.
    pub fn add_command(
        &self,
        name: &str,
        handler: impl CommandHandler + 'static,
        opts: &CommandOptions,
    ) -> Result<(), CommandError> {
        check_command_name(name)?;
        let Some(api) = &self.0.chan else {
            let text = "add_command needs the vsock device, which this machine has not (Options.vsock is None)";
            return Err(command_error(CommandCode::Enodev, text));
        };
        let ended = || command_error(CommandCode::Econnaborted, "the kernel exited");
        // Kept until this returns, so a request that the loop drops at its end never drops the
        // last clone on the loop.
        let handler: Arc<dyn CommandHandler> = Arc::new(handler);
        let kept = handler.clone();
        let spec = CommandSpec {
            name: name.to_string(),
            handler,
        };
        let (done, result) = oneshot();
        let timeout = opts.timeout;
        let request = Request::AddCommand {
            spec,
            timeout,
            done,
        };
        let r = (!api.is_down() && api.send(request))
            .then(|| result.take(None))
            .flatten();
        drop(kept);
        match r {
            Some(Ok(Ok(replaced))) => {
                // The handler it replaced is dropped here, on the caller's thread.
                drop(replaced);
                Ok(())
            }
            Some(Ok(Err(e))) => Err(e),
            // Lost: the loop went away with the machine.
            _ => Err(ended()),
        }
    }

    /// Removes the command `name` and waits until the guest has unlinked it; a name that is not
    /// a command, or a machine that has ended, is Ok.
    pub fn remove_command(&self, name: &str, opts: &CommandOptions) -> Result<(), CommandError> {
        let Some(api) = &self.0.chan else {
            return Ok(());
        };
        let (done, result) = oneshot();
        let request = Request::RemoveCommand {
            name: name.to_string(),
            timeout: opts.timeout,
            done,
        };
        if api.is_down() || !api.send(request) {
            return Ok(());
        }
        match result.take(None) {
            Some(Ok(Ok(removed))) => {
                drop(removed);
                Ok(())
            }
            Some(Ok(Err(e))) => Err(e),
            _ => Ok(()),
        }
    }

    /// The commands, in the order they were added; a replaced one keeps its place. Empty once
    /// the machine's channel has closed (`join`).
    pub fn commands(&self) -> Vec<String> {
        let Some(api) = &self.0.chan else {
            return Vec::new();
        };
        let (done, result) = oneshot();
        if api.is_down() || !api.send(Request::Commands(done)) {
            return Vec::new();
        }
        result.wait(None).and_then(Result::ok).unwrap_or_default()
    }

    /// The channel for the call `what`; ENODEV without the device.
    fn channel(&self, what: &str) -> Result<&ChanApi, SessionError> {
        self.0.chan.as_ref().ok_or_else(|| {
            let text = format!(
                "{what} needs the vsock device, which this machine has not (Options.vsock is None)"
            );
            SessionError::new(SessionCode::Enodev, text)
        })
    }

    /// The shm device for the call `what`; ENODEV without it.
    fn shm(&self, what: &str) -> Result<&Arc<ShmShared>, ShmError> {
        self.0.shm.as_ref().ok_or_else(|| {
            let text = format!(
                "{what} needs the kwshm device, which this machine has not (Options.shm is None)"
            );
            ShmError::new(Errno::Enodev, text)
        })
    }

    /// Opens the export `name` of the kernel's /dev/shm (Node's `shm.open`).
    pub fn shm_open(&self, name: &str) -> Result<ShmFile, ShmError> {
        let what = format!("open {name:?}");
        let sh = self.shm(&what)?;
        let op = ShmOp::Open {
            name: name.as_bytes().to_vec(),
        };
        let id = sh.request(op, &what)?;
        ShmFile::attach(sh, id as u32, "open", Some(name))
    }

    /// Creates the zeroed file `name` of `size` bytes with `mode & 0o777` and opens it.
    pub fn shm_create(&self, name: &str, size: u64, mode: u32) -> Result<ShmFile, ShmError> {
        let what = format!("create {name:?}");
        let sh = self.shm(&what)?;
        if size > MAX_SAFE_INTEGER {
            let text = format!("create: bad size {size}");
            return Err(ShmError::new(Errno::Einval, text));
        }
        let op = ShmOp::Create {
            name: name.as_bytes().to_vec(),
            size,
            mode,
        };
        let id = sh.request(op, &what)?;
        ShmFile::attach(sh, id as u32, "create", Some(name))
    }

    /// A handle to an export the kernel already holds, such as a guest's (no kernel request).
    pub fn shm_open_id(&self, id: u32) -> Result<ShmFile, ShmError> {
        ShmFile::attach(self.shm("openId")?, id, "openId", None)
    }

    pub fn shm_stats(&self) -> ShmStats {
        self.0.shm.as_ref().map(|s| s.stats()).unwrap_or_default()
    }

    #[cfg(test)]
    pub(crate) fn with_shm(
        control: Arc<Control>,
        shm: Option<Arc<ShmShared>>,
        exit: Waiter<Exit>,
    ) -> Machine {
        Machine(Arc::new(Inner {
            control,
            chan: None,
            shm,
            cpus: 1,
            wakers: ExitWakers::on(&exit),
            joined: exit.clone(),
            exit,
            default_user: None,
            live: LiveTasks::new(None),
            left_running: Arc::default(),
        }))
    }

    #[cfg(test)]
    pub(crate) fn chan(&self) -> Option<&ChanApi> {
        self.0.chan.as_ref()
    }

    #[cfg(test)]
    pub(crate) fn for_test(
        control: Arc<Control>,
        chan: Option<ChanApi>,
        exit: Waiter<Exit>,
    ) -> Machine {
        Machine(Arc::new(Inner {
            control,
            chan,
            shm: None,
            cpus: 1,
            wakers: ExitWakers::on(&exit),
            joined: exit.clone(),
            exit,
            default_user: None,
            live: LiveTasks::new(None),
            left_running: Arc::default(),
        }))
    }

    /// `for_test` on a distro machine: the default-user check is on, warning through `log`.
    #[cfg(test)]
    pub(crate) fn for_test_watching(
        control: Arc<Control>,
        chan: Option<ChanApi>,
        exit: Waiter<Exit>,
        log: Log,
    ) -> Machine {
        Machine(Arc::new(Inner {
            control,
            chan,
            shm: None,
            cpus: 1,
            wakers: ExitWakers::on(&exit),
            joined: exit.clone(),
            exit,
            default_user: Some(Arc::new(DefaultUser {
                log,
                settled: AtomicBool::new(false),
            })),
            live: LiveTasks::new(None),
            left_running: Arc::default(),
        }))
    }
}

/// The most `wait_with_output` takes from a stream at once.
const READ_CHUNK: usize = 65_536;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

fn command_error(code: CommandCode, message: &str) -> CommandError {
    CommandError {
        code,
        message: message.to_string(),
    }
}

fn range(message: impl Into<String>) -> SessionError {
    SessionError::new(SessionCode::Range, message)
}

/// Cancels the calls that were given it, from any thread; clones share it.
#[derive(Clone, Default)]
pub struct CancelToken(Arc<Mutex<Token>>);

/// The flag and the hooks of the calls that hold the token now.
#[derive(Default)]
struct Token {
    cancelled: bool,
    next: u64,
    hooks: Vec<(u64, Box<dyn FnOnce() + Send>)>,
}

impl CancelToken {
    /// A token that is not cancelled.
    pub fn new() -> CancelToken {
        CancelToken::default()
    }

    /// Cancels every call that holds the token, now and later.
    pub fn cancel(&self) {
        let hooks = {
            let mut t = lock(&self.0);
            if t.cancelled {
                return;
            }
            t.cancelled = true;
            std::mem::take(&mut t.hooks)
        };
        for (_, f) in hooks {
            f();
        }
    }

    /// The token was cancelled.
    pub fn is_cancelled(&self) -> bool {
        lock(&self.0).cancelled
    }

    /// Runs `f` once at the cancel, at once when it came; the hook's drop removes it.
    pub(crate) fn on_cancel(&self, f: Box<dyn FnOnce() + Send>) -> CancelHook {
        let mut t = lock(&self.0);
        if t.cancelled {
            drop(t);
            f();
            return CancelHook(None);
        }
        t.next += 1;
        let id = t.next;
        t.hooks.push((id, f));
        CancelHook(Some((self.clone(), id)))
    }
}

impl fmt::Debug for CancelToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CancelToken")
            .field("cancelled", &self.is_cancelled())
            .finish()
    }
}

/// A call's hook on a token, removed when the call returns.
pub(crate) struct CancelHook(Option<(CancelToken, u64)>);

impl Drop for CancelHook {
    fn drop(&mut self) {
        if let Some((token, id)) = &self.0 {
            let gone: Vec<_> = {
                let mut t = lock(&token.0);
                let (gone, kept) = std::mem::take(&mut t.hooks)
                    .into_iter()
                    .partition(|(h, _)| h == id);
                t.hooks = kept;
                gone
            };
            drop(gone);
        }
    }
}

/// A program to run in the guest, and how: Node's spawn and exec options.
#[derive(Clone)]
pub struct Command {
    program: Option<String>,
    args: Vec<String>,
    cwd: Option<String>,
    env: Vec<(String, String)>,
    user: Option<User>,
    stdin: Option<Vec<u8>>,
    open_timeout: Duration,
    run_timeout: Option<Duration>,
    output_cap: Option<usize>,
    cancel: Option<CancelToken>,
    discard_stdout: bool,
    discard_stderr: bool,
}

/// Without the values: an env value or stdin may hold a secret.
impl fmt::Debug for Command {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let env: Vec<&str> = self.env.iter().map(|(k, _)| k.as_str()).collect();
        f.debug_struct("Command")
            .field("program", &self.program)
            .field("args", &self.args)
            .field("cwd", &self.cwd)
            .field("env_keys", &env)
            .field("user", &self.user)
            .field("stdin_bytes", &self.stdin.as_ref().map(Vec::len))
            .field("open_timeout", &self.open_timeout)
            .field("run_timeout", &self.run_timeout)
            .field("output_cap", &self.output_cap)
            .field("cancel", &self.cancel)
            .field("discard_stdout", &self.discard_stdout)
            .field("discard_stderr", &self.discard_stderr)
            .finish()
    }
}

impl Command {
    /// `program`, looked up in the guest's PATH unless it has a "/".
    pub fn new(program: impl Into<String>) -> Command {
        Command {
            program: Some(program.into()),
            ..Command::shell()
        }
    }

    /// No program: the user's login shell (spawn only).
    pub fn shell() -> Command {
        Command {
            program: None,
            args: Vec::new(),
            cwd: None,
            env: Vec::new(),
            user: None,
            stdin: None,
            open_timeout: OPEN_TIMEOUT,
            run_timeout: None,
            output_cap: None,
            cancel: None,
            discard_stdout: false,
            discard_stderr: false,
        }
    }

    /// One more argument.
    pub fn arg(mut self, a: impl Into<String>) -> Command {
        self.args.push(a.into());
        self
    }

    /// More arguments.
    pub fn args<I: IntoIterator<Item = S>, S: Into<String>>(mut self, a: I) -> Command {
        self.args.extend(a.into_iter().map(Into::into));
        self
    }

    /// The working directory in the guest.
    pub fn cwd(mut self, dir: impl Into<String>) -> Command {
        self.cwd = Some(dir.into());
        self
    }

    /// One more environment variable.
    pub fn env(mut self, key: impl Into<String>, value: impl Into<String>) -> Command {
        self.env.push((key.into(), value.into()));
        self
    }

    /// The guest user to run as; default: the guest's default user.
    pub fn user(mut self, u: User) -> Command {
        self.user = Some(u);
        self
    }

    /// exec: the program's input, then end of file.
    pub fn stdin(mut self, bytes: impl Into<Vec<u8>>) -> Command {
        self.stdin = Some(bytes.into());
        self
    }

    /// Reaching kwtty and the handshake; default 30 s (Node's `timeout`).
    pub fn open_timeout(mut self, d: Duration) -> Command {
        self.open_timeout = d;
        self
    }

    /// exec: the program gets SIGKILL when it runs longer; default: no limit.
    pub fn run_timeout(mut self, d: Duration) -> Command {
        self.run_timeout = Some(d);
        self
    }

    /// exec and `wait_with_output`: the most bytes of each stream; default: the limits' `exec_output`.
    pub fn output_cap(mut self, bytes: usize) -> Command {
        self.output_cap = Some(bytes);
        self
    }

    /// Ends the call with ABORTED when `t` is cancelled (exec: the program gets SIGKILL).
    pub fn cancel(mut self, t: &CancelToken) -> Command {
        self.cancel = Some(t.clone());
        self
    }

    /// spawn: no reader for stdout; its bytes are dropped.
    pub fn discard_stdout(mut self) -> Command {
        self.discard_stdout = true;
        self
    }

    /// spawn: no reader for stderr; its bytes are dropped.
    pub fn discard_stderr(mut self) -> Command {
        self.discard_stderr = true;
        self
    }

    /// The session's spec on pipes, or on the pty `pty`; a value kwtty would refuse is `Range`.
    /// `as_default`: ask for the default account by name.
    fn spec(
        &self,
        pty: Option<&PtyOpen>,
        exec: Option<Exec>,
        as_default: bool,
    ) -> Result<OpenSpec, SessionError> {
        let default = User::Name(DEFAULT_USER.into());
        let o = OpenOpts {
            size: pty.map_or(PIPES_SIZE, |p| p.opts.size),
            term: pty.and_then(|p| p.opts.term.as_deref()),
            env: &self.env,
            file: self.program.as_deref(),
            args: &self.args,
            cwd: self.cwd.as_deref(),
            pipes: pty.is_none(),
            connect: None,
            user: if as_default {
                Some(&default)
            } else {
                self.user.as_ref()
            },
            detach: pty.and_then(|p| p.detach.as_ref().map(|(id, ms)| (id.as_str(), *ms))),
            as_default,
        };
        OpenSpec::open(&o, TTY_PORT, self.open_timeout, exec).map_err(range)
    }

    /// spawn_pty's refusal of what only exec or spawn take.
    fn pty_only(&self) -> Result<(), SessionError> {
        let only = [
            (
                self.stdin.is_some(),
                "stdin bytes: write them to Pty.writer",
            ),
            (self.run_timeout.is_some(), "run timeout: kill the program"),
            (
                self.output_cap.is_some(),
                "output cap: Pty.reader streams the output",
            ),
            (
                self.discard_stdout || self.discard_stderr,
                "discard flags: drop Pty.reader to discard the output",
            ),
        ];
        match only.iter().find(|(set, _)| *set) {
            Some((_, what)) => Err(range(format!("kwtty: spawn_pty takes no {what}"))),
            None => Ok(()),
        }
    }

    fn cap(&self, api: &ChanApi) -> usize {
        self.output_cap.unwrap_or(api.limits().exec_output)
    }
}

/// Sends the open of a session; `cancel` stays hooked to it until the hook drops.
fn open_session(
    api: &ChanApi,
    spec: OpenSpec,
    ends: Ends,
    cancel: Option<&CancelToken>,
) -> Result<(SessionKey, Option<CancelHook>), SessionError> {
    if cancel.is_some_and(CancelToken::is_cancelled) {
        return Err(aborted());
    }
    let key = api.next_key();
    let ends = Box::new(ends);
    if api.is_down() || !api.send(Request::Open { key, spec, ends }) {
        return Err(kernel_gone());
    }
    // After the open: a cancel that comes now reaches the session, never an unknown key.
    let hook = cancel.map(|t| {
        let api = api.clone();
        t.on_cancel(Box::new(move || {
            api.send(Request::Cmd(key, Cmd::Cancel));
        }))
    });
    Ok((key, hook))
}

/// A session kwtty has opened: what OPENED said, the writer of its input and its handle.
struct Started {
    opening: Opening,
    input: PipeTx,
    session: SessionHandle,
}

/// Opens a session whose input is a pipe and whose output goes to `out` and `err`, and waits
/// for OPENED; `cancel` stays hooked until then.
fn open_streams(
    api: &ChanApi,
    spec: OpenSpec,
    out: Sink,
    err: Sink,
    cancel: Option<&CancelToken>,
) -> Result<Started, SessionError> {
    let (ends, side) = Ends::streams(api.limits().pipe, out, err);
    let count = side.input.written_count();
    let (key, _hook) = open_session(api, spec, ends, cancel)?;
    // Lost: the loop went away with the machine.
    let opening = match side.opened.wait(None) {
        Some(Ok(r)) => r?,
        _ => return Err(kernel_gone()),
    };
    let session = SessionHandle {
        key,
        api: api.clone(),
        ended: side.ended,
        count,
    };
    Ok(Started {
        opening,
        input: side.input,
        session,
    })
}

/// What every session handle holds: the session's key, its end and its input's written count.
pub(crate) struct SessionHandle {
    pub(crate) key: SessionKey,
    pub(crate) api: ChanApi,
    pub(crate) ended: Waiter<Result<End, SessionError>>,
    pub(crate) count: WrittenCount,
}

impl SessionHandle {
    /// `cmd` to the session, unless it has ended.
    pub(crate) fn command(&self, cmd: Cmd) {
        if self.ended.peek().is_none() {
            self.api.send(Request::Cmd(self.key, cmd));
        }
    }

    /// SIGNAL after the input written so far; Ok, and nothing sent, once the session has ended.
    fn signal(&self, signal: &str) -> Result<(), SessionError> {
        let Some(name) = signal_name(signal) else {
            return Err(range(format!("kwtty: unknown signal {signal:?}")));
        };
        let at = self.count.get();
        self.command(Cmd::Signal { at, name });
        Ok(())
    }

    /// RESIZE after the input written so far; nothing is sent once the session has ended.
    fn resize(&self, size: Size) {
        let at = self.count.get();
        self.command(Cmd::Resize { at, size });
    }

    /// SIGNAL KILL after the input written so far; no EXIT within KILL_WAIT hangs the session up.
    fn kill_or_hang_up(&self) {
        let at = self.count.get();
        self.command(Cmd::Kill { at });
    }

    fn close(&self) {
        self.command(Cmd::Close);
    }

    fn try_wait(&self) -> Option<Result<End, SessionError>> {
        self.ended.peek().map(end_of)
    }

    fn wait(&self) -> Result<End, SessionError> {
        end_of(self.ended.wait(None).unwrap_or(Err(Lost)))
    }

    /// `try_wait` that wakes `cx` when the end comes.
    fn poll_wait(&self, cx: &Context<'_>) -> Poll<Result<End, SessionError>> {
        poll_front(cx, || self.try_wait(), |wake| self.ended.on_done(wake))
    }
}

impl Drop for SessionHandle {
    /// The last handle of a session that runs hangs it up.
    fn drop(&mut self) {
        self.close();
    }
}

/// A session's end; one the loop dropped is lost.
fn end_of(r: Result<Result<End, SessionError>, Lost>) -> Result<End, SessionError> {
    r.unwrap_or(Ok(End::Lost))
}

/// A stream of the program's output (std's `Read`); dropped, the rest is discarded.
pub struct StreamReader {
    rx: PipeRx,
    timeout: Option<Duration>,
}

impl fmt::Debug for StreamReader {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut d = f.debug_struct("StreamReader");
        d.field("timeout", &self.timeout).finish_non_exhaustive()
    }
}

impl StreamReader {
    fn new(rx: PipeRx) -> StreamReader {
        StreamReader { rx, timeout: None }
    }

    /// A read that waits longer than `d` fails with `TimedOut`; None waits without end.
    pub fn set_timeout(&mut self, d: Option<Duration>) {
        self.timeout = d;
    }

    /// `read` without a thread: Pending while the stream is empty, and `cx` is woken when bytes
    /// or the end come; `Ok(0)` at the end. One poller per reader; the timeout does not apply.
    pub fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<io::Result<usize>> {
        poll_front(
            cx,
            || self.rx.try_read_into(buf),
            |wake| self.rx.on_data(wake),
        )
    }
}

impl io::Read for StreamReader {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.rx.read(buf, self.timeout)
    }
}

/// The program's input (std's `Write`; `flush` does nothing); dropped, the program reads EOF.
pub struct StreamWriter {
    tx: Option<PipeTx>,
    timeout: Option<Duration>,
}

impl fmt::Debug for StreamWriter {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StreamWriter")
            .field("closed", &self.tx.is_none())
            .field("timeout", &self.timeout)
            .finish_non_exhaustive()
    }
}

impl StreamWriter {
    fn new(tx: PipeTx) -> StreamWriter {
        StreamWriter {
            tx: Some(tx),
            timeout: None,
        }
    }

    /// A write that waits longer than `d` for room fails with `TimedOut`; None waits without end.
    pub fn set_timeout(&mut self, d: Option<Duration>) {
        self.timeout = d;
    }

    /// Ends the input: the program reads end of file.
    pub fn close(self) {}

    /// `write` without a thread: Pending while the pipe is full, and `cx` is woken when it has
    /// room or the program's side ends. One poller per writer; the timeout does not apply.
    pub fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<io::Result<usize>> {
        let Some(tx) = &self.tx else {
            return Poll::Ready(Err(io::ErrorKind::BrokenPipe.into()));
        };
        let look = || match tx.try_write(buf) {
            Ok(0) if !buf.is_empty() => None,
            Ok(n) => Some(Ok(n)),
            Err(PipeEnd::Failed(kind, msg)) => Some(Err(io::Error::new(kind, msg))),
            Err(PipeEnd::Eof) => Some(Err(io::ErrorKind::BrokenPipe.into())),
        };
        poll_front(cx, look, |wake| tx.on_room(wake))
    }
}

impl io::Write for StreamWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        match &self.tx {
            Some(tx) => tx.write(buf, self.timeout),
            None => Err(io::ErrorKind::BrokenPipe.into()),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Drop for StreamWriter {
    fn drop(&mut self) {
        if let Some(tx) = self.tx.take() {
            tx.end(PipeEnd::Eof);
        }
    }
}

/// A sink for an output stream and the caller's reader; a discarded stream has no reader.
fn output_stream(pipe_size: usize, discard: bool) -> (Sink, Option<StreamReader>) {
    if discard {
        return (Sink::Discard, None);
    }
    let (tx, rx) = pipe(pipe_size);
    (Sink::Pipe(tx), Some(StreamReader::new(rx)))
}

/// A program spawned on pipes (std's `Child`); dropped while it runs, its session is hung up.
pub struct Process {
    pub stdin: Option<StreamWriter>,
    pub stdout: Option<StreamReader>,
    pub stderr: Option<StreamReader>,
    pid: u32,
    cap: usize,
    session: SessionHandle,
}

impl Process {
    /// The program's pid in the guest.
    pub fn pid(&self) -> u32 {
        self.pid
    }

    /// Sends `signal` ("TERM" or "SIGTERM") after the input written so far; Ok once it ended.
    /// It waits behind that input: a program that does not read it is ended by `close()` or a drop.
    pub fn kill(&self, signal: &str) -> Result<(), SessionError> {
        self.session.signal(signal)
    }

    /// Closes stdin, then waits for the end (std's `Child::wait`).
    pub fn wait(&mut self) -> Result<End, SessionError> {
        drop(self.stdin.take());
        self.session.wait()
    }

    /// The end, once it came.
    pub fn try_wait(&self) -> Option<Result<End, SessionError>> {
        self.session.try_wait()
    }

    /// `wait` without a thread: Pending until the end, and `cx` is woken when it comes. Unlike
    /// `wait` it leaves stdin open: drop or close it when the input is done. One poller.
    pub fn poll_wait(&mut self, cx: &mut Context<'_>) -> Poll<Result<End, SessionError>> {
        self.session.poll_wait(cx)
    }

    /// Closes stdin and reads both streams to their end, each under the output cap; past it the
    /// program gets SIGKILL (hung up without EXIT within KILL_WAIT) and the result is ENOBUFS.
    pub fn wait_with_output(mut self) -> Result<Output, SessionError> {
        drop(self.stdin.take());
        let bell = Arc::new(Bell::default());
        let mut streams = [
            (self.stdout.take(), Vec::new(), "stdout"),
            (self.stderr.take(), Vec::new(), "stderr"),
        ];
        // Armed before the first read: a hook fires only when an empty pipe gets bytes.
        for r in streams.iter().filter_map(|(r, ..)| r.as_ref()) {
            let b = bell.clone();
            r.rx.on_data(Arc::new(move || b.ring()));
        }
        let mut failed = None;
        loop {
            let mut open = false;
            for (reader, buf, name) in &mut streams {
                while let Some(r) = reader {
                    match r.rx.try_read(READ_CHUNK) {
                        Read::Bytes(b) if failed.is_some() => drop(b),
                        Read::Bytes(b) if buf.len() + b.len() <= self.cap => buf.extend(b),
                        Read::Bytes(_) => {
                            failed = Some(over_cap(name, self.cap));
                            *buf = Vec::new();
                            self.session.kill_or_hang_up();
                        }
                        Read::Empty => {
                            open = true;
                            break;
                        }
                        Read::End(_) => *reader = None,
                    }
                }
            }
            if !open {
                break;
            }
            bell.wait();
        }
        if let Some(e) = failed {
            return Err(e);
        }
        let [(_, stdout, _), (_, stderr, _)] = streams;
        let status = self.session.wait()?;
        Ok(Output {
            stdout,
            stderr,
            status,
        })
    }

    /// Hangs the session up: it ends `End::Closed`.
    pub fn close(&self) {
        self.session.close();
    }
}

impl fmt::Debug for Process {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Process")
            .field("pid", &self.pid)
            .finish_non_exhaustive()
    }
}

/// The host gave no random bytes for DETACH's session id.
fn no_session_id(e: io::Error) -> SessionError {
    let text = format!("kwtty: no random session id for DETACH: {e}");
    SessionError::new(SessionCode::Enobufs, text)
}

/// DETACH's timeout in ms, rounded up (0: the guest's 60 s); past 2^32 - 1 ms it is `Range`.
fn detach_ms(d: Option<Duration>) -> Result<u32, SessionError> {
    let Some(d) = d else {
        return Ok(0);
    };
    let ms = d.as_nanos().div_ceil(1_000_000);
    u32::try_from(ms).map_err(|_| range(format!("kwtty: detach_timeout {d:?} is over 2^32 - 1 ms")))
}

/// A pty's options, and DETACH's id and timeout in ms.
struct PtyOpen<'a> {
    opts: &'a PtyOptions,
    detach: Option<(String, u32)>,
}

/// How `Machine::spawn_pty` sets the pty up (Node's PtyOptions).
#[derive(Clone, Debug, Default)]
pub struct PtyOptions {
    /// The window size; default 80 by 24.
    pub size: Size,
    /// The program's TERM; default "xterm-256color".
    pub term: Option<String>,
    /// DETACH: the guest keeps the session when its connection is reset, for `Machine::attach`.
    pub detachable: bool,
    /// How long a detached session waits for an attach (whole ms); default the guest's 60 s.
    pub detach_timeout: Option<Duration>,
}

/// How `Machine::attach` takes a session over (Node's AttachOptions).
#[derive(Clone, Debug)]
pub struct AttachOptions {
    /// The window size now; default 80 by 24.
    pub size: Option<Size>,
    /// The session's recent output (kwtty keeps 64 KiB) comes first; default true.
    pub replay: bool,
    /// Reaching kwtty and the handshake; default 30 s.
    pub timeout: Duration,
    /// Ends the attach with ABORTED; it does nothing once attached.
    pub cancel: Option<CancelToken>,
    /// kwtty's vsock port; default 1022.
    pub tty_port: u32,
}

impl Default for AttachOptions {
    fn default() -> AttachOptions {
        AttachOptions {
            size: None,
            replay: true,
            timeout: OPEN_TIMEOUT,
            cancel: None,
            tty_port: TTY_PORT,
        }
    }
}

/// A program on a pty in the guest; dropped while it runs, its session is hung up.
pub struct Pty {
    /// The pty's output.
    pub reader: Option<StreamReader>,
    /// The pty's input.
    pub writer: Option<StreamWriter>,
    pid: u32,
    pts: u32,
    session_id: Option<String>,
    size: Mutex<Size>,
    session: SessionHandle,
}

impl Pty {
    /// Opens the pty session of `spec`, once kwtty has opened it; `cancel` stays hooked until then.
    fn open(
        api: &ChanApi,
        spec: OpenSpec,
        cancel: Option<&CancelToken>,
    ) -> Result<Pty, SessionError> {
        let size = spec.size;
        let (out, reader) = output_stream(api.limits().pipe, false);
        let s = open_streams(api, spec, out, Sink::Discard, cancel)?;
        Ok(Pty {
            reader,
            writer: Some(StreamWriter::new(s.input)),
            pid: s.opening.pid,
            pts: s.opening.pts,
            session_id: s.opening.session_id,
            size: Mutex::new(size),
            session: s.session,
        })
    }

    /// The program's pid in the guest.
    pub fn pid(&self) -> u32 {
        self.pid
    }

    /// The pty's number: the program's terminal is /dev/pts/<pts>.
    pub fn pts(&self) -> u32 {
        self.pts
    }

    /// The id `Machine::attach` takes: a detachable session the guest keeps.
    pub fn session_id(&self) -> Option<&str> {
        self.session_id.as_deref()
    }

    /// The size last set through this handle.
    pub fn size(&self) -> Size {
        *lock(&self.size)
    }

    /// RESIZE after the input written so far; Ok, and nothing sent, once the session has ended.
    pub fn resize(&self, size: Size) -> Result<(), SessionError> {
        *lock(&self.size) = size;
        self.session.resize(size);
        Ok(())
    }

    /// Sends `signal` ("HUP" or "SIGHUP") after the input written so far; Ok once it ended.
    /// It waits behind that input: a program that does not read it is ended by `close()` or a drop.
    pub fn kill(&self, signal: &str) -> Result<(), SessionError> {
        self.session.signal(signal)
    }

    /// Waits for the end.
    pub fn wait(&self) -> Result<End, SessionError> {
        self.session.wait()
    }

    /// The end, once it came.
    pub fn try_wait(&self) -> Option<Result<End, SessionError>> {
        self.session.try_wait()
    }

    /// Hangs the session up: it ends `End::Closed`.
    pub fn close(&self) {
        self.session.close();
    }
}

impl fmt::Debug for Pty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Pty")
            .field("pid", &self.pid)
            .field("pts", &self.pts)
            .field("session_id", &self.session_id)
            .finish_non_exhaustive()
    }
}

/// How `Machine::connect` reaches the guest (Node's ConnectOptions).
#[derive(Clone, Debug)]
pub struct ConnectOptions {
    /// Reaching kwtty, the guest's TCP connect and the handshake together; default 30 s.
    pub timeout: Duration,
    /// Ends the connect with ABORTED; it does nothing once connected.
    pub cancel: Option<CancelToken>,
    /// kwtty's vsock port; default 1022.
    pub tty_port: u32,
}

impl Default for ConnectOptions {
    fn default() -> ConnectOptions {
        ConnectOptions {
            timeout: OPEN_TIMEOUT,
            cancel: None,
            tty_port: TTY_PORT,
        }
    }
}

/// A raw byte stream to a TCP port of the guest, with the shape of std's `TcpStream`; the
/// last clone's drop closes it.
pub struct GuestStream(Arc<Connection>);

/// What the clones share. Each pipe has its own lock inside, so no call of one clone waits
/// behind another clone's read or write. A `VsockStream` has the same.
pub(crate) struct Connection {
    /// First, so a drop closes the session before its pipes end; None only in tests.
    pub(crate) session: Option<SessionHandle>,
    rx: PipeRx,
    /// `shutdown(Write)` ends it: a write waiting for room, and every later one, fail.
    tx: PipeTx,
    read_timeout: Mutex<Option<Duration>>,
    write_timeout: Mutex<Option<Duration>>,
    port: u16,
}

impl Connection {
    pub(crate) fn new(session: SessionHandle, rx: PipeRx, tx: PipeTx, port: u16) -> Connection {
        Connection {
            session: Some(session),
            rx,
            tx,
            read_timeout: Mutex::new(None),
            write_timeout: Mutex::new(None),
            port,
        }
    }

    pub(crate) fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        match how {
            Shutdown::Write => self.tx.end(PipeEnd::Eof),
            Shutdown::Read => self.session.iter().for_each(|s| s.command(Cmd::ShutRead)),
            Shutdown::Both => self.session.iter().for_each(SessionHandle::close),
        }
        Ok(())
    }

    pub(crate) fn set_read_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        *lock(&self.read_timeout) = nonzero(d)?;
        Ok(())
    }

    pub(crate) fn set_write_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        *lock(&self.write_timeout) = nonzero(d)?;
        Ok(())
    }

    pub(crate) fn read(&self, buf: &mut [u8]) -> io::Result<usize> {
        let limit = *lock(&self.read_timeout);
        self.rx.read(buf, limit)
    }

    pub(crate) fn write(&self, buf: &[u8]) -> io::Result<usize> {
        let limit = *lock(&self.write_timeout);
        self.tx.write(buf, limit)
    }
}

impl GuestStream {
    /// The guest's TCP port.
    pub fn port(&self) -> u16 {
        self.0.port
    }

    /// Write: a half-close after what was written; Read: the guest's later bytes are dropped;
    /// Both: a close, which still sends what was written.
    pub fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        self.0.shutdown(how)
    }

    /// Resets the connection: both ways fail at once and the guest sees a reset.
    pub(crate) fn reset(&self) {
        match &self.0.session {
            Some(s) => s.command(Cmd::Reset),
            None => {
                let (kind, why) = (io::ErrorKind::ConnectionReset, "the connection was reset");
                self.0.tx.end(PipeEnd::Failed(kind, why.into()));
                self.0.rx.fail(kind, why);
            }
        }
    }

    /// Takes what fits of `data`, 0 when the pipe is full; never waits.
    pub(crate) fn try_write(&self, data: &[u8]) -> Result<usize, PipeEnd> {
        self.0.tx.try_write(data)
    }

    /// Up to `max` bytes, else the end once the bytes are read; never waits.
    pub(crate) fn try_read(&self, max: usize) -> Read {
        self.0.rx.try_read(max)
    }

    /// `f` runs when bytes or the end come, and when a full pipe has room again.
    pub(crate) fn on_wake(&self, f: WakeFn) {
        self.0.rx.on_data(f.clone());
        self.0.tx.on_room(f);
    }

    /// A stream with no session; the test drives the guest's end of both pipes.
    #[cfg(test)]
    pub(crate) fn for_test(port: u16, pipe_size: usize) -> (GuestStream, PipeRx, PipeTx) {
        let (to_guest, from_host) = pipe(pipe_size);
        let (to_host, from_guest) = pipe(pipe_size);
        let conn = Connection {
            session: None,
            rx: from_guest,
            tx: to_guest,
            read_timeout: Mutex::new(None),
            write_timeout: Mutex::new(None),
            port,
        };
        (GuestStream(Arc::new(conn)), from_host, to_host)
    }

    /// Another handle of the same stream; the timeouts are shared, as a socket's are.
    pub fn try_clone(&self) -> io::Result<GuestStream> {
        Ok(GuestStream(self.0.clone()))
    }

    /// A read that waits longer than `d` fails with `TimedOut`; None waits without end.
    pub fn set_read_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        self.0.set_read_timeout(d)
    }

    /// A write that waits longer than `d` for room fails with `TimedOut`; None waits without end.
    pub fn set_write_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        self.0.set_write_timeout(d)
    }
}

/// std's rule for socket timeouts: zero is refused.
fn nonzero(d: Option<Duration>) -> io::Result<Option<Duration>> {
    if d == Some(Duration::ZERO) {
        let e = "cannot set a 0 duration timeout";
        return Err(io::Error::new(io::ErrorKind::InvalidInput, e));
    }
    Ok(d)
}

impl io::Read for &GuestStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.0.read(buf)
    }
}

impl io::Write for &GuestStream {
    /// `BrokenPipe` after `shutdown(Write)` or a close, or once the guest shut its reading side.
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl io::Read for GuestStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        (&*self).read(buf)
    }
}

impl io::Write for GuestStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        (&*self).write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl fmt::Debug for GuestStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GuestStream")
            .field("port", &self.0.port)
            .finish_non_exhaustive()
    }
}

/// A forward of a host TCP port to a guest port (`Machine::forward`).
pub struct Forward {
    id: ForwardId,
    api: ChanApi,
    addr: SocketAddr,
}

impl Forward {
    /// The address it listens on, with the port it picked for port 0.
    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    /// Stops accepting; the connections it has go on.
    pub fn close(self) {
        self.api.send(Request::Unforward(self.id));
    }
}

impl fmt::Debug for Forward {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Forward")
            .field("addr", &self.addr)
            .finish_non_exhaustive()
    }
}

/// A flag and a condition variable that pipe hooks ring, so no ring between a check and a
/// wait is lost.
#[derive(Default)]
pub(crate) struct Bell {
    rung: Mutex<bool>,
    cv: Condvar,
}

impl Bell {
    pub(crate) fn ring(&self) {
        *lock(&self.rung) = true;
        self.cv.notify_all();
    }

    pub(crate) fn wait(&self) {
        let mut rung = lock(&self.rung);
        while !*rung {
            rung = self.cv.wait(rung).unwrap_or_else(PoisonError::into_inner);
        }
        *rung = false;
    }
}

/// Waits for the machine's exit.
fn exit_of(w: &Waiter<Exit>) -> Exit {
    // Without a limit the wait ends with a result.
    ended(w.wait(None).unwrap_or(Err(Lost)))
}

/// The machine's exit; a thread that ended without one gives code 1.
fn ended(r: Result<Exit, Lost>) -> Exit {
    r.unwrap_or_else(|Lost| Exit {
        code: 1,
        reason: "the machine's thread ended without an exit".into(),
    })
}

#[cfg(test)]
mod tests {
    use std::future::{Future, poll_fn};
    use std::io::{self, ErrorKind, Read as _};
    use std::net::TcpStream;
    use std::pin::pin;
    use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
    use std::sync::mpsc;
    use std::task::{Wake, Waker, ready};
    use std::time::Instant;

    use super::*;
    use crate::chanloop::Request;
    use crate::fetch::FetchCode;
    use crate::limits::{ChannelLimits, MIN_QUEUE};
    use crate::machine::tests::{
        CLOCK_LOOP, DONE, START_1, Sink, idle_kernel, kernel_options, lookup, options, run,
        smp_kernel, tiny, wat, yielding_kernel,
    };
    use crate::testdir::TempDir;
    use crate::tty::{
        Detachable, F_CRITICAL, KILL_WAIT, O_ARG, O_ATTACH, O_CONNECT, O_CRITICAL, O_CWD, O_DETACH,
        O_ENV, O_PIPES, O_REPLAY, O_TERM, O_USER, Size, Stage, T_DATA, T_EOF, T_RESIZE, T_SIGNAL,
    };
    use crate::ttytest::GuestEndState;
    use crate::ttytest::{ApiRig, OpenSeen, Prog, places};
    use crate::vsock::Vsock;
    use crate::vsockapi::VsockClose;
    use crate::vsockhost::{OP_RST, OP_SHUTDOWN, SHUT_RCV, SHUT_SEND, VsockCode, VsockError};

    /// `Machine::start_in` on `opts` with the tests' lookup; `out` and `log` both go to the sink.
    fn start(opts: &Options) -> (Result<Machine, StartError>, Arc<Control>, Sink) {
        let (control, sink) = (Control::new(), Sink::default());
        let (out, log) = (Box::new(sink.clone()), Box::new(sink.clone()));
        let m = Machine::start_in(opts.clone(), lookup(opts), control.clone(), out, log);
        (m, control, sink)
    }

    fn test_stop() -> Exit {
        Exit {
            code: 124,
            reason: "test".into(),
        }
    }

    #[test]
    fn start_returns_once_the_kernel_runs_and_wait_gives_its_exit() {
        let dir = TempDir::new();
        let k = wat(&tiny("", "(call $exit (i32.const 7))"));
        let (m, _, _) = start(&kernel_options(&dir, &k));
        let m = m.expect("the machine starts");
        assert!(m.chan().is_none(), "no channel without the device");
        let other = m.clone();
        for e in [m.wait(), m.wait(), other.wait()] {
            assert_eq!((e.code, e.reason.as_str()), (7, "halt"));
        }
        let e = m.wait_timeout(Duration::from_millis(1));
        assert_eq!(e.map(|e| e.code), Some(7));
    }

    #[test]
    fn a_start_error_is_the_exit_run_would_give() {
        let dir = TempDir::new();
        let opts = options(dir.0.join("no-such.wasm"), &dir.cache());
        let (m, control, _) = start(&opts);
        let ran = run(
            &opts,
            Control::new(),
            Box::new(io::sink()),
            Box::new(io::sink()),
        );
        assert_eq!(ran.code, 1, "{ran:?}");
        let other = StartError {
            kind: StartErrorKind::Other,
            exit: ran.clone(),
        };
        assert_eq!(m.err(), Some(other));
        // As after run: the machine is over before start returns.
        assert_eq!(control.stop_requested(), Some(ran));
    }

    #[test]
    fn wait_timeout_is_none_while_the_machine_runs_and_stop_ends_it() {
        let dir = TempDir::new();
        let (m, _, _) = start(&kernel_options(&dir, &idle_kernel()));
        let m = m.expect("the machine starts");
        assert_eq!(m.wait_timeout(Duration::from_millis(100)), None);
        let t = Instant::now();
        let e = m.stop(test_stop());
        assert!(t.elapsed() < Duration::from_secs(2), "{:?}", t.elapsed());
        assert_eq!(e, test_stop());
        assert_eq!(m.wait(), e);
    }

    #[test]
    fn machine_wait_returns_after_every_cpu_ended() {
        let dir = TempDir::new();
        // CPU 1 reads its clock until the machine ends; CPU 0 exits 7 once CPU 1 runs.
        let cpu0 = format!("{START_1} (call $wait0 (i32.const {DONE})) (call $exit (i32.const 7))");
        let cpu1 = format!("(call $raise0 (i32.const {DONE})) {CLOCK_LOOP}");
        let mut opts = kernel_options(&dir, &wat(&smp_kernel(&cpu0, &cpu1)));
        opts.cpus = 2;
        let (m, _, sink) = start(&opts);
        let m = m.expect("the machine starts");
        assert_eq!(m.cpus(), 2);
        let e = m.wait();
        assert_eq!((e.code, e.reason.as_str()), (7, "halt"));
        // The end joins every CPU before the exit is given, or logs the ones it left.
        assert!(!sink.text().contains("did not stop"), "{}", sink.text());
    }

    #[test]
    fn start_returns_before_the_kernel_exits() {
        let dir = TempDir::new();
        let (m, control, _) = start(&kernel_options(&dir, &yielding_kernel()));
        let m = m.expect("the machine starts");
        assert_eq!(m.wait_timeout(Duration::ZERO), None);
        assert!(control.wait_started());
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn the_channel_ends_with_the_machine() {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &wat(&tiny("", "(call $exit (i32.const 0))")));
        opts.vsock = Some(Vsock::closed());
        let (m, _, _) = start(&opts);
        let m = m.expect("the machine starts");
        assert_eq!(m.join().code, 0);
        assert!(m.chan().expect("the device's channel").is_down());
    }

    #[test]
    fn poll_wait_wakes_every_task_at_the_exit() {
        let dir = TempDir::new();
        let (m, control, _) = start(&kernel_options(&dir, &idle_kernel()));
        let m = m.expect("the machine starts");
        let other = m.clone();
        let (a, b) = (wake_counter(), wake_counter());
        let (mut ca, mut cb) = (Context::from_waker(&a.1), Context::from_waker(&b.1));
        assert!(m.poll_wait(&mut ca).is_pending());
        assert!(other.poll_wait(&mut cb).is_pending());
        // The same task polls again: one wake still.
        assert!(m.poll_wait(&mut ca).is_pending());
        control.stop(test_stop());
        eventually("both wakes", 5 * SEC, || {
            woken(&a.0) == 1 && woken(&b.0) == 1
        });
        assert_eq!(m.poll_wait(&mut ca), Poll::Ready(test_stop()));
        assert_eq!(other.poll_wait(&mut cb), Poll::Ready(test_stop()));
        assert_eq!(woken(&a.0), 1);
        assert_eq!(m.join(), test_stop());
    }

    /// A log that sleeps on each line holding `slow`, as an embedder's slow writer does.
    struct SlowOn(Sink, &'static str);

    impl Write for SlowOn {
        fn write(&mut self, b: &[u8]) -> io::Result<usize> {
            if String::from_utf8_lossy(b).contains(self.1) {
                thread::sleep(Duration::from_millis(500));
            }
            self.0.write(b)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn a_call_the_end_aborts_finds_the_exit_told() {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &idle_kernel());
        opts.vsock = Some(Vsock::closed());
        // The stats lines come after the CPUs' end: a slow log holds them.
        opts.stats = true;
        let (control, sink) = (Control::new(), Sink::default());
        let (out, log) = (
            Box::new(sink.clone()),
            Box::new(SlowOn(sink.clone(), "(32-bit memory)")),
        );
        let m = Machine::start_in(opts.clone(), lookup(&opts), control.clone(), out, log)
            .expect("the machine starts");
        let listener = m.vsock_listen(5000).expect("a listener");
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || tx.send(listener.accept().map(|s| s.is_some())));
        control.stop(test_stop());
        let accepted = rx.recv_timeout(Duration::from_secs(10));
        assert_eq!(accepted, Ok(Ok(false)), "{}", sink.text());
        // The accept ended because the machine did: its exit is told.
        assert_eq!(m.wait_timeout(Duration::ZERO), Some(test_stop()));
    }

    fn control_used() -> Exit {
        Exit {
            code: 1,
            reason: "this Control already ran a machine".into(),
        }
    }

    #[test]
    fn a_control_runs_one_machine() {
        let dir = TempDir::new();
        let opts = kernel_options(&dir, &idle_kernel());
        let (a, control, _) = start(&opts);
        let a = a.expect("the machine starts");
        let again = || {
            let (o, g) = (Box::new(io::sink()), Box::new(io::sink()));
            let e = Machine::start_in(opts.clone(), lookup(&opts), control.clone(), o, g).err();
            e.map(|e| (e.kind, e.exit))
        };
        // A second machine on it is refused, and leaves the first and its Control alone.
        assert_eq!(again(), Some((StartErrorKind::ControlUsed, control_used())));
        assert_eq!(a.wait_timeout(100 * MS), None);
        assert_eq!(control.stop_requested(), None);
        // After the end too, also for run.
        assert_eq!(a.stop(test_stop()), test_stop());
        assert_eq!(again(), Some((StartErrorKind::ControlUsed, control_used())));
        let (o, g) = (Box::new(io::sink()), Box::new(io::sink()));
        assert_eq!(run(&opts, control.clone(), o, g), control_used());
        assert_eq!(control.stop_requested(), Some(test_stop()));
    }

    #[test]
    fn a_control_stopped_before_the_start_gives_its_stop_at_once() {
        let dir = TempDir::new();
        // No kernel file: the stop is the answer, before anything is read.
        let opts = options(dir.0.join("no-such.wasm"), &dir.cache());
        let control = Control::new();
        control.stop(test_stop());
        let (o, g) = (Box::new(io::sink()), Box::new(io::sink()));
        let m = Machine::start_in(opts.clone(), lookup(&opts), control, o, g);
        let stopped = StartError {
            kind: StartErrorKind::Stopped,
            exit: test_stop(),
        };
        assert_eq!(m.err(), Some(stopped));
        let control = Control::new();
        control.stop(test_stop());
        let (o, g) = (Box::new(io::sink()), Box::new(io::sink()));
        assert_eq!(run(&opts, control, o, g), test_stop());
    }

    #[test]
    fn a_thread_that_ended_without_an_exit_gives_code_1() {
        let (done, exit) = oneshot::<Exit>();
        drop(done);
        let m = Machine::for_test(Control::new(), None, exit);
        let want = Exit {
            code: 1,
            reason: "the machine's thread ended without an exit".into(),
        };
        assert_eq!(m.wait(), want);
        assert_eq!(m.wait_timeout(Duration::ZERO), Some(want));
    }

    #[test]
    fn machine_is_send_sync_and_clone() {
        fn check<T: Send + Sync + Clone>() {}
        check::<Machine>();
        check::<Command>();
        check::<CancelToken>();
        // A process and its streams can move to other threads.
        fn send<T: Send>() {}
        send::<Process>();
        send::<StreamReader>();
        send::<StreamWriter>();
        // As std's TcpStream: any thread reads, writes or shuts it down.
        fn shared<T: Send + Sync>() {}
        shared::<GuestStream>();
        shared::<Forward>();
        check::<ConnectOptions>();
        // A pty's resize, kill and close take &self: any thread may call them.
        shared::<Pty>();
        check::<PtyOptions>();
        check::<AttachOptions>();
    }

    #[test]
    fn dropping_the_last_machine_stops_it() {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &idle_kernel());
        opts.vsock = Some(Vsock::closed());

        // A clone kept elsewhere keeps the machine running.
        let (m, control, _) = start(&opts);
        let kept = m.expect("the machine starts").clone();
        assert_eq!(kept.wait_timeout(Duration::from_millis(100)), None);
        assert_eq!(control.stop_requested(), None);
        assert_eq!(kept.stop(test_stop()), test_stop());

        let (m, control, sink) = start(&opts);
        let m = m.expect("the machine starts");
        let chan = m.chan().expect("the device's channel").clone();
        let t = Instant::now();
        drop(m);
        // The CPU thread drops `out` and `log` at its end; the channel thread shuts its API.
        let over = || Arc::strong_count(&sink.buf) == 1 && chan.is_down();
        while !over() && t.elapsed() < Duration::from_secs(2) {
            thread::sleep(Duration::from_millis(10));
        }
        assert!(
            over(),
            "the machine still runs 2 s after its last handle was dropped"
        );
        let dropped = Exit {
            code: 1,
            reason: "the last machine handle was dropped".into(),
        };
        assert_eq!(control.stop_requested(), Some(dropped));
        // Not even "[host] vsock: the channel thread did not stop within 2 s; left running".
        assert_eq!(sink.text(), "");
    }

    /// A machine whose boot command `x` holds `cell`, as a handler that calls the machine does.
    fn holding<T: Send + 'static>(
        cell: Arc<Mutex<Option<T>>>,
    ) -> (Machine, Arc<Control>, Sink, TempDir) {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &idle_kernel());
        let handler = move |_: &mut crate::commands::CommandContext| {
            let _held = lock(&cell);
            Ok(crate::commands::CommandExit::Status(0))
        };
        opts.vsock = Some(Vsock {
            commands: vec![CommandSpec::new("x", handler)],
            ..Vsock::closed()
        });
        let (m, control, sink) = start(&opts);
        (m.expect("the machine starts"), control, sink, dir)
    }

    /// Whether the machine is over within 2 s: its Control stopped, its writers dropped.
    fn over_within_2_s(control: &Control, sink: &Sink) -> bool {
        let t = Instant::now();
        let over = || control.stop_requested().is_some() && Arc::strong_count(&sink.buf) == 1;
        while !over() && t.elapsed() < Duration::from_secs(2) {
            thread::sleep(Duration::from_millis(10));
        }
        over()
    }

    #[test]
    fn a_handler_that_holds_a_weak_machine_does_not_keep_it_running() {
        let cell = Arc::new(Mutex::new(None));
        let (m, control, sink, _dir) = holding(cell.clone());
        let weak = m.downgrade();
        *lock(&cell) = Some(weak.clone());
        let up = weak.upgrade().expect("the machine is there");
        assert_eq!(up.cpus(), 1);
        drop((m, up));
        assert!(over_within_2_s(&control, &sink), "the machine runs on");
        assert!(weak.upgrade().is_none());
    }

    const SEC: Duration = Duration::from_secs(1);
    const MS: Duration = Duration::from_millis(1);

    /// A rig with the closed limits whose every session runs what `prog` gives.
    fn rig_of(prog: impl Fn() -> Prog + Send + 'static) -> ApiRig {
        ApiRig::new(ChannelLimits::closed(), move |_| prog())
    }

    fn print(out: &[u8], err: &[u8], how: u8, code: u8) -> Prog {
        Prog::Print {
            out: out.to_vec(),
            err: err.to_vec(),
            how,
            code,
        }
    }

    /// `n` bytes of a pattern that does not repeat within a frame.
    fn pattern(n: usize, seed: usize) -> Vec<u8> {
        (0..n).map(|i| ((i + seed) % 251) as u8).collect()
    }

    fn read_all(r: &mut StreamReader) -> Vec<u8> {
        let mut got = Vec::new();
        r.read_to_end(&mut got).expect("the stream ends with EOF");
        got
    }

    fn spawned(m: &Machine, cmd: &Command) -> Process {
        m.spawn(cmd).expect("the program starts")
    }

    fn code<T: std::fmt::Debug>(r: Result<T, SessionError>) -> SessionCode {
        r.expect_err("an error").code
    }

    /// Waits up to `limit` for `done`; panics with `what` past it.
    fn eventually(what: &str, limit: Duration, done: impl Fn() -> bool) {
        let t = Instant::now();
        while !done() {
            assert!(t.elapsed() < limit, "{what}: not within {limit:?}");
            thread::sleep(MS);
        }
    }

    /// Cancels `token` from another thread after `d`.
    fn cancel_after(token: &CancelToken, d: Duration) -> thread::JoinHandle<()> {
        let token = token.clone();
        thread::spawn(move || {
            thread::sleep(d);
            token.cancel();
        })
    }

    /// The end of `p` once it came, failing after `limit` instead of hanging.
    fn ended_within(p: &Pty, limit: Duration) -> Result<End, SessionError> {
        eventually("the pty's end", limit, || p.try_wait().is_some());
        p.wait()
    }

    #[test]
    fn exec_gives_stdout_stderr_and_the_status() {
        let rig = rig_of(|| print(b"out\n", b"err\n", 0, 4));
        let script = "echo out; echo err >&2; exit 4";
        let cmd = Command::new("sh")
            .args(["-c", script])
            .cwd("/")
            .env("A", "1");
        let want = Output {
            stdout: b"out\n".to_vec(),
            stderr: b"err\n".to_vec(),
            status: End::Exited(4),
        };
        assert_eq!(rig.machine.exec(&cmd), Ok(want));
        let kw = rig.kw.lock().unwrap();
        let open = &kw.opens[0];
        let zero = Size {
            cols: 0,
            rows: 0,
            xpixel: 0,
            ypixel: 0,
        };
        assert_eq!(open.size, zero);
        let tlv = |tag: u8, v: &str| (tag, v.as_bytes().to_vec());
        let options = vec![
            tlv(O_ENV, "A=1"),
            tlv(O_ARG | O_CRITICAL, "sh"),
            tlv(O_ARG | O_CRITICAL, "-c"),
            tlv(O_ARG | O_CRITICAL, script),
            tlv(O_CWD | O_CRITICAL, "/"),
            tlv(O_PIPES | O_CRITICAL, ""),
            tlv(O_USER, ""),
        ];
        assert_eq!(open.options, options, "PIPES critical, no TERM, USER empty");
    }

    #[test]
    fn exec_feeds_300_kb_through_cat() {
        let rig = rig_of(|| Prog::Cat);
        let input = pattern(307_200, 0);
        let cmd = Command::new("cat").stdin(input.clone()).output_cap(1 << 20);
        let got = rig.machine.exec(&cmd).expect("cat's output");
        assert!(got.stdout == input, "stdout differs");
        assert_eq!((got.stderr.len(), got.status), (0, End::Exited(0)));
        let kw = rig.kw.lock().unwrap();
        let data: Vec<usize> = kw
            .frames
            .iter()
            .filter(|f| f.kind == T_DATA)
            .map(|f| f.payload.len())
            .collect();
        assert_eq!(data.iter().sum::<usize>(), 307_200);
        assert!(data.iter().all(|&n| n <= 4_096), "{data:?}");
    }

    #[test]
    fn an_exec_started_before_the_kernel_takes_packets_is_answered_after_it() {
        let rig = rig_of(|| print(b"up", b"", 0, 0));
        rig.pause_guest(300 * MS);
        let t = Instant::now();
        let got = rig.machine.exec(&Command::new("true")).expect("an answer");
        let took = t.elapsed();
        assert_eq!(got.stdout, b"up");
        assert!(took >= 250 * MS && took < 5 * SEC, "{took:?}");
    }

    #[test]
    fn start_failures_carry_stage_and_guest_code() {
        let text = "chdir /no/such/dir: No such file or directory";
        let rig = rig_of(move || Prog::Refuse(text.into()));
        let want = SessionError {
            code: SessionCode::Eremote,
            message: format!("kwtty: {text}"),
            stage: Some(Stage::Chdir),
            guest_code: Some("ENOENT".into()),
        };
        let cmd = Command::new("ls").cwd("/no/such/dir");
        assert_eq!(rig.machine.exec(&cmd), Err(want.clone()));
        assert_eq!(rig.machine.spawn(&cmd).map(|p| p.pid()), Err(want));
    }

    #[test]
    fn bad_commands_are_range_errors_before_anything_is_sent() {
        let rig = rig_of(|| Prog::Sleep);
        let m = &rig.machine;
        let range = |e: SessionError, text: &str| {
            assert_eq!((e.code, e.code.name()), (SessionCode::Range, "RangeError"));
            assert_eq!(e.message, text);
        };
        let needs = "kwtty: exec needs a program (file)";
        range(m.exec(&Command::shell()).unwrap_err(), needs);
        let nul = "kwtty: argument \"a\\0b\" contains NUL";
        range(m.exec(&Command::new("echo").arg("a\0b")).unwrap_err(), nul);
        range(m.spawn(&Command::new("echo").arg("a\0b")).unwrap_err(), nul);
        let stdin = "kwtty: spawn takes no stdin bytes: write them to Process.stdin";
        range(m.spawn(&Command::new("cat").stdin("x")).unwrap_err(), stdin);
        let run = "kwtty: spawn takes no run timeout: kill the process";
        range(
            m.spawn(&Command::new("cat").run_timeout(SEC)).unwrap_err(),
            run,
        );
        let discard =
            "kwtty: exec collects both streams: discard_stdout and discard_stderr are for spawn";
        range(
            m.exec(&Command::new("cat").discard_stdout()).unwrap_err(),
            discard,
        );
        range(
            m.exec(&Command::new("cat").discard_stderr()).unwrap_err(),
            discard,
        );
        assert_eq!(rig.kw.lock().unwrap().requests, 0);
    }

    #[test]
    fn exec_and_spawn_drop_their_cancel_hooks() {
        let token = CancelToken::new();
        let hooks = || lock(&token.0).hooks.len();
        let rig = rig_of(|| print(b"out\n", b"", 0, 0));
        let out = rig.machine.exec(&Command::new("echo").cancel(&token));
        assert_eq!(out.map(|o| o.stdout), Ok(b"out\n".to_vec()));
        assert_eq!(hooks(), 0, "exec");
        let rig = rig_of(|| Prog::Sleep);
        let p = rig.machine.spawn(&Command::new("sleep").cancel(&token));
        let p = p.expect("spawned");
        assert_eq!(hooks(), 0, "spawn");
        // A cancel after the open reaches nothing: the program runs on.
        token.cancel();
        assert_eq!(p.try_wait(), None);
    }

    #[test]
    fn a_cancel_from_another_thread_ends_exec_aborted() {
        let rig = rig_of(|| Prog::Sleep);
        let token = CancelToken::new();
        let canceller = cancel_after(&token, 100 * MS);
        let t = Instant::now();
        let e = rig
            .machine
            .exec(&Command::new("sleep").arg("9").cancel(&token))
            .unwrap_err();
        assert!(t.elapsed() < 2 * SEC, "{:?}", t.elapsed());
        canceller.join().unwrap();
        let killed = "kwtty: exec was cancelled; the program got SIGKILL";
        assert_eq!((e.code, e.message.as_str()), (SessionCode::Aborted, killed));
        assert_eq!(rig.kw.lock().unwrap().signals, ["KILL"]);

        // A token cancelled before the call: nothing is sent.
        assert!(token.is_cancelled());
        let requests = rig.kw.lock().unwrap().requests;
        let aborted = SessionError::new(
            SessionCode::Aborted,
            "kwtty: aborted while opening the session",
        );
        let cmd = Command::new("true").cancel(&token);
        assert_eq!(rig.machine.exec(&cmd), Err(aborted.clone()));
        let spawn = rig.machine.spawn(&cmd).map(|p| p.pid());
        assert_eq!(spawn, Err(aborted.clone()));
        assert_eq!(rig.kw.lock().unwrap().requests, requests);

        // While opening: a guest that never answers OPEN.
        let rig = rig_of(|| Prog::Mute);
        for spawn in [false, true] {
            let token = CancelToken::new();
            let canceller = cancel_after(&token, 100 * MS);
            let cmd = Command::new("sleep").cancel(&token);
            let t = Instant::now();
            let got = if spawn {
                rig.machine.spawn(&cmd).map(|p| p.pid())
            } else {
                rig.machine.exec(&cmd).map(|_| 0)
            };
            assert_eq!(got, Err(aborted.clone()), "spawn {spawn}");
            assert!(t.elapsed() < 2 * SEC, "{:?}", t.elapsed());
            canceller.join().unwrap();
        }
    }

    /// A machine without the vsock device, and the completer that keeps its exit unset.
    fn without_device() -> (Machine, crate::stream::Completer<Exit>) {
        let (done, exit) = oneshot::<Exit>();
        (Machine::for_test(Control::new(), None, exit), done)
    }

    /// The call `what` on a machine without the device.
    fn no_device(what: &str) -> SessionError {
        let text = format!(
            "{what} needs the vsock device, which this machine has not (Options.vsock is None)"
        );
        SessionError::new(SessionCode::Enodev, text)
    }

    #[test]
    fn without_the_device_every_call_is_enodev() {
        let (m, _done) = without_device();
        assert_eq!(m.exec(&Command::new("true")), Err(no_device("exec")));
        let spawn = m.spawn(&Command::new("true")).map(|p| p.pid());
        assert_eq!(spawn, Err(no_device("spawn")));
    }

    #[test]
    fn calls_after_the_machine_ended_answer_econnaborted() {
        let rig = rig_of(|| Prog::Sleep);
        let mut p = spawned(&rig.machine, &Command::new("sleep"));
        rig.stop();
        let t = Instant::now();
        let exited = SessionError::new(SessionCode::Econnaborted, "kwtty: the kernel exited");
        assert_eq!(rig.machine.exec(&Command::new("true")), Err(exited.clone()));
        let spawn = rig.machine.spawn(&Command::new("true")).map(|p| p.pid());
        assert_eq!(spawn, Err(exited));
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
        assert_eq!(p.kill("KILL"), Ok(()));
        let w = p.stdin.as_mut().expect("stdin").write(b"x").unwrap_err();
        let kinds = [ErrorKind::ConnectionAborted, ErrorKind::BrokenPipe];
        assert!(kinds.contains(&w.kind()), "{w:?}");
        assert_eq!(p.wait(), Ok(End::Lost));
    }

    #[test]
    fn a_call_in_flight_returns_when_the_machine_stops() {
        // poweroff's kwtty has not sent OPENED yet: its program ends the kernel first.
        let poweroff = |o: &OpenSeen| o.option(O_ARG | O_CRITICAL) == Some(b"poweroff");
        let pick = move |o: &OpenSeen| if poweroff(o) { Prog::Mute } else { Prog::Sleep };
        let rig = ApiRig::new(ChannelLimits::closed(), pick);
        let m = &rig.machine;
        thread::scope(|s| {
            let a = s.spawn(|| m.exec(&Command::new("sleep")));
            let (spawned_tx, spawned_rx) = mpsc::channel();
            let b = s.spawn(move || {
                let mut p = spawned(m, &Command::new("sleep"));
                spawned_tx.send(()).unwrap();
                let mut buf = [0u8; 16];
                let n = p.stdout.as_mut().expect("stdout").read(&mut buf);
                (n.map_err(|e| e.kind()), p.wait())
            });
            spawned_rx.recv_timeout(5 * SEC).expect("B's program runs");
            // A runs once its EOF went out, after OPENED.
            let eof = || {
                rig.kw
                    .lock()
                    .unwrap()
                    .frames
                    .iter()
                    .any(|f| f.kind == T_EOF)
            };
            eventually("A's program runs", 5 * SEC, eof);
            let d = s.spawn(|| m.exec(&Command::new("poweroff").arg("-f")));
            let open = || rig.kw.lock().unwrap().opens.iter().any(poweroff);
            eventually("D's OPEN reached kwtty", 5 * SEC, open);
            let requests = rig.kw.lock().unwrap().requests;
            rig.kw.lock().unwrap().refuse_next(usize::MAX);
            let c = s.spawn(|| m.exec(&Command::new("true")));
            let retrying = || rig.kw.lock().unwrap().requests >= requests + 2;
            eventually("C retries", 5 * SEC, retrying);
            let t = Instant::now();
            rig.stop();
            assert_eq!(code(a.join().unwrap()), SessionCode::Econnreset);
            assert_eq!(b.join().unwrap(), (Ok(0), Ok(End::Lost)));
            assert_eq!(code(c.join().unwrap()), SessionCode::Econnaborted);
            assert_eq!(code(d.join().unwrap()), SessionCode::Econnreset);
            assert!(t.elapsed() < 2 * SEC, "{:?}", t.elapsed());
        });
    }

    #[test]
    fn calls_against_a_guest_that_never_answers_time_out_and_stay_bounded() {
        let limits = ChannelLimits {
            conns: 4,
            to_guest_queue: MIN_QUEUE,
            ..ChannelLimits::closed()
        };
        let rig = ApiRig::deaf_guest(limits);
        let cmd = Command::new("true").open_timeout(20 * MS);
        let done = AtomicBool::new(false);
        let call = || code(rig.machine.exec(&cmd));
        let (codes, (bytes, open)) = thread::scope(|s| {
            let sampler = s.spawn(|| {
                let (mut bytes, mut open) = (0, 0);
                while !done.load(SeqCst) {
                    bytes = bytes.max(rig.shared.to_guest_bytes());
                    open = open.max(rig.stats().expect("the loop runs").open);
                    thread::sleep(MS);
                }
                (bytes, open)
            });
            let workers: Vec<_> = (0..8)
                .map(|_| s.spawn(|| (0..500).map(|_| call()).collect::<Vec<_>>()))
                .collect();
            let codes: Vec<SessionCode> = workers
                .into_iter()
                .flat_map(|w| w.join().unwrap())
                .collect();
            done.store(true, SeqCst);
            (codes, sampler.join().unwrap())
        });
        assert_eq!(codes.len(), 4_000);
        let count = |c| codes.iter().filter(|&&x| x == c).count();
        let timed_out = count(SessionCode::Etimedout);
        let no_room = count(SessionCode::Enobufs);
        assert_eq!(timed_out + no_room, 4_000, "only ETIMEDOUT and ENOBUFS");
        assert!(timed_out > 0 && no_room > 0, "{timed_out} {no_room}");
        assert!(bytes <= MIN_QUEUE + 65_580, "{bytes} bytes for the guest");
        assert!(open <= 4, "{open} connections");
        let t = Instant::now();
        rig.stop();
        assert!(t.elapsed() < 2 * SEC, "{:?}", t.elapsed());
        assert!(
            rig.lines.lock().unwrap().is_empty(),
            "the channel thread stopped in time"
        );
    }

    #[test]
    fn spawn_streams_stdin_and_ends_at_eof() {
        let rig = rig_of(|| Prog::Cat);
        let mut p = spawned(&rig.machine, &Command::new("cat"));
        assert_eq!(p.pid(), 101);
        let mut stdin = p.stdin.take().expect("stdin");
        stdin.write_all(b"one\n").unwrap();
        stdin.write_all(b"two\n").unwrap();
        stdin.flush().unwrap();
        stdin.close();
        assert_eq!(read_all(p.stdout.as_mut().unwrap()), b"one\ntwo\n");
        assert_eq!(read_all(p.stderr.as_mut().unwrap()), b"");
        assert_eq!(p.wait(), Ok(End::Exited(0)));
        assert_eq!(p.try_wait(), Some(Ok(End::Exited(0))));
    }

    #[test]
    fn kill_sends_the_named_signal() {
        let rig = rig_of(|| Prog::Sleep);
        let term = End::Signaled {
            signal: 15,
            core_dumped: false,
        };
        for name in ["TERM", "SIGTERM"] {
            let mut p = spawned(&rig.machine, &Command::new("sleep").arg("9"));
            assert_eq!(p.try_wait(), None);
            assert_eq!(p.kill(name), Ok(()));
            assert_eq!(p.wait(), Ok(term.clone()), "{name}");
            // Ended: nothing more is sent.
            assert_eq!(p.kill("KILL"), Ok(()));
        }
        assert_eq!(rig.kw.lock().unwrap().signals, ["TERM", "TERM"]);
        let p = spawned(&rig.machine, &Command::new("sleep").arg("9"));
        let e = p.kill("NOPE").unwrap_err();
        let unknown = "kwtty: unknown signal \"NOPE\"";
        assert_eq!((e.code, e.message.as_str()), (SessionCode::Range, unknown));
    }

    #[test]
    fn a_dropped_stdout_does_not_hold_the_program() {
        let rig = rig_of(|| print(&[b'o'; 4 << 20], b"e", 0, 0));
        for discard in [false, true] {
            let cmd = Command::new("yes");
            let cmd = if discard { cmd.discard_stdout() } else { cmd };
            let mut p = spawned(&rig.machine, &cmd);
            assert_eq!(p.stdout.is_none(), discard);
            drop(p.stdout.take());
            let t = Instant::now();
            assert_eq!(read_all(p.stderr.as_mut().unwrap()), b"e");
            assert_eq!(p.wait(), Ok(End::Exited(0)));
            assert!(t.elapsed() < 5 * SEC, "{:?}", t.elapsed());
        }
    }

    #[test]
    fn wait_with_output_reads_both_streams_without_a_deadlock() {
        let (out, err) = (pattern(1 << 20, 0), pattern(1 << 20, 7));
        let (o, e) = (out.clone(), err.clone());
        let rig = rig_of(move || print(&o, &e, 0, 0));
        let p = spawned(&rig.machine, &Command::new("x").output_cap(2 << 20));
        let got = p.wait_with_output().expect("both streams");
        assert!(got.stdout == out && got.stderr == err, "the streams differ");
        assert_eq!(got.status, End::Exited(0));

        // Over the cap: a program that never ends by itself ends only by the kill.
        let rig = rig_of(|| Prog::Flood);
        let p = spawned(&rig.machine, &Command::new("yes").output_cap(1_000));
        let e = p.wait_with_output().unwrap_err();
        let text = "kwtty: stdout went over the output cap (1000 bytes); the program got SIGKILL";
        assert_eq!((e.code, e.message.as_str()), (SessionCode::Enobufs, text));
        assert_eq!(rig.kw.lock().unwrap().signals, ["KILL"]);
    }

    #[test]
    fn wait_with_output_over_the_cap_hangs_up_a_program_that_reads_no_input() {
        let rig = rig_of(|| Prog::DeafFlood);
        let mut p = spawned(&rig.machine, &Command::new("yes").output_cap(1_000));
        // stdin past what the guest takes: the KILL waits behind bytes it never reads.
        let mut stdin = p.stdin.take().expect("stdin");
        stdin.set_timeout(Some(100 * MS));
        let block = vec![b'w'; 65_536];
        let e = loop {
            if let Err(e) = stdin.write(&block) {
                break e;
            }
        };
        assert_eq!(e.kind(), ErrorKind::TimedOut);
        p.stdin = Some(stdin);
        let t = Instant::now();
        let e = p.wait_with_output().unwrap_err();
        let took = t.elapsed();
        assert_eq!(e.code, SessionCode::Enobufs, "{e:?}");
        assert!(took >= KILL_WAIT && took < KILL_WAIT + SEC, "{took:?}");
        // SHUTDOWN(3), then the reset; the host refuses whatever the flood sent across them.
        eventually("the close, then the RST", SEC, || {
            rig.kw.lock().unwrap().closes.len() >= 2
        });
        let kw = rig.kw.lock().unwrap();
        let (first, rest) = kw.closes.split_first().expect("a close");
        assert_eq!(
            *first,
            (OP_SHUTDOWN, SHUT_RCV | SHUT_SEND),
            "{:?}",
            kw.closes
        );
        assert!(rest.iter().all(|c| *c == (OP_RST, 0)), "{:?}", kw.closes);
        assert!(kw.signals.is_empty() && kw.hangups == 1, "{:?}", kw.signals);
    }

    #[test]
    fn wait_closes_stdin_first() {
        let rig = rig_of(|| Prog::Cat);
        let mut p = spawned(&rig.machine, &Command::new("cat"));
        assert_eq!(p.wait(), Ok(End::Exited(0)));
        assert!(p.stdin.is_none());
    }

    #[test]
    fn dropping_a_process_hangs_it_up() {
        let progs: [fn() -> Prog; 2] = [|| Prog::Sleep, || Prog::Flood];
        for prog in progs {
            let rig = rig_of(prog);
            let p = spawned(&rig.machine, &Command::new("x"));
            drop(p);
            eventually("one hangup", SEC, || rig.kw.lock().unwrap().hangups == 1);
            let open = || rig.stats().map(|s| s.open);
            eventually("no connection left", SEC, || open() == Some(0));
        }
    }

    #[test]
    fn an_exec_whose_guest_reads_nothing_returns_after_the_kill_wait() {
        let rig = rig_of(|| Prog::Deaf);
        let cmd = Command::new("sleep")
            .stdin(vec![b'x'; 1 << 20])
            .run_timeout(200 * MS);
        let t = Instant::now();
        assert_eq!(code(rig.machine.exec(&cmd)), SessionCode::Etimedout);
        let took = t.elapsed();
        let grace = 200 * MS + KILL_WAIT;
        assert!(took >= grace && took < grace + SEC, "{took:?}");
        eventually("the hangup", SEC, || rig.kw.lock().unwrap().hangups == 1);
        assert!(rig.kw.lock().unwrap().signals.is_empty());
    }

    /// A waker that counts its wakes.
    #[derive(Default)]
    struct Wakes(AtomicUsize);

    impl Wake for Wakes {
        fn wake(self: Arc<Self>) {
            self.wake_by_ref();
        }

        fn wake_by_ref(self: &Arc<Self>) {
            self.0.fetch_add(1, SeqCst);
        }
    }

    fn wake_counter() -> (Arc<Wakes>, Waker) {
        let wakes = Arc::new(Wakes::default());
        (wakes.clone(), Waker::from(wakes))
    }

    fn woken(w: &Wakes) -> usize {
        w.0.load(SeqCst)
    }

    fn ready_error<T: std::fmt::Debug>(p: Poll<io::Result<T>>) -> ErrorKind {
        match p {
            Poll::Ready(Err(e)) => e.kind(),
            other => panic!("not an error: {other:?}"),
        }
    }

    #[test]
    fn a_machine_and_its_handles_print_what_they_hold() {
        let dir = TempDir::new();
        let (m, _, _) = start(&kernel_options(&dir, &idle_kernel()));
        let m = m.expect("the machine starts");
        let weak = m.downgrade();
        assert_eq!(format!("{m:?}"), "Machine { cpus: 1, exit: None, .. }");
        assert_eq!(format!("{weak:?}"), "WeakMachine { alive: true }");
        m.stop(test_stop());
        let over = r#"Machine { cpus: 1, exit: Some(Exit { code: 124, reason: "test" }), .. }"#;
        assert_eq!(format!("{m:?}"), over);
        drop(m);
        assert_eq!(format!("{weak:?}"), "WeakMachine { alive: false }");
        let (tx, rx) = pipe(8);
        let r = StreamReader::new(rx);
        assert_eq!(format!("{r:?}"), "StreamReader { timeout: None, .. }");
        let mut w = StreamWriter::new(tx);
        w.set_timeout(Some(SEC));
        let open = "StreamWriter { closed: false, timeout: Some(1s), .. }";
        assert_eq!(format!("{w:?}"), open);
    }

    #[test]
    fn a_commands_debug_leaves_out_env_values_and_stdin() {
        let cmd = Command::new("env")
            .env("TOKEN", "s3cret")
            .stdin("hidden input");
        let text = format!("{cmd:?}");
        assert!(text.contains(r#"env_keys: ["TOKEN"]"#), "{text}");
        assert!(text.contains("stdin_bytes: Some(12)"), "{text}");
        assert!(
            !text.contains("s3cret") && !text.contains("hidden"),
            "{text}"
        );
        assert!(text.contains(r#"program: Some("env")"#), "{text}");
    }

    #[test]
    fn poll_read_is_pending_until_bytes_then_wakes() {
        let (tx, rx) = pipe(8);
        let mut r = StreamReader::new(rx);
        let (wakes, waker) = wake_counter();
        let mut cx = Context::from_waker(&waker);
        let mut buf = [0u8; 8];
        assert!(r.poll_read(&mut cx, &mut buf).is_pending());
        let writer = thread::spawn(move || {
            assert_eq!(tx.write(b"abc", Some(SEC)).unwrap(), 3);
            tx
        });
        let tx = writer.join().unwrap();
        assert_eq!(woken(&wakes), 1);
        assert!(matches!(r.poll_read(&mut cx, &mut buf), Poll::Ready(Ok(3))));
        assert_eq!(&buf[..3], b"abc");
        assert!(r.poll_read(&mut cx, &mut buf).is_pending());
        tx.end(PipeEnd::Eof);
        assert_eq!(woken(&wakes), 2);
        for _ in 0..2 {
            assert!(matches!(r.poll_read(&mut cx, &mut buf), Poll::Ready(Ok(0))));
        }

        // As `read`: a writer that went away fails the reader.
        let (tx, rx) = pipe(8);
        let mut r = StreamReader::new(rx);
        drop(tx);
        let e = ready_error(r.poll_read(&mut cx, &mut buf));
        assert_eq!(e, ErrorKind::ConnectionAborted);
    }

    #[test]
    fn poll_write_is_pending_when_full_and_wakes_on_room() {
        let (tx, rx) = pipe(4);
        let mut w = StreamWriter::new(tx);
        let (wakes, waker) = wake_counter();
        let mut cx = Context::from_waker(&waker);
        assert!(matches!(
            w.poll_write(&mut cx, b"abcdef"),
            Poll::Ready(Ok(4))
        ));
        assert!(w.poll_write(&mut cx, b"ef").is_pending());
        let reader = thread::spawn(move || {
            assert_eq!(rx.try_read(2), Read::Bytes(b"ab".to_vec()));
            rx
        });
        let rx = reader.join().unwrap();
        assert_eq!(woken(&wakes), 1);
        assert!(matches!(w.poll_write(&mut cx, b"efg"), Poll::Ready(Ok(2))));
        assert!(w.poll_write(&mut cx, b"g").is_pending());
        drop(rx);
        assert_eq!(woken(&wakes), 2);
        let e = ready_error(w.poll_write(&mut cx, b"g"));
        assert_eq!(e, ErrorKind::BrokenPipe);
    }

    #[test]
    fn poll_wait_wakes_at_the_end() {
        let rig = rig_of(|| Prog::Cat);
        let mut p = spawned(&rig.machine, &Command::new("cat"));
        let (wakes, waker) = wake_counter();
        let mut cx = Context::from_waker(&waker);
        assert!(p.poll_wait(&mut cx).is_pending());
        // Unlike `wait`, a poll leaves stdin open: cat runs on.
        thread::sleep(50 * MS);
        assert!(p.poll_wait(&mut cx).is_pending());
        assert_eq!(woken(&wakes), 0);
        drop(p.stdin.take());
        eventually("the wake at the end", SEC, || woken(&wakes) == 1);
        assert_eq!(p.poll_wait(&mut cx), Poll::Ready(Ok(End::Exited(0))));
        assert_eq!(woken(&wakes), 1);
    }

    /// A stream to the fake guest's TCP port 7000.
    fn connected(rig: &ApiRig) -> GuestStream {
        let s = rig.machine.connect(7000, &ConnectOptions::default());
        s.expect("connected")
    }

    #[test]
    fn a_guest_stream_echoes_1_mib_under_credit() {
        let rig = rig_of(|| Prog::Tcp(b"hi\n".to_vec()));
        let s = connected(&rig);
        assert_eq!(s.port(), 7000);
        let data = pattern(1 << 20, 5);
        let mut writer = s.try_clone().expect("a clone");
        let d = data.clone();
        let w = thread::spawn(move || {
            for piece in d.chunks(50_000) {
                writer.write_all(piece).expect("the write");
            }
            writer.shutdown(Shutdown::Write).expect("the half-close");
        });
        let mut got = Vec::new();
        (&s).read_to_end(&mut got).expect("the echo ends with EOF");
        w.join().unwrap();
        assert!(got == [&b"hi\n"[..], &data].concat(), "the echo differs");
        let open = OpenSeen {
            size: PIPES_SIZE,
            options: vec![(O_CONNECT | O_CRITICAL, 7000u16.to_le_bytes().to_vec())],
        };
        assert_eq!(rig.kw.lock().unwrap().opens, [open], "no TERM, no USER");
    }

    #[test]
    fn connect_refuses_port_0_and_maps_a_refused_port() {
        let rig = rig_of(|| Prog::Refuse("ECONNREFUSED: 127.0.0.1:7999".into()));
        let opts = ConnectOptions::default();
        let e = rig.machine.connect(0, &opts).unwrap_err();
        let port0 = "kwtty: TCP port 0 is not an integer from 1 to 65535";
        assert_eq!((e.code, e.message.as_str()), (SessionCode::Range, port0));
        assert_eq!(rig.kw.lock().unwrap().requests, 0);
        let refused = SessionError::new(
            SessionCode::Econnrefused,
            "kwtty: ECONNREFUSED: 127.0.0.1:7999",
        );
        assert_eq!(rig.machine.connect(7999, &opts).unwrap_err(), refused);
    }

    #[test]
    fn connect_options_reach_the_session() {
        let rig = rig_of(|| Prog::Mute);
        let other = ConnectOptions {
            timeout: 300 * MS,
            tty_port: 5555,
            ..ConnectOptions::default()
        };
        let e = rig.machine.connect(80, &other).unwrap_err();
        assert_eq!(e.code, SessionCode::Etimedout);
        assert!(e.message.contains("vsock port 5555 within 300 ms"), "{e}");

        // A cancel: before the call nothing is sent; while opening the call ends ABORTED.
        let token = CancelToken::new();
        let opts = ConnectOptions {
            cancel: Some(token.clone()),
            ..ConnectOptions::default()
        };
        let canceller = cancel_after(&token, 100 * MS);
        let t = Instant::now();
        assert_eq!(code(rig.machine.connect(80, &opts)), SessionCode::Aborted);
        assert!(t.elapsed() < 2 * SEC, "{:?}", t.elapsed());
        canceller.join().unwrap();
        let requests = rig.kw.lock().unwrap().requests;
        assert_eq!(code(rig.machine.connect(80, &opts)), SessionCode::Aborted);
        assert_eq!(rig.kw.lock().unwrap().requests, requests);
    }

    #[test]
    fn a_read_timeout_gives_timed_out() {
        let rig = rig_of(|| Prog::Tcp(Vec::new()));
        let s = connected(&rig);
        s.set_read_timeout(Some(50 * MS)).unwrap();
        let t = Instant::now();
        let e = (&s).read(&mut [0u8; 16]).unwrap_err();
        let took = t.elapsed();
        assert_eq!(e.kind(), ErrorKind::TimedOut);
        assert!(took >= 50 * MS && took < SEC, "{took:?}");
        // As std's: a zero timeout is refused.
        let zero = Some(Duration::ZERO);
        let kind = |r: io::Result<()>| r.unwrap_err().kind();
        assert_eq!(kind(s.set_read_timeout(zero)), ErrorKind::InvalidInput);
        assert_eq!(kind(s.set_write_timeout(zero)), ErrorKind::InvalidInput);

        // Nobody reads the echo: the write side fills and a write times out too.
        s.set_write_timeout(Some(50 * MS)).unwrap();
        let block = vec![b'w'; 65_536];
        let mut taken = 0;
        let e = loop {
            match (&s).write(&block) {
                Ok(n) => taken += n,
                Err(e) => break e,
            }
            assert!(taken < 8 << 20, "{taken} bytes taken");
        };
        assert_eq!(e.kind(), ErrorKind::TimedOut);
    }

    #[test]
    fn a_stream_of_a_machine_that_stopped_is_connection_aborted() {
        let rig = rig_of(|| Prog::Tcp(Vec::new()));
        let s = connected(&rig);
        let (read, took) = thread::scope(|sc| {
            let reader = sc.spawn(|| {
                let r = (&s).read(&mut [0u8; 16]);
                (r.map_err(|e| e.kind()), Instant::now())
            });
            thread::sleep(100 * MS);
            let t = Instant::now();
            rig.stop();
            let (r, at) = reader.join().unwrap();
            (r, at.saturating_duration_since(t))
        });
        assert_eq!(read, Err(ErrorKind::ConnectionAborted));
        assert!(took < SEC, "{took:?}");
        let w = (&s).write(b"x").unwrap_err();
        assert_eq!(w.kind(), ErrorKind::ConnectionAborted);
        let again = rig.machine.connect(7000, &ConnectOptions::default());
        assert_eq!(code(again), SessionCode::Econnaborted);
    }

    #[test]
    fn dropping_the_last_clone_closes_the_stream() {
        // An echo that never half-closes: only the host's close gives SHUTDOWN(3).
        let rig = rig_of(|| Prog::Echo);
        let a = connected(&rig);
        let mut b = a.try_clone().expect("a clone");
        drop(a);
        b.write_all(b"still").unwrap();
        let mut buf = [0u8; 5];
        b.read_exact(&mut buf).unwrap();
        assert_eq!(&buf, b"still", "the fake still echoes");
        assert!(rig.kw.lock().unwrap().closes.is_empty());
        drop(b);
        // An orderly close (SHUTDOWN 3), not a reset.
        let shut_both = (OP_SHUTDOWN, SHUT_RCV | SHUT_SEND);
        eventually("the close", SEC, || {
            rig.kw.lock().unwrap().closes.last() == Some(&shut_both)
        });
        assert!(
            !rig.kw
                .lock()
                .unwrap()
                .closes
                .iter()
                .any(|(op, _)| *op == OP_RST)
        );
        let open = || rig.stats().map(|s| s.open);
        eventually("no connection left", SEC, || open() == Some(0));
    }

    #[test]
    fn a_half_close_wakes_a_write_waiting_on_another_clone() {
        // A guest that reads nothing: the write side fills and stays full.
        let rig = rig_of(|| Prog::Deaf);
        let s = connected(&rig);
        s.set_write_timeout(Some(50 * MS)).unwrap();
        let block = vec![b'w'; 65_536];
        let full = loop {
            if let Err(e) = (&s).write(&block) {
                break e;
            }
        };
        assert_eq!(full.kind(), ErrorKind::TimedOut);
        s.set_write_timeout(None).unwrap();
        let other = s.try_clone().expect("a clone");
        thread::scope(|sc| {
            let waiting = sc.spawn(|| (&other).write(&block).map_err(|e| e.kind()));
            thread::sleep(100 * MS);
            assert!(!waiting.is_finished(), "the write waits for room");
            let t = Instant::now();
            s.shutdown(Shutdown::Write).unwrap();
            assert!(t.elapsed() < 100 * MS, "{:?}", t.elapsed());
            assert_eq!(waiting.join().unwrap(), Err(ErrorKind::BrokenPipe));
        });
        let after = (&s).write(b"x").unwrap_err();
        assert_eq!(after.kind(), ErrorKind::BrokenPipe);
    }

    #[test]
    fn a_read_timeout_holds_while_another_clone_waits_to_read() {
        let rig = rig_of(|| Prog::Echo);
        let s = connected(&rig);
        let other = s.try_clone().expect("a clone");
        thread::scope(|sc| {
            // This read began without a timeout: it waits until the stream ends.
            let waiting = sc.spawn(|| (&other).read(&mut [0u8; 16]).map_err(|e| e.kind()));
            thread::sleep(100 * MS);
            s.set_read_timeout(Some(50 * MS)).unwrap();
            let t = Instant::now();
            let e = (&s).read(&mut [0u8; 16]).unwrap_err();
            let took = t.elapsed();
            assert_eq!(e.kind(), ErrorKind::TimedOut);
            assert!(took >= 50 * MS && took < SEC, "{took:?}");
            assert!(!waiting.is_finished());
            s.shutdown(Shutdown::Read).unwrap();
            assert_eq!(waiting.join().unwrap(), Ok(0));
        });
    }

    #[test]
    fn machine_fetch_reaches_a_guest_port() {
        let wire = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok".to_vec();
        let rig = rig_of(move || Prog::Tcp(wire.clone()));
        let res = rig
            .machine
            .fetch(&FetchRequest::get("http://x:8080/f"))
            .expect("fetched");
        assert_eq!(res.status, 200);
        assert_eq!(res.bytes().expect("the body"), b"ok");
        let open = OpenSeen {
            size: PIPES_SIZE,
            options: vec![(O_CONNECT | O_CRITICAL, 8080u16.to_le_bytes().to_vec())],
        };
        assert_eq!(rig.kw.lock().unwrap().opens, [open]);
        let (m, _done) = without_device();
        let e = m.fetch(&FetchRequest::get("http://x/")).err().unwrap();
        assert_eq!(e.code, FetchCode::Session(SessionCode::Enodev));
    }

    /// A guest server that sends part of a body it promised more of, then waits.
    fn half_a_body() -> Prog {
        Prog::Tcp(b"HTTP/1.1 200 OK\r\nContent-Length: 100000\r\n\r\npart".to_vec())
    }

    /// Reads the body of `res` on a thread until it fails: how it failed and how long after `at`.
    fn read_until_it_fails(
        res: FetchResponse,
        at: &Mutex<Option<Instant>>,
    ) -> (FetchError, Duration) {
        let mut body = res.into_body();
        let mut buf = [0u8; 4096];
        loop {
            match body.read(&mut buf) {
                Ok(0) => panic!("the body ended"),
                Ok(_) => {}
                Err(e) => {
                    let took =
                        Instant::now().saturating_duration_since(at.lock().unwrap().unwrap());
                    let fe = e.get_ref().and_then(|i| i.downcast_ref::<FetchError>());
                    return (fe.cloned().expect("a FetchError"), took);
                }
            }
        }
    }

    #[test]
    fn the_machine_end_or_a_cancel_during_a_body_read_fails_the_read() {
        let at = Mutex::new(None);
        // The machine ends while a read waits.
        let rig = rig_of(half_a_body);
        let res = rig
            .machine
            .fetch(&FetchRequest::get("http://x:8080/"))
            .expect("fetched");
        let (e, took) = thread::scope(|sc| {
            let reader = sc.spawn(|| read_until_it_fails(res, &at));
            thread::sleep(100 * MS);
            *at.lock().unwrap() = Some(Instant::now());
            rig.stop();
            reader.join().unwrap()
        });
        assert_eq!(e.code, FetchCode::Io(ErrorKind::ConnectionAborted), "{e}");
        assert!(took < SEC, "{took:?}");

        // The caller cancels the token of the connect while a read waits.
        let rig = rig_of(half_a_body);
        let token = CancelToken::new();
        let mut req = FetchRequest::get("http://x:8080/");
        req.connect.cancel = Some(token.clone());
        let res = rig.machine.fetch(&req).expect("fetched");
        let (e, took) = thread::scope(|sc| {
            let reader = sc.spawn(|| read_until_it_fails(res, &at));
            thread::sleep(100 * MS);
            *at.lock().unwrap() = Some(Instant::now());
            token.cancel();
            reader.join().unwrap()
        });
        assert_eq!(e.code, FetchCode::Aborted, "{e}");
        assert!(took < SEC, "{took:?}");
        eventually("the connection is gone", SEC, || {
            rig.stats().map(|s| s.open) == Some(0)
        });
    }

    #[test]
    fn connect_without_the_device_is_enodev() {
        let (m, _done) = without_device();
        let e = m.connect(80, &ConnectOptions::default()).unwrap_err();
        assert_eq!(e, no_device("connect"));
    }

    /// A pty of the login shell with `opts` on the rig's fake guest.
    fn pty(rig: &ApiRig, opts: &PtyOptions) -> Pty {
        let p = rig.machine.spawn_pty(&Command::shell(), opts);
        p.expect("the pty opens")
    }

    fn detachable() -> PtyOptions {
        PtyOptions {
            detachable: true,
            ..PtyOptions::default()
        }
    }

    fn size(cols: u16, rows: u16) -> Size {
        Size {
            cols,
            rows,
            xpixel: 0,
            ypixel: 0,
        }
    }

    /// `bytes` to the pty's program.
    fn type_in(p: &mut Pty, bytes: &[u8]) {
        let w = p.writer.as_mut().expect("the writer");
        w.write_all(bytes).expect("the write");
    }

    fn output(p: &mut Pty) -> &mut StreamReader {
        p.reader.as_mut().expect("the reader")
    }

    /// `bytes` to a pty whose program is the fake's cat: its next output is the same bytes.
    fn pty_echoes(p: &mut Pty, bytes: &[u8]) {
        type_in(p, bytes);
        let r = output(p);
        r.set_timeout(Some(5 * SEC));
        let mut got = vec![0; bytes.len()];
        r.read_exact(&mut got).expect("the echo");
        assert_eq!(got, bytes);
    }

    /// Reads `r` until what came holds `want`, for up to `limit`; what came, as text.
    fn read_until(r: &mut StreamReader, want: &str, limit: Duration) -> String {
        let t = Instant::now();
        let mut got = Vec::new();
        let mut buf = [0u8; 4_096];
        loop {
            let text = String::from_utf8_lossy(&got).into_owned();
            if text.contains(want) {
                return text;
            }
            let left = limit.saturating_sub(t.elapsed());
            assert!(!left.is_zero(), "{want} not within {limit:?}: {text:?}");
            r.set_timeout(Some(left));
            match r.read(&mut buf) {
                Ok(0) => panic!("the output ended before {want}: {text:?}"),
                Ok(n) => got.extend_from_slice(&buf[..n]),
                Err(e) => panic!("{want}: {e}: {text:?}"),
            }
        }
    }

    #[test]
    fn spawn_pty_sends_term_and_the_size_and_gives_pid_and_pts() {
        let rig = rig_of(|| Prog::Sleep);
        let big = Size {
            xpixel: 800,
            ypixel: 600,
            ..size(100, 30)
        };
        let a = pty(
            &rig,
            &PtyOptions {
                size: big,
                ..PtyOptions::default()
            },
        );
        let vt100 = PtyOptions {
            term: Some("vt100".into()),
            ..PtyOptions::default()
        };
        let cmd = Command::new("ls").arg("-l").cwd("/tmp").env("A", "1");
        let b = rig.machine.spawn_pty(&cmd, &vt100).expect("the pty opens");
        // The fake's pids count from 101, its pts from 1.
        assert_eq!((a.pid(), a.pts(), a.size()), (101, 1, big));
        assert_eq!((b.pid(), b.pts(), b.size()), (102, 2, Size::default()));
        assert_eq!((a.session_id(), b.session_id()), (None, None));
        let tlv = |tag: u8, v: &str| (tag, v.as_bytes().to_vec());
        let shell = OpenSeen {
            size: big,
            options: vec![tlv(O_TERM, "xterm-256color"), tlv(O_USER, "")],
        };
        let ls = OpenSeen {
            size: Size::default(),
            options: vec![
                tlv(O_TERM, "vt100"),
                tlv(O_ENV, "A=1"),
                tlv(O_ARG | O_CRITICAL, "ls"),
                tlv(O_ARG | O_CRITICAL, "-l"),
                tlv(O_CWD | O_CRITICAL, "/tmp"),
                tlv(O_USER, ""),
            ],
        };
        assert_eq!(lock(&rig.kw).opens, [shell, ls], "TERM, and no PIPES");
    }

    #[test]
    fn detachable_sends_a_detach_option_with_a_random_id() {
        let rig = rig_of(|| Prog::Sleep);
        let five = PtyOptions {
            detach_timeout: Some(5 * SEC),
            ..detachable()
        };
        let ptys = [
            pty(&rig, &five),
            pty(&rig, &detachable()),
            pty(&rig, &PtyOptions::default()),
        ];
        let kw = lock(&rig.kw);
        let mut ids = Vec::new();
        for (p, (open, ms)) in ptys.iter().zip(kw.opens.iter().zip([5_000u32, 0])) {
            // DETACH, not critical, is the last option: the timeout in ms, then the id.
            let (tag, v) = open.options.last().expect("options");
            assert_eq!(*tag, O_DETACH);
            assert_eq!(v[..4], ms.to_le_bytes());
            let id = std::str::from_utf8(&v[4..]).expect("an id");
            let hex = id.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'));
            assert!(id.len() == 32 && hex, "{id}");
            assert_eq!(p.session_id(), Some(id));
            ids.push(id);
        }
        assert_ne!(ids[0], ids[1]);
        assert_eq!(kw.opens[2].option(O_DETACH), None);
        assert_eq!(ptys[2].session_id(), None);
    }

    #[test]
    fn a_failed_random_source_is_enobufs_with_the_detach_text() {
        let e = no_session_id(io::Error::from_raw_os_error(libc::EIO));
        assert_eq!(e.code, SessionCode::Enobufs);
        let want = "kwtty: no random session id for DETACH:";
        assert!(e.message.starts_with(want), "{e}");
    }

    #[test]
    fn the_loop_lists_live_detachable_sessions() {
        let rig = rig_of(|| Prog::Sleep);
        let p = pty(&rig, &detachable());
        let _plain = pty(&rig, &PtyOptions::default());
        let listed = |size| {
            let id = p.session_id().expect("an id").to_string();
            let (pid, pts) = (p.pid(), p.pts());
            Some(vec![Detachable { id, pid, pts, size }])
        };
        assert_eq!(rig.detachables(), listed(Size::default()));
        let big = size(132, 50);
        assert_eq!(p.resize(big), Ok(()));
        assert_eq!(p.size(), big);
        assert_eq!(rig.detachables(), listed(big));
        p.close();
        assert_eq!(rig.detachables(), Some(vec![]));
    }

    #[test]
    fn resize_and_kill_keep_their_order_with_the_input() {
        let rig = rig_of(|| Prog::Sleep);
        let mut p = pty(&rig, &PtyOptions::default());
        // The writer apart from the Pty: resize and kill still count what it wrote.
        let mut w = p.writer.take().expect("the writer");
        // A guest that takes nothing for now: input past its credit waits in the session.
        rig.pause_guest(SEC);
        let filler = vec![b'f'; 300_000];
        w.write_all(&filler).unwrap();
        w.write_all(b"a").unwrap();
        assert_eq!(p.resize(size(132, 50)), Ok(()));
        w.write_all(b"b").unwrap();
        assert_eq!(p.kill("INT"), Ok(()));
        let int = End::Signaled {
            signal: 2,
            core_dumped: false,
        };
        assert_eq!(p.wait(), Ok(int));
        let (input, others) = places(&lock(&rig.kw).frames);
        assert!(input.len() == 300_002, "{} bytes", input.len());
        assert_eq!(&input[300_000..], b"ab");
        let want = vec![
            (300_001, (T_RESIZE, 0, vec![50, 0, 132, 0, 0, 0, 0, 0])),
            (300_002, (T_SIGNAL, F_CRITICAL, b"INT".to_vec())),
        ];
        assert_eq!(others, want);
        // After the end both are Ok; an unknown name is still refused.
        assert_eq!(p.resize(Size::default()), Ok(()));
        assert_eq!(p.kill("KILL"), Ok(()));
        let e = p.kill("NOPE").unwrap_err();
        let unknown = "kwtty: unknown signal \"NOPE\"";
        assert_eq!((e.code, e.message.as_str()), (SessionCode::Range, unknown));
    }

    #[test]
    fn attach_takes_a_live_session_over_and_the_first_handle_ends_lost() {
        let rig = rig_of(|| Prog::Cat);
        let mut a = pty(&rig, &detachable());
        let id = a.session_id().expect("an id").to_string();
        pty_echoes(&mut a, b"hello\n");
        let b = rig.machine.attach(&id, &AttachOptions::default());
        let mut b = b.expect("attached");
        let same = (a.pid(), a.pts(), Some(id.as_str()));
        assert_eq!((b.pid(), b.pts(), b.session_id()), same);
        assert_eq!(ended_within(&a, SEC), Ok(End::Lost));
        // With replay the session's recent output comes first.
        let r = output(&mut b);
        r.set_timeout(Some(5 * SEC));
        let mut first = [0u8; 6];
        r.read_exact(&mut first).expect("the replay");
        assert_eq!(&first, b"hello\n");
        pty_echoes(&mut b, b"live\n");
        let listed = Detachable {
            id: id.clone(),
            pid: b.pid(),
            pts: b.pts(),
            size: Size::default(),
        };
        assert_eq!(rig.detachables(), Some(vec![listed]));
        // Without it the first output is the program's next.
        let quiet = AttachOptions {
            replay: false,
            ..AttachOptions::default()
        };
        let mut c = rig.machine.attach(&id, &quiet).expect("attached again");
        assert_eq!(ended_within(&b, SEC), Ok(End::Lost));
        pty_echoes(&mut c, b"new\n");
        let attach = |replay: bool| {
            let mut options = vec![(O_ATTACH | O_CRITICAL, id.as_bytes().to_vec())];
            options.extend(replay.then(|| (O_REPLAY, Vec::new())));
            OpenSeen {
                size: Size::default(),
                options,
            }
        };
        assert_eq!(lock(&rig.kw).opens[1..], [attach(true), attach(false)]);
    }

    #[test]
    fn attach_refuses_a_bad_id_and_maps_an_unknown_one() {
        let rig = rig_of(|| Prog::Sleep);
        let long = "x".repeat(65);
        for bad in ["a b", "", long.as_str()] {
            let e = rig
                .machine
                .attach(bad, &AttachOptions::default())
                .unwrap_err();
            let text = format!("kwtty: session id {bad:?} is not 1 to 64 of A-Z a-z 0-9 . _ -");
            assert_eq!((e.code, e.message), (SessionCode::Range, text));
        }
        assert_eq!(lock(&rig.kw).requests, 0);
        let unknown = "0123456789abcdef0123456789abcdef";
        let e = rig.machine.attach(unknown, &AttachOptions::default());
        let text = format!("kwtty: ENOENT: no detachable session {unknown}");
        let enoent = SessionError::new(SessionCode::Enoent, text);
        assert_eq!(e.unwrap_err(), enoent);
    }

    #[test]
    fn closing_a_pty_ends_closed() {
        let rig = rig_of(|| Prog::Sleep);
        let mut p = pty(&rig, &detachable());
        p.close();
        eventually("the end", SEC, || p.try_wait().is_some());
        assert_eq!(p.wait(), Ok(End::Closed));
        assert_eq!(p.try_wait(), Some(Ok(End::Closed)));
        let r = p.reader.as_mut().expect("the reader");
        assert_eq!(r.read(&mut [0u8; 8]).unwrap(), 0);
        eventually("one hangup", SEC, || lock(&rig.kw).hangups == 1);
        // A dropped Pty is hung up too.
        drop(pty(&rig, &PtyOptions::default()));
        eventually("two hangups", SEC, || lock(&rig.kw).hangups == 2);
    }

    #[test]
    fn the_open_timeout_port_and_cancel_reach_a_pty_session() {
        // A kwtty that never answers OPEN: the open timeout ends the call.
        let rig = rig_of(|| Prog::Mute);
        let cmd = Command::shell().open_timeout(300 * MS);
        let e = rig
            .machine
            .spawn_pty(&cmd, &PtyOptions::default())
            .unwrap_err();
        assert_eq!(e.code, SessionCode::Etimedout);
        assert!(e.message.contains("vsock port 1022 within 300 ms"), "{e}");
        // kwtty is not on port 5555: REQUESTs there are refused until the open timeout.
        let other = AttachOptions {
            timeout: 300 * MS,
            tty_port: 5555,
            ..AttachOptions::default()
        };
        let e = rig.machine.attach("id", &other).unwrap_err();
        assert_eq!(e.code, SessionCode::Etimedout);
        assert!(e.message.contains("vsock port 5555 within 300 ms"), "{e}");

        // A cancel while opening ends the call ABORTED; one that came before sends nothing. The
        // default open timeout: a late canceller must not meet the 300 ms one.
        let token = CancelToken::new();
        let canceller = cancel_after(&token, 100 * MS);
        let attach = AttachOptions {
            cancel: Some(token.clone()),
            tty_port: 5555,
            ..AttachOptions::default()
        };
        let t = Instant::now();
        assert_eq!(
            code(rig.machine.attach("id", &attach)),
            SessionCode::Aborted
        );
        assert!(t.elapsed() < 2 * SEC, "{:?}", t.elapsed());
        canceller.join().unwrap();
        let requests = lock(&rig.kw).requests;
        let cmd = Command::shell().cancel(&token);
        let spawn = rig.machine.spawn_pty(&cmd, &PtyOptions::default());
        assert_eq!(code(spawn), SessionCode::Aborted);
        assert_eq!(
            code(rig.machine.attach("id", &attach)),
            SessionCode::Aborted
        );
        assert_eq!(lock(&rig.kw).requests, requests);
    }

    #[test]
    fn a_pty_command_refuses_what_only_exec_takes() {
        let rig = rig_of(|| Prog::Sleep);
        let refused = |cmd: Command, opts: &PtyOptions, text: &str| {
            let e = rig.machine.spawn_pty(&cmd, opts).unwrap_err();
            assert_eq!((e.code, e.message.as_str()), (SessionCode::Range, text));
        };
        let plain = PtyOptions::default();
        let sh = || Command::new("sh");
        let takes_no = |what: &str| format!("kwtty: spawn_pty takes no {what}");
        refused(
            sh().stdin("x"),
            &plain,
            &takes_no("stdin bytes: write them to Pty.writer"),
        );
        refused(
            sh().run_timeout(SEC),
            &plain,
            &takes_no("run timeout: kill the program"),
        );
        refused(
            sh().output_cap(1),
            &plain,
            &takes_no("output cap: Pty.reader streams the output"),
        );
        let discard = takes_no("discard flags: drop Pty.reader to discard the output");
        refused(sh().discard_stdout(), &plain, &discard);
        refused(sh().discard_stderr(), &plain, &discard);
        let long = PtyOptions {
            detach_timeout: Some(Duration::from_millis(1 << 32)),
            ..detachable()
        };
        let over = "kwtty: detach_timeout 4294967.296s is over 2^32 - 1 ms";
        refused(Command::shell(), &long, over);
        let tab = PtyOptions {
            term: Some("a\tb".into()),
            ..PtyOptions::default()
        };
        let term = "kwtty: TERM \"a\\tb\" is not 1 to 64 printable ASCII characters";
        refused(Command::shell(), &tab, term);
        assert_eq!(lock(&rig.kw).requests, 0);
    }

    #[test]
    fn pty_calls_without_the_device_are_enodev() {
        let (m, _done) = without_device();
        let e = m.spawn_pty(&Command::shell(), &PtyOptions::default());
        assert_eq!(e.unwrap_err(), no_device("spawn_pty"));
        let e = m.attach("id", &AttachOptions::default()).unwrap_err();
        assert_eq!(e, no_device("attach"));
    }

    /// A machine on the kernel that `UNKERNEL_TEST_KERNEL` names, with the base initramfs and
    /// the closed device, once kwtty answers; None, with the skip line, without that variable.
    fn real_machine() -> Option<(Machine, TempDir)> {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return None;
        };
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            vsock: Some(Vsock::closed()),
            ..Options::default()
        };
        let (m, _, _) = start(&opts);
        let m = m.expect("the machine starts");
        // The first call waits for the boot and kwtty.
        let up = m.exec(&Command::new("true").open_timeout(60 * SEC));
        assert_eq!(up.map(|o| o.status), Ok(End::Exited(0)), "kwtty answers");
        Some((m, dir))
    }

    fn sh(script: &str) -> Command {
        Command::new("sh").args(["-c", script])
    }

    /// `sh -c script` until it prints `want`, for up to `limit`.
    fn until_it_prints(m: &Machine, script: &str, want: &str, limit: Duration) {
        let t = Instant::now();
        loop {
            let got = m.exec(&sh(script)).expect("the script runs");
            if got.stdout == want.as_bytes() {
                return;
            }
            assert!(t.elapsed() < limit, "{script}: {got:?}");
            thread::sleep(200 * MS);
        }
    }

    #[test]
    fn exec_on_the_real_kernel() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let uname = m.exec(&Command::new("uname").arg("-a")).expect("uname");
        let text = String::from_utf8_lossy(&uname.stdout);
        assert!(text.contains("Linux"), "{uname:?}");
        let want = Output {
            stdout: b"out\n".to_vec(),
            stderr: b"err\n".to_vec(),
            status: End::Exited(3),
        };
        assert_eq!(m.exec(&sh("echo out; echo err >&2; exit 3")), Ok(want));
        let input = pattern(307_200, 3);
        let got = m
            .exec(&Command::new("cat").stdin(input.clone()))
            .expect("cat");
        assert!(got.stdout == input, "cat's output differs");
        assert_eq!(got.status, End::Exited(0));
        let e = m.exec(&Command::new("/no/such/program")).unwrap_err();
        let failed = (e.code, e.stage, e.guest_code.as_deref());
        let want = (SessionCode::Eremote, Some(Stage::Exec), Some("ENOENT"));
        assert_eq!(failed, want, "{e:?}");
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    /// Node's stand-in for an image without the account `user`: 1 MiB with an ext4 superblock
    /// labelled `nouser`; the base initramfs does not mount it, so the guest is the base shell.
    fn nouser_image(dir: &TempDir) -> std::path::PathBuf {
        let mut img = vec![0u8; 1 << 20];
        img[1024 + 0x38..1024 + 0x3a].copy_from_slice(&0xEF53u16.to_le_bytes());
        img[1024 + 0x78..1024 + 0x7e].copy_from_slice(b"nouser");
        let path = dir.0.join("nouser.ext4");
        std::fs::write(&path, img).expect("the image is written");
        path
    }

    #[test]
    fn a_distro_without_the_account_user_warns_once() {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return;
        };
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            vsock: Some(Vsock::closed()),
            distro: crate::machine::Distro::file(nouser_image(&dir)),
            ..Options::default()
        };
        let (m, _, sink) = start(&opts);
        let m = m.expect("the machine starts");
        let id = |c: Command| c.open_timeout(60 * SEC);
        let root = id(Command::new("id").arg("-u").user(User::Name("root".into())));
        assert_eq!(out_of(m.exec(&root)), "0\n");
        let warned = || sink.text().matches(NO_ACCOUNT).count();
        assert_eq!(warned(), 0, "a named user is never checked");
        let mut pty = m
            .spawn_pty(&id(Command::new("id").arg("-u")), &PtyOptions::default())
            .expect("the pty opens");
        let mut got = Vec::new();
        io::Read::read_to_end(pty.reader.as_mut().unwrap(), &mut got).unwrap();
        assert_eq!(String::from_utf8_lossy(&got).trim(), "0");
        assert_eq!(warned(), 1);
        let (a, b) = (m.clone(), m.clone());
        let run =
            move |m: Machine| thread::spawn(move || m.exec(&id(Command::new("id").arg("-u"))));
        let (ta, tb) = (run(a), run(b));
        assert_eq!(out_of(ta.join().unwrap()), "0\n");
        assert_eq!(out_of(tb.join().unwrap()), "0\n");
        assert_eq!(warned(), 1, "{}", sink.text());
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn exec_of_a_program_that_ignores_its_stdin_can_be_cancelled() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let cmd = Command::new("sleep")
            .arg("1000")
            .stdin(vec![b'x'; 1 << 20])
            .run_timeout(SEC);
        let t = Instant::now();
        assert_eq!(code(m.exec(&cmd)), SessionCode::Etimedout);
        assert!(t.elapsed() < 5 * SEC, "{:?}", t.elapsed());
        // The hangup's SIGHUP took the program's process group.
        until_it_prints(&m, "ps | grep -c '[s]leep 1000'", "0\n", 3 * SEC);
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    /// Polls `f` on this thread to its end, parked between wakes; a wake missing for `limit`
    /// fails the test. Also gives the number of polls.
    fn block_on<F: Future>(limit: Duration, f: F) -> (F::Output, usize) {
        struct Unpark(thread::Thread);
        impl Wake for Unpark {
            fn wake(self: Arc<Self>) {
                self.0.unpark();
            }
        }
        let waker = Waker::from(Arc::new(Unpark(thread::current())));
        let mut cx = Context::from_waker(&waker);
        let mut f = pin!(f);
        let deadline = Instant::now() + limit;
        let mut polls = 1;
        loop {
            if let Poll::Ready(v) = f.as_mut().poll(&mut cx) {
                return (v, polls);
            }
            thread::park_timeout(deadline.saturating_duration_since(Instant::now()));
            assert!(Instant::now() < deadline, "no wake within {limit:?}");
            polls += 1;
        }
    }

    /// Reads `r` into `got` until it is empty; Ready at its end.
    fn poll_drain(
        r: &mut StreamReader,
        cx: &mut Context<'_>,
        got: &mut Vec<u8>,
    ) -> Poll<io::Result<()>> {
        let mut buf = [0u8; 4096];
        loop {
            match ready!(r.poll_read(cx, &mut buf))? {
                0 => return Poll::Ready(Ok(())),
                n => got.extend_from_slice(&buf[..n]),
            }
        }
    }

    #[test]
    fn a_process_is_driven_by_polls_alone() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let mut p = m
            .spawn(&sh("echo a; sleep 0.3; echo b >&2; exit 7"))
            .expect("sh starts");
        let (mut so, mut se) = (p.stdout.take().unwrap(), p.stderr.take().unwrap());
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let polled = poll_fn(|cx| {
            let o = poll_drain(&mut so, cx, &mut out);
            let e = poll_drain(&mut se, cx, &mut err);
            match (o, e, p.poll_wait(cx)) {
                (Poll::Ready(o), Poll::Ready(e), Poll::Ready(w)) => Poll::Ready((o, e, w)),
                _ => Poll::Pending,
            }
        });
        let ((o, e, end), polls) = block_on(30 * SEC, polled);
        eprintln!("driven by {polls} polls");
        assert!(o.is_ok() && e.is_ok(), "{o:?} {e:?}");
        assert_eq!(end, Ok(End::Exited(7)));
        assert_eq!((out.as_slice(), err.as_slice()), (&b"a\n"[..], &b"b\n"[..]));
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn connections_past_the_cap_get_rst_on_the_real_kernel() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let (c, w) = oneshot();
        assert!(m.chan().expect("the device").send(Request::Hold(7000, c)));
        let held = w
            .wait(Some(5 * SEC))
            .expect("a result")
            .expect("a listener");
        // stderr counts the guest's connects that timed out (Linux's 2 s) during a guest stall.
        let script = ": > /tmp/e; for i in $(seq 1 70); do sleep 15 | kwbox vsock connect 7000 2>>/tmp/e & done; \
                      sleep 8; grep -c \"Connection reset by peer\" /tmp/e; grep -c \"timed out\" /tmp/e >&2; kill 0";
        for attempt in 1.. {
            eventually("the last run's connections closed", 20 * SEC, || {
                held.load(SeqCst) == 0
            });
            let done = AtomicBool::new(false);
            let (got, most) = thread::scope(|s| {
                let sampler = s.spawn(|| {
                    let mut most = 0;
                    while !done.load(SeqCst) {
                        most = most.max(held.load(SeqCst));
                        thread::sleep(10 * MS);
                    }
                    most
                });
                let got = m.exec(&sh(script));
                done.store(true, SeqCst);
                (got, sampler.join().unwrap())
            });
            let got = got.expect("the script's output");
            // A timed-out connect can take a slot for an instant no sampler sees: run again.
            if got.stderr != b"0\n" && attempt < 3 {
                eprintln!("a guest connect timed out ({:?}); again", got.stderr);
                continue;
            }
            assert_eq!(got.stdout, b"6\n", "{got:?}");
            assert_eq!(most, 64, "the closed limits hold 64 per listener");
            break;
        }
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn a_host_writer_with_a_guest_that_does_not_read_stays_bounded() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let mut p = spawned(&m, &Command::new("sleep").arg("30"));
        let mut stdin = p.stdin.take().expect("stdin");
        stdin.set_timeout(Some(500 * MS));
        let block = vec![b'w'; 65_536];
        let mut taken = 0;
        let e = loop {
            match stdin.write(&block) {
                Ok(n) => taken += n,
                Err(e) => break e,
            }
            assert!(taken < 2 << 20, "{taken} bytes taken");
        };
        assert_eq!(e.kind(), ErrorKind::TimedOut, "{e:?}");
        drop(stdin);
        // The KILL waits behind the input the guest does not read; the hangup ends the program.
        assert_eq!(p.kill("KILL"), Ok(()));
        p.close();
        assert_eq!(p.wait(), Ok(End::Closed));
        until_it_prints(&m, "ps | grep -c '[s]leep 30'", "0\n", 3 * SEC);
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn connect_to_an_echo_server_on_the_real_kernel() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let nc = Command::new("nc")
            .args(["-lk", "-s", "127.0.0.1", "-p", "7000", "-e", "cat"])
            .discard_stdout()
            .discard_stderr();
        let _server = spawned(&m, &nc);
        let opts = ConnectOptions::default();
        // nc listens a moment after it starts.
        let mut refused = 0;
        let s = loop {
            match m.connect(7000, &opts) {
                Err(e) if e.code == SessionCode::Econnrefused && refused < 100 => {
                    refused += 1;
                    thread::sleep(100 * MS);
                }
                other => break other.expect("connected to nc"),
            }
        };
        (&s).write_all(b"hello, guest\n").unwrap();
        s.shutdown(Shutdown::Write).unwrap();
        let mut got = Vec::new();
        (&s).read_to_end(&mut got).expect("the echo ends with EOF");
        assert_eq!(got, b"hello, guest\n");
        let e = m.connect(7999, &opts).unwrap_err();
        assert_eq!(e.code, SessionCode::Econnrefused, "{e:?}");
        assert!(e.message.contains("127.0.0.1:7999"), "{e:?}");
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    /// A client of `addr` with a read timeout of 5 s.
    fn tcp(addr: SocketAddr) -> TcpStream {
        let c = TcpStream::connect(addr).expect("connected");
        c.set_read_timeout(Some(5 * SEC)).unwrap();
        c
    }

    /// `bytes` through `c` to the guest's echo and back.
    fn echoed(c: &mut TcpStream, bytes: &[u8]) {
        c.write_all(bytes).unwrap();
        let mut got = vec![0; bytes.len()];
        c.read_exact(&mut got).expect("the echo");
        assert_eq!(got, bytes);
    }

    #[test]
    fn forward_binds_port_0_and_reports_the_address() {
        let rig = rig_of(|| Prog::Tcp(b"hi".to_vec()));
        let f = rig.machine.forward(local(0), 80).expect("a forward");
        assert_eq!(f.local_addr().ip(), local(0).ip());
        assert!(f.local_addr().port() > 0, "{f:?}");
        let mut c = tcp(f.local_addr());
        let mut hi = [0; 2];
        c.read_exact(&mut hi).expect("the greeting");
        assert_eq!(&hi, b"hi");
        let connect = (O_CONNECT | O_CRITICAL, 80u16.to_le_bytes().to_vec());
        assert_eq!(lock(&rig.kw).opens[0].options, [connect]);
    }

    #[test]
    fn a_dropped_forward_keeps_forwarding_and_close_stops_it() {
        let rig = rig_of(|| Prog::Echo);
        let dropped = rig.machine.forward(local(0), 80).unwrap();
        let kept = dropped.local_addr();
        drop(dropped);
        echoed(&mut tcp(kept), b"a");
        let closed = rig.machine.forward(local(0), 81).unwrap();
        let addr = closed.local_addr();
        let mut open = tcp(addr);
        echoed(&mut open, b"b");
        closed.close();
        eventually("the closed forward refuses", 2 * SEC, || {
            TcpStream::connect(addr).is_err_and(|e| e.kind() == ErrorKind::ConnectionRefused)
        });
        // Its open connection goes on, and the dropped forward still takes new ones.
        echoed(&mut open, b"c");
        echoed(&mut tcp(kept), b"d");
    }

    #[test]
    fn forward_errors_are_io_errors() {
        let rig = rig_of(|| Prog::Echo);
        let m = &rig.machine;
        let kind = |r: io::Result<Forward>| r.expect_err("an error").kind();
        assert_eq!(kind(m.forward(local(0), 0)), ErrorKind::InvalidInput);
        let taken = std::net::TcpListener::bind(local(0)).unwrap();
        let taken = taken.local_addr().unwrap();
        assert_eq!(kind(m.forward(taken, 80)), ErrorKind::AddrInUse);
        let (_done, exit) = oneshot::<Exit>();
        let none = Machine::for_test(Control::new(), None, exit);
        for port in [80, 0] {
            let e = none.forward(local(0), port).unwrap_err();
            assert_eq!(e.raw_os_error(), Some(libc::ENODEV), "{e:?}");
        }
        rig.stop();
        let t = Instant::now();
        assert_eq!(kind(m.forward(local(0), 80)), ErrorKind::ConnectionAborted);
        assert_eq!(kind(m.forward(local(0), 0)), ErrorKind::InvalidInput);
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
    }

    #[test]
    fn a_taken_forward_port_keeps_its_errno() {
        let rig = rig_of(|| Prog::Echo);
        let taken = std::net::TcpListener::bind(local(0)).unwrap();
        let e = rig
            .machine
            .forward(taken.local_addr().unwrap(), 80)
            .unwrap_err();
        assert_eq!(e.kind(), ErrorKind::AddrInUse, "{e:?}");
        assert_eq!(e.raw_os_error(), Some(libc::EADDRINUSE), "{e:?}");
    }

    #[test]
    fn a_forward_reaches_a_guest_server_on_the_real_kernel() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let nc = Command::new("nc")
            .args(["-lk", "-s", "127.0.0.1", "-p", "8080", "-e", "cat"])
            .discard_stdout()
            .discard_stderr();
        let _server = spawned(&m, &nc);
        let f = m.forward(local(0), 8080).expect("a forward");
        let once = || -> io::Result<Vec<u8>> {
            let mut c = tcp(f.local_addr());
            c.write_all(b"hello\n")?;
            let mut got = vec![0; 6];
            c.read_exact(&mut got)?;
            Ok(got)
        };
        // nc listens a moment after it starts: until then the forward resets.
        let t = Instant::now();
        let got = loop {
            match once() {
                Err(_) if t.elapsed() < 10 * SEC => thread::sleep(100 * MS),
                other => break other.expect("the echo within 10 s"),
            }
        };
        assert_eq!(got, b"hello\n");
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn two_ptys_have_their_own_sizes_on_the_real_kernel() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let opts = PtyOptions {
            size: size(100, 30),
            ..PtyOptions::default()
        };
        let a = m.spawn_pty(&Command::shell(), &opts).expect("pty a");
        let vt100 = PtyOptions {
            size: size(120, 40),
            term: Some("vt100".into()),
            ..PtyOptions::default()
        };
        let b = m.spawn_pty(&Command::shell(), &vt100).expect("pty b");
        assert_ne!(a.pts(), b.pts());
        let pids = (a.pid(), b.pid());
        assert!(pids.0 > 1 && pids.1 > 1 && pids.0 != pids.1, "{pids:?}");
        let mut both = [(a, "30 100", "xterm-256color"), (b, "40 120", "vt100")];
        for (p, ..) in &mut both {
            type_in(p, b"tty; stty size; echo $TERM; echo done-$((40+2))\n");
        }
        for (p, stty, term) in &mut both {
            let text = read_until(output(p), "done-42", 30 * SEC);
            let lines: Vec<&str> = text.lines().map(|l| l.trim_end_matches('\r')).collect();
            let tty = format!("/dev/pts/{}", p.pts());
            for want in [tty.as_str(), stty, term] {
                assert!(lines.contains(&want), "{want}: {text:?}");
            }
            type_in(p, b"exit\n");
        }
        for (p, ..) in &both {
            assert_eq!(p.wait(), Ok(End::Exited(0)));
        }
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn attach_on_the_real_kernel() {
        let Some((m, _dir)) = real_machine() else {
            return;
        };
        let mut a = m
            .spawn_pty(&Command::shell(), &detachable())
            .expect("a pty");
        let id = a.session_id().expect("the guest has DETACH").to_string();
        type_in(&mut a, b"echo mark-$((6*7))\n");
        read_until(output(&mut a), "mark-42", 30 * SEC);
        let mut b = m.attach(&id, &AttachOptions::default()).expect("attached");
        assert_eq!((b.pid(), b.pts()), (a.pid(), a.pts()));
        // The replay, before anything is written.
        read_until(output(&mut b), "mark-42", 10 * SEC);
        assert_eq!(ended_within(&a, 10 * SEC), Ok(End::Lost));
        let quiet = AttachOptions {
            replay: false,
            ..AttachOptions::default()
        };
        let mut c = m.attach(&id, &quiet).expect("attached without replay");
        assert_eq!(ended_within(&b, 10 * SEC), Ok(End::Lost));
        type_in(&mut c, b"echo new-$((5*5))\n");
        let text = read_until(output(&mut c), "new-25", 30 * SEC);
        assert!(!text.contains("mark-42"), "{text:?}");
        let unknown = m.attach("0123456789abcdef0123456789abcdef", &quiet);
        assert_eq!(unknown.unwrap_err().code, SessionCode::Enoent);
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    // The mounts, through the rig's fake kwtty (Prog::Kw9p and Prog::Umount).

    use crate::fs::{FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags};
    use crate::memfs::MemFs;
    use crate::mounts::{MountCode, MountError, MountOptions, MountSpec};
    use crate::p9::{T_LOPEN, T_READ, T_WALK};
    use crate::p9test::Enc;
    use std::sync::atomic::AtomicUsize;
    use std::sync::{Condvar, Mutex};

    const KWBOX: &str = "/usr/bin/kwbox";

    /// The arguments of an OPEN, program first.
    fn argv(o: &OpenSeen) -> Vec<String> {
        let args = o.options.iter().filter(|(t, _)| *t == O_ARG | O_CRITICAL);
        args.map(|(_, v)| String::from_utf8_lossy(v).into_owned())
            .collect()
    }

    /// The guest of the mount tests: kwbox mounts at once, umount unmounts, anything else exits 0.
    fn mounting(o: &OpenSeen) -> Prog {
        match argv(o).first().map(String::as_str) {
            Some(KWBOX) => Prog::Kw9p {
                delay: Duration::ZERO,
            },
            Some("umount") => Prog::Umount,
            _ => print(b"", b"", 0, 0),
        }
    }

    fn mount_rig() -> ApiRig {
        ApiRig::new(ChannelLimits::closed(), mounting)
    }

    fn memfs() -> Arc<dyn Fs> {
        Arc::new(MemFs::new())
    }

    fn mounted(m: &Machine, path: &str) -> Mount {
        m.mount(path, memfs(), &MountOptions::default())
            .expect("a mount")
    }

    fn err_of<T: std::fmt::Debug>(r: Result<T, MountError>) -> (MountCode, String) {
        let e = r.expect_err("an error");
        (e.code, e.message)
    }

    fn logged(rig: &ApiRig, line: &str) -> bool {
        lock(&rig.lines).iter().any(|l| l == line)
    }

    #[test]
    fn mount_runs_kw9p_as_root_and_serves_the_export() {
        let rig = mount_rig();
        let m = mounted(&rig.machine, "/m");
        assert!(m.mounted());
        assert_eq!(m.path(), "/m");
        let paths: Vec<String> = rig
            .machine
            .mounts()
            .iter()
            .map(|m| m.path().to_string())
            .collect();
        assert_eq!(paths, ["/m"]);
        assert!(m.stats().requests >= 2, "{:?}", m.stats());
        let ro = MountOptions {
            read_only: true,
            ..MountOptions::default()
        };
        rig.machine.mount("/n", memfs(), &ro).expect("read-only");
        let kw = lock(&rig.kw);
        assert_eq!(argv(&kw.opens[0]), [KWBOX, "9p", "fs1", "/m"]);
        assert_eq!(argv(&kw.opens[1]), [KWBOX, "9p", "fs2", "/n", "ro"]);
        let user = (
            kw.opens[0].option(O_USER),
            kw.opens[0].option(O_PIPES | O_CRITICAL),
        );
        assert_eq!(user, (Some(&b"root"[..]), Some(&b""[..])));
    }

    /// A guest whose kw9p prints `err` and exits 1 for `path`, and mounts the others.
    fn failing_at(path: &'static str, err: &'static str) -> impl FnMut(&OpenSeen) -> Prog {
        move |o| {
            let a = argv(o);
            if a.get(3).map(String::as_str) == Some(path) {
                return print(b"", err.as_bytes(), 1, 1);
            }
            mounting(o)
        }
    }

    #[test]
    fn mount_errors_are_nodes() {
        let enotdir = "kw9p: mount /etc/passwd: Not a directory (errno 20)\n";
        let limits = ChannelLimits {
            mounts: 2,
            ..ChannelLimits::closed()
        };
        let rig = ApiRig::new(limits, failing_at("/etc/passwd", enotdir));
        let m = &rig.machine;
        mounted(m, "/m");
        let busy = (
            MountCode::Ebusy,
            "/m: already mounted by this host".to_string(),
        );
        assert_eq!(
            err_of(m.mount("/m", memfs(), &MountOptions::default())),
            busy
        );
        let e = err_of(m.mount("rel", memfs(), &MountOptions::default()));
        assert_eq!(e.0, MountCode::Einval);
        let enotdir = m.mount("/etc/passwd", memfs(), &MountOptions::default());
        assert_eq!(err_of(enotdir).0, MountCode::Enotdir);
        assert_eq!(m.mounts().len(), 1, "a failed mount is not listed");
        mounted(m, "/n");
        let third = err_of(m.mount("/o", memfs(), &MountOptions::default()));
        assert_eq!(
            third,
            (MountCode::Ebusy, "the limit of 2 mounts is reached".into())
        );
        let (bare, _done) = without_device();
        let text =
            "mount needs the vsock device, which this machine has not (Options.vsock is None)";
        let e = err_of(bare.mount("/m", memfs(), &MountOptions::default()));
        assert_eq!(e, (MountCode::Enodev, text.to_string()));
        rig.stop();
        let e = err_of(rig.machine.mount("/z", memfs(), &MountOptions::default()));
        assert_eq!(e.0, MountCode::Econnaborted);
    }

    #[test]
    fn the_whole_run_deadline_kills_a_mount_that_hangs() {
        let hang = |o: &OpenSeen| match argv(o).first().map(String::as_str) {
            Some(KWBOX) => Prog::Sleep,
            _ => mounting(o),
        };
        let rig = ApiRig::new(ChannelLimits::closed(), hang);
        let opts = MountOptions {
            timeout: Some(300 * MS),
            ..MountOptions::default()
        };
        let t = Instant::now();
        let e = err_of(rig.machine.mount("/m", memfs(), &opts));
        let text = "mount /m: /usr/bin/kwbox did not finish within 300 ms (it was killed)";
        assert_eq!(e, (MountCode::Etimedout, text.to_string()));
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
        eventually("the kill", SEC, || lock(&rig.kw).signals == ["KILL"]);
        assert!(rig.machine.mounts().is_empty(), "the export is gone");
        // The path is free again.
        let again = rig.machine.mount("/m", memfs(), &opts);
        assert_eq!(err_of(again).0, MountCode::Etimedout);
    }

    /// A file system that counts its `close` and whose files can hang in `read`.
    struct Counting {
        inner: MemFs,
        closes: Arc<AtomicUsize>,
        gate: Option<Arc<HungRead>>,
    }

    #[derive(Default)]
    struct HungRead {
        open: Mutex<bool>,
        cv: Condvar,
        entered: AtomicUsize,
    }

    impl HungRead {
        fn wait(&self) {
            self.entered.fetch_add(1, SeqCst);
            let mut open = lock(&self.open);
            while !*open {
                open = self.cv.wait(open).unwrap_or_else(PoisonError::into_inner);
            }
        }

        fn release(&self) {
            *lock(&self.open) = true;
            self.cv.notify_all();
        }
    }

    struct HungFile(Arc<HungRead>);

    impl FsFile for HungFile {
        fn read(&self, _: u64, _: u32) -> Result<Vec<u8>, FsError> {
            self.0.wait();
            Ok(Vec::new())
        }
    }

    impl Fs for Counting {
        fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
            Fs::getattr(&self.inner, path)
        }

        fn readdir(&self, path: &str) -> Result<Vec<FsDirEntry>, FsError> {
            Fs::readdir(&self.inner, path)
        }

        fn open(&self, path: &str, flags: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
            match &self.gate {
                Some(g) => Ok(Box::new(HungFile(g.clone()))),
                None => Fs::open(&self.inner, path, flags),
            }
        }

        fn close(&self) {
            self.closes.fetch_add(1, SeqCst);
        }
    }

    fn counting(gate: Option<Arc<HungRead>>) -> (Arc<dyn Fs>, Arc<AtomicUsize>) {
        let inner = MemFs::new();
        inner.write_file("/f", "x").unwrap();
        let closes = Arc::new(AtomicUsize::new(0));
        let fs = Counting {
            inner,
            closes: closes.clone(),
            gate,
        };
        (Arc::new(fs), closes)
    }

    #[test]
    fn unmount_runs_umount_and_waits_for_the_connection_to_close() {
        let busy = |o: &OpenSeen| match argv(o).as_slice() {
            [u, p] if u == "umount" && p == "/b" => {
                print(b"", b"umount: can't unmount /b: Resource busy\n", 1, 1)
            }
            _ => mounting(o),
        };
        let rig = ApiRig::new(ChannelLimits::closed(), busy);
        let (fs, closes) = counting(None);
        let opts = MountOptions::default();
        let m = rig.machine.mount("/m", fs, &opts).expect("a mount");
        assert_eq!(m.unmount(None), Ok(()));
        assert!(!m.mounted());
        assert!(rig.machine.mounts().is_empty());
        {
            let kw = lock(&rig.kw);
            let seen = &kw.opens[1];
            assert_eq!(argv(seen), ["umount", "/m"]);
            assert_eq!(seen.option(O_USER), Some(&b"root"[..]));
        }
        eventually("the close", SEC, || closes.load(SeqCst) == 1);
        thread::sleep(50 * MS);
        assert_eq!(closes.load(SeqCst), 1, "closed once");
        let b = mounted(&rig.machine, "/b");
        let e = err_of(b.unmount(None));
        assert_eq!(e.0, MountCode::Ebusy);
        assert_eq!(e.1, "unmount /b: umount: can't unmount /b: Resource busy");
        assert!(b.mounted());
        assert_eq!(rig.machine.mounts().len(), 1);
    }

    #[test]
    fn unmount_with_a_hung_backend_call_returns() {
        let rig = mount_rig();
        let gate = Arc::new(HungRead::default());
        let (fs, _) = counting(Some(gate.clone()));
        let m = rig
            .machine
            .mount("/m", fs, &MountOptions::default())
            .expect("a mount");
        // As the guest's kernel does: one request after the other's answer.
        let send = |frame: Vec<u8>, replies: usize| {
            lock(&rig.kw).p9_send("/m", &frame);
            eventually("the answer", 2 * SEC, || {
                lock(&rig.kw).p9_replies("/m").len() >= replies
            });
        };
        send(
            Enc::new().u32(0).u32(1).u16(1).str("f").frame(T_WALK, 10),
            4,
        );
        send(Enc::new().u32(1).u32(0).frame(T_LOPEN, 11), 5);
        lock(&rig.kw).p9_send("/m", &Enc::new().u32(1).u64(0).u32(10).frame(T_READ, 12));
        eventually("the read in the backend", 2 * SEC, || {
            gate.entered.load(SeqCst) == 1
        });
        let t = Instant::now();
        assert_eq!(m.unmount(None), Ok(()));
        assert!(
            t.elapsed() < Duration::from_millis(2_500),
            "{:?}",
            t.elapsed()
        );
        let stuck =
            "[9p] fs1: a backend call has not returned 2 s after its export ended; left running";
        eventually("the stuck-worker line", 4 * SEC, || logged(&rig, stuck));
        gate.release();
    }

    #[test]
    fn a_guest_side_umount_ends_the_handle_and_the_path_can_be_mounted_again() {
        let rig = mount_rig();
        let m = mounted(&rig.machine, "/m");
        lock(&rig.kw).unmount_9p("/m");
        eventually("the handle ends", SEC, || !m.mounted());
        assert!(logged(&rig, "[host] /m was unmounted in the guest"));
        let t = Instant::now();
        assert_eq!(m.unmount(None), Ok(()));
        assert!(t.elapsed() < 500 * MS, "{:?}", t.elapsed());
        assert_eq!(lock(&rig.kw).opens.len(), 1, "no umount ran");
        let again = mounted(&rig.machine, "/m");
        assert!(again.mounted());
        assert_eq!(rig.machine.mounts().len(), 1);
    }

    fn boot_spec(path: &str) -> MountSpec {
        MountSpec {
            path: path.into(),
            fs: memfs(),
            opts: MountOptions::default(),
        }
    }

    #[test]
    fn calls_wait_for_boot_mounts() {
        let slow = |o: &OpenSeen| match argv(o).first().map(String::as_str) {
            Some(KWBOX) => Prog::Kw9p { delay: 300 * MS },
            _ => print(b"", b"", 0, 0),
        };
        let rig = ApiRig::with_boot(ChannelLimits::closed(), vec![boot_spec("/a")], slow);
        let t = Instant::now();
        let m = rig.machine.clone();
        let exec = thread::spawn(move || (m.exec(&Command::new("true")), t.elapsed()));
        eventually("the mount's OPEN", SEC, || lock(&rig.kw).opens.len() == 1);
        let unknown = "0123456789abcdef0123456789abcdef";
        let e = rig.machine.attach(unknown, &AttachOptions::default());
        assert_eq!(e.unwrap_err().code, SessionCode::Enoent);
        assert!(
            t.elapsed() < 250 * MS,
            "the attach was held: {:?}",
            t.elapsed()
        );
        assert!(
            !rig.machine.mounts()[0].mounted(),
            "the mount is still running"
        );
        let (got, took) = exec.join().unwrap();
        assert_eq!(got.map(|o| o.status), Ok(End::Exited(0)));
        assert!(took >= 250 * MS, "the exec did not wait: {took:?}");
        let kw = lock(&rig.kw);
        let first: Vec<String> = kw.opens.iter().map(|o| argv(o).concat()).collect();
        assert!(first[0].contains("kwbox"), "{first:?}");
        assert!(
            kw.opens[1].option(O_ATTACH | O_CRITICAL).is_some(),
            "{first:?}"
        );
        assert_eq!(argv(&kw.opens[2]), ["true"]);
        assert!(rig.machine.mounts()[0].mounted());
    }

    #[test]
    fn a_failed_boot_mount_fails_the_calls_that_waited_and_later_ones_run() {
        let enotdir = "kw9p: mount /etc/passwd: Not a directory (errno 20)\n";
        let pick = move |o: &OpenSeen| match argv(o).as_slice() {
            [k, _, _, p, ..] if k == KWBOX && p == "/good" => Prog::Kw9p { delay: 400 * MS },
            [k, _, _, p, ..] if k == KWBOX && p == "/etc/passwd" => {
                print(b"", enotdir.as_bytes(), 1, 1)
            }
            _ => print(b"", b"", 0, 0),
        };
        let boot = vec![boot_spec("/etc/passwd"), boot_spec("/good")];
        let rig = ApiRig::with_boot(ChannelLimits::closed(), boot, pick);
        let f = rig.machine.forward(local(0), 80).expect("a forward");
        let mut c = tcp(f.local_addr());
        let m = rig.machine.clone();
        let waited = thread::spawn(move || m.exec(&Command::new("true")));
        let e = waited
            .join()
            .unwrap()
            .expect_err("the call that waited fails");
        assert_eq!(e.code, SessionCode::Mount(MountCode::Enotdir));
        assert_eq!(e.code.name(), "ENOTDIR");
        assert!(e.message.starts_with("mount /etc/passwd: "), "{e:?}");
        let log = lock(&rig.lines).clone();
        assert!(
            log.iter()
                .any(|l| l.starts_with("[host] mount /etc/passwd: ")),
            "{log:?}"
        );
        let ok = rig.machine.exec(&Command::new("true"));
        assert_eq!(
            ok.map(|o| o.status),
            Ok(End::Exited(0)),
            "a later call runs"
        );
        let mut buf = [0u8; 1];
        let r = c.read(&mut buf);
        assert!(
            matches!(&r, Err(e) if e.kind() == ErrorKind::ConnectionReset),
            "{r:?}"
        );
        let want = "[host] forward to guest port 80: mount /etc/passwd: ";
        eventually("the forward's line", SEC, || {
            lock(&rig.lines).iter().any(|l| l.starts_with(want))
        });
    }

    #[test]
    fn boot_mount_paths_are_normalized_before_the_duplicate_check() {
        let pick = |o: &OpenSeen| match argv(o).first().map(String::as_str) {
            Some(KWBOX) => Prog::Kw9p { delay: MS },
            _ => print(b"", b"", 0, 0),
        };
        let boot = vec![boot_spec("/m/"), boot_spec("/m")];
        let rig = ApiRig::with_boot(ChannelLimits::closed(), boot, pick);
        let e = rig
            .machine
            .exec(&Command::new("true"))
            .expect_err("the gate's failure");
        let busy = "/m: already mounted by this host";
        assert_eq!(
            (e.code, e.message.as_str()),
            (SessionCode::Mount(MountCode::Ebusy), busy)
        );
        let paths: Vec<String> = rig
            .machine
            .mounts()
            .iter()
            .map(|m| m.path().to_string())
            .collect();
        assert_eq!(paths, ["/m"]);
        let kw = lock(&rig.kw);
        let mounts = kw
            .opens
            .iter()
            .filter(|o| argv(o).first().map(String::as_str) == Some(KWBOX));
        assert_eq!(mounts.count(), 1, "one kw9p");
    }

    #[test]
    fn a_stop_during_the_gate_ends_the_waiting_calls() {
        let mute = |o: &OpenSeen| match argv(o).first().map(String::as_str) {
            Some(KWBOX) => Prog::Mute,
            _ => print(b"", b"", 0, 0),
        };
        let rig = ApiRig::with_boot(ChannelLimits::closed(), vec![boot_spec("/a")], mute);
        let m = rig.machine.clone();
        let exec = thread::spawn(move || m.exec(&Command::new("true")));
        eventually("the call waits", SEC, || rig.gated() == Some(1));
        let t = Instant::now();
        rig.stop();
        let e = exec.join().unwrap().expect_err("an error");
        assert_eq!(e.code, SessionCode::Econnaborted);
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
    }

    #[test]
    fn a_cancel_reaches_a_call_at_the_gate() {
        let mute = |o: &OpenSeen| match argv(o).first().map(String::as_str) {
            Some(KWBOX) => Prog::Mute,
            _ => print(b"", b"", 0, 0),
        };
        let rig = ApiRig::with_boot(ChannelLimits::closed(), vec![boot_spec("/a")], mute);
        let token = CancelToken::new();
        let (m, t2) = (rig.machine.clone(), token.clone());
        let exec = thread::spawn(move || m.exec(&Command::new("true").cancel(&t2)));
        eventually("the call waits", SEC, || rig.gated() == Some(1));
        let t = Instant::now();
        token.cancel();
        let e = exec.join().unwrap().expect_err("an error");
        assert_eq!(e.code, SessionCode::Aborted);
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
        assert_eq!(rig.gated(), Some(0));
    }

    #[test]
    fn unmounting_a_boot_mount_that_is_still_mounting_opens_the_gate() {
        let mute = |o: &OpenSeen| match argv(o).first().map(String::as_str) {
            Some(KWBOX) => Prog::Mute,
            _ => print(b"", b"", 0, 0),
        };
        let rig = ApiRig::with_boot(ChannelLimits::closed(), vec![boot_spec("/a")], mute);
        let m = rig.machine.clone();
        let exec = thread::spawn(move || m.exec(&Command::new("true")));
        eventually("the call waits", SEC, || rig.gated() == Some(1));
        let mounting = rig.machine.mounts().remove(0);
        assert!(!mounting.mounted());
        assert_eq!(mounting.unmount(None), Ok(()));
        let got = exec.join().unwrap().expect("the call runs");
        assert_eq!(got.status, End::Exited(0));
        assert!(rig.machine.mounts().is_empty());
    }

    // The shm API, on a Machine without a kernel: a ShmShared served by FakeKwshm.
    use crate::fs::Errno;
    use crate::shm::{Shm, ShmClose, ShmCode, ShmError, ShmInfo, ShmOrigin};
    use crate::shmtest::FakeKwshm;
    use crate::vsocktest::{Rng, kept_log, local};

    struct ShmRig {
        m: Machine,
        sh: Arc<ShmShared>,
        fake: Option<FakeKwshm>,
        _exit: crate::stream::Completer<Exit>,
    }

    fn shm_rig_with(driver: bool, fake: bool) -> ShmRig {
        let ctl = Control::new();
        let cfg = Shm {
            requests: 64,
            timeout: Duration::from_secs(10),
            clock_hook: true,
        };
        let sh = ShmShared::new(&cfg, driver, ctl.clone(), kept_log().0);
        let fake = fake.then(|| FakeKwshm::start(sh.clone()));
        let (c, w) = oneshot();
        ShmRig {
            m: Machine::with_shm(ctl, Some(sh.clone()), w),
            sh,
            fake,
            _exit: c,
        }
    }

    fn shm_rig() -> ShmRig {
        shm_rig_with(true, true)
    }

    impl ShmRig {
        fn fake(&self) -> &FakeKwshm {
            self.fake.as_ref().unwrap()
        }
    }

    fn content(len: usize, seed: u64) -> Vec<u8> {
        let mut rng = Rng::new(seed);
        (0..len).map(|_| rng.next() as u8).collect()
    }

    fn is<T: std::fmt::Debug>(r: Result<T, ShmError>, errno: Errno, text: &str) {
        let e = r.expect_err("the call fails");
        assert_eq!(e.code, ShmCode::Errno(errno), "{e}");
        assert_eq!(e.message, text);
    }

    const MIB: usize = 1 << 20;

    #[test]
    fn open_by_name_reads_and_writes_across_pages() {
        let rig = shm_rig();
        let big = content(MIB, 0x5f3);
        rig.fake().put("big", &big);
        let f = rig.m.shm_open("big").unwrap();
        let info = f.info();
        assert_eq!(
            info,
            ShmInfo {
                id: info.id,
                name: Some("big".into()),
                origin: ShmOrigin::Host,
                size: MIB as u64,
                pages: 256,
                writable: true,
                generation: 1,
            }
        );
        assert_eq!(f.read_all().unwrap(), big);
        assert_eq!(f.read(4_095, 10_000).unwrap(), big[4_095..14_095]);
        let data = content(300_001, 7);
        f.write(65_536 + 123, &data).unwrap();
        let now = rig.fake().content("big");
        assert_eq!(now[65_536 + 123..65_536 + 123 + 300_001], data[..]);
        assert_eq!(now[..65_536 + 123], big[..65_536 + 123]);
        let size = MIB as u64;
        let e = f.write(size - 10, &[0; 11]).unwrap_err();
        assert_eq!(e.code, ShmCode::Errno(Errno::Einval));
        let e = f.read(size, 1).unwrap_err();
        assert_eq!(e.code, ShmCode::Errno(Errno::Einval));
        assert_eq!(
            e.message,
            format!(
                "read: {size}+1 is outside export {} ({size} bytes)",
                info.id
            )
        );
    }

    #[test]
    fn create_makes_zeros_and_refuses_an_existing_name() {
        let rig = shm_rig();
        let f = rig.m.shm_create("fromhost", 300_100, 0o600).unwrap();
        assert_eq!(f.info().size, 300_100);
        assert_eq!(f.read_all().unwrap(), vec![0; 300_100]);
        let data = content(300_100, 9);
        f.write(0, &data).unwrap();
        assert_eq!(rig.fake().content("fromhost"), data);
        let e = rig.m.shm_create("fromhost", 10, 0o600).unwrap_err();
        assert_eq!(e.code, ShmCode::Errno(Errno::Eexist));
        let e = rig.m.shm_create("huge", 1 << 53, 0o600).unwrap_err();
        assert_eq!(
            (e.code, e.message.as_str()),
            (
                ShmCode::Errno(Errno::Einval),
                "create: bad size 9007199254740992"
            )
        );
    }

    #[test]
    fn open_id_sees_a_guest_export_and_its_release() {
        let rig = shm_rig();
        let id = rig.fake().guest_export(b"from the guest", true);
        let a = rig.m.shm_open_id(id).unwrap();
        let info = a.info();
        assert_eq!(
            (info.origin, info.name, info.size),
            (ShmOrigin::Guest, None, 14)
        );
        assert_eq!(a.read_all().unwrap(), b"from the guest");
        let b = rig.m.shm_open_id(id).unwrap();
        b.close().unwrap();
        assert_eq!(b.closed(), Some(ShmClose::Closed));
        assert_eq!(a.read(0, 4).unwrap(), b"from");
        rig.fake().guest_release(id);
        assert_eq!(
            a.wait_closed(Some(Duration::from_secs(1))),
            Some(ShmClose::Released)
        );
        is(
            a.read(0, 1),
            Errno::Ebadf,
            "read: the handle is closed (released)",
        );
        is(
            rig.m.shm_open_id(id),
            Errno::Enoent,
            &format!("openId: no export {id}"),
        );
    }

    #[test]
    fn a_read_only_guest_export_refuses_writes() {
        let rig = shm_rig();
        let id = rig.fake().guest_export(b"read me", false);
        let f = rig.m.shm_open_id(id).unwrap();
        assert!(!f.info().writable);
        is(
            f.write(0, b"x"),
            Errno::Eacces,
            &format!("write: export {id} is read-only for the host"),
        );
        assert_eq!(f.read_all().unwrap(), b"read me");
    }

    #[test]
    fn stale_and_refresh_follow_the_generation() {
        let rig = shm_rig();
        rig.fake().put("big", &content(MIB, 3));
        let f = rig.m.shm_open("big").unwrap();
        assert!(!f.is_stale().unwrap());
        rig.fake().put("small", &content(MIB, 4));
        let g = rig.m.shm_open("small").unwrap();
        rig.fake().truncate("small", 600_000);
        assert!(g.is_stale().unwrap());
        assert_eq!(g.info().size, MIB as u64);
        assert!(g.refresh(false).unwrap());
        let info = g.info();
        assert_eq!((info.generation, info.size), (2, 600_000));
        assert!(g.refresh(true).unwrap());
        assert_eq!(g.info().generation, 3);
        assert!(!g.is_stale().unwrap());
    }

    #[test]
    fn refused_names() {
        let rig = shm_rig();
        for bad in ["../x", "", "dir/x"] {
            let e = rig.m.shm_open(bad).unwrap_err();
            assert_eq!(e.code, ShmCode::Errno(Errno::Einval), "{bad:?}: {e}");
        }
        let e = rig.m.shm_open("dir").unwrap_err();
        assert_eq!(e.code, ShmCode::Errno(Errno::Eisdir));
        let long = "x".repeat(256);
        is(
            rig.m.shm_open(&long),
            Errno::Enametoolong,
            &format!("open {long:?}: name longer than 255 bytes"),
        );
        is(
            rig.m.shm_open("a\0b"),
            Errno::Einval,
            "open \"a\\0b\": name contains NUL",
        );
        is(
            rig.m.shm_open_id(987_654),
            Errno::Enoent,
            "openId: no export 987654",
        );
    }

    #[test]
    fn closing_a_host_export_releases_its_other_handles() {
        let rig = shm_rig();
        rig.fake().put("big", &content(MIB, 5));
        let a = rig.m.shm_open("big").unwrap();
        let b = rig.m.shm_open("big").unwrap();
        assert_ne!(a.info().id, b.info().id);
        let a2 = rig.m.shm_open_id(a.info().id).unwrap();
        a.close().unwrap();
        assert_eq!(a.closed(), Some(ShmClose::Closed));
        assert_eq!(
            a2.wait_closed(Some(Duration::from_secs(1))),
            Some(ShmClose::Released)
        );
        assert_eq!(b.closed(), None);
        assert_eq!(b.read(0, 4).unwrap().len(), 4);
        a.close().unwrap();
        is(
            a.write(0, b"x"),
            Errno::Ebadf,
            "write: the handle is closed (closed)",
        );
    }

    #[test]
    fn stats_count_handles_reads_and_writes() {
        let rig = shm_rig();
        assert_eq!(rig.m.shm_stats(), ShmStats::default());
        rig.fake().put("big", &content(20_000, 6));
        let a = rig.m.shm_open("big").unwrap();
        let b = rig.m.shm_open("big").unwrap();
        a.read(0, 100).unwrap();
        a.read_all().unwrap();
        b.write(5, b"abc").unwrap();
        assert!(a.read(20_000, 1).is_err());
        assert_eq!(
            rig.m.shm_stats(),
            ShmStats {
                open: 2,
                reads: 2,
                bytes_read: 20_100,
                writes: 1,
                bytes_written: 3,
            }
        );
        a.close().unwrap();
        assert_eq!(rig.m.shm_stats().open, 1);
        drop(b);
        assert_eq!(rig.m.shm_stats().open, 0);
    }

    #[test]
    fn without_the_driver_open_is_enodev_and_open_id_enoent() {
        let rig = shm_rig_with(false, false);
        is(
            rig.m.shm_open("x"),
            Errno::Enodev,
            "open \"x\": the kernel has no kwshm",
        );
        is(
            rig.m.shm_create("x", 1, 0o600),
            Errno::Enodev,
            "create \"x\": the kernel has no kwshm",
        );
        is(rig.m.shm_open_id(3), Errno::Enoent, "openId: no export 3");
    }

    /// Node's `#infoOr(id, "create")`: a create names itself when the kernel's id has no export.
    #[test]
    fn a_create_answered_with_an_unknown_export_names_create() {
        use crate::{mem::GuestMem, shm::ShmDevice};
        let rig = shm_rig_with(true, false);
        let mut dev = ShmDevice::new(Some(rig.sh.clone()), true);
        let mut mem = vec![0u8; 4096];
        let m = rig.m.clone();
        let h = thread::spawn(move || m.shm_create("c", 10, 0o600));
        let t = Instant::now();
        while !h.is_finished() {
            if dev.request(&mut GuestMem::new(&mut mem), 0, 280) == 280 {
                let tag = u32::from_le_bytes(mem[4..8].try_into().unwrap());
                dev.reply(tag as i32, 77);
            }
            assert!(t.elapsed() < 10 * SEC, "no answer");
            thread::sleep(MS);
        }
        is(h.join().unwrap(), Errno::Enoent, "create: no export 77");
    }

    #[test]
    fn the_machine_end_ends_every_handle_with_exit_and_later_calls_econnaborted() {
        let rig = shm_rig();
        rig.fake().put("big", &content(8_192, 8));
        let a = rig.m.shm_open("big").unwrap();
        let b = rig.m.shm_open("big").unwrap();
        rig.sh.close();
        for h in [&a, &b] {
            assert_eq!(
                h.wait_closed(Some(Duration::from_secs(1))),
                Some(ShmClose::Exit)
            );
        }
        is(
            a.read(0, 1),
            Errno::Ebadf,
            "read: the handle is closed (exit)",
        );
        is(
            rig.m.shm_open("big"),
            Errno::Econnaborted,
            "the kernel exited",
        );
        is(
            rig.m.shm_open_id(1),
            Errno::Econnaborted,
            "the kernel exited",
        );
        a.close().unwrap();
        assert_eq!(a.closed(), Some(ShmClose::Exit));
        assert_eq!(rig.m.shm_stats().open, 0);
    }

    #[test]
    fn without_the_shm_device_every_call_is_enodev() {
        let ctl = Control::new();
        let (_c, w) = oneshot();
        let m = Machine::with_shm(ctl, None, w);
        let tail = "needs the kwshm device, which this machine has not (Options.shm is None)";
        is(
            m.shm_open("x"),
            Errno::Enodev,
            &format!("open \"x\" {tail}"),
        );
        is(
            m.shm_create("x", 1, 0o600),
            Errno::Enodev,
            &format!("create \"x\" {tail}"),
        );
        is(m.shm_open_id(1), Errno::Enodev, &format!("openId {tail}"));
        assert_eq!(m.shm_stats(), ShmStats::default());
    }

    #[test]
    fn a_dropped_host_handle_closes_its_export() {
        let rig = shm_rig();
        rig.fake().put("big", &content(8_192, 10));
        let f = rig.m.shm_open("big").unwrap();
        let id = f.info().id;
        drop(f);
        let t = Instant::now();
        while !rig.fake().seen().contains(&(5, id)) {
            assert!(t.elapsed() < Duration::from_secs(1), "no CLOSE for {id}");
            thread::sleep(Duration::from_millis(1));
        }
        assert_eq!(rig.m.shm_stats().open, 0);
        is(
            rig.m.shm_open_id(id),
            Errno::Enoent,
            &format!("openId: no export {id}"),
        );
    }

    /// The guest's rig, locked.
    fn guest(rig: &ApiRig) -> std::sync::MutexGuard<'_, crate::ttytest::FakeKwtty> {
        rig.kw
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// `n` bytes of xorshift output from the seed `0x4a11`.
    fn xorshift_bytes(n: usize) -> Vec<u8> {
        let mut rng = crate::vsocktest::Rng::new(0x4a11);
        let mut v = Vec::with_capacity(n);
        while v.len() < n {
            v.extend_from_slice(&rng.next().to_le_bytes());
        }
        v.truncate(n);
        v
    }

    fn sha(b: &[u8]) -> Vec<u8> {
        use sha2::Digest;
        sha2::Sha256::digest(b).to_vec()
    }

    const MIB4: usize = 4 << 20;
    const LONG: Duration = Duration::from_secs(20);

    /// The guest sends 4 MiB to a host listener and half-closes; the host echoes it and half-closes.
    fn guest_to_host_listener(rig: &ApiRig) {
        let m = &rig.machine;
        let l = m.vsock_listen(5000).expect("a listener");
        assert_eq!(l.port(), 5000);
        assert_eq!(
            m.vsock_listen(5000).expect_err("taken").code,
            VsockCode::Eaddrinuse
        );
        let data = xorshift_bytes(MIB4);
        let end = guest(rig).dial(5000);
        end.write(&data);
        end.shutdown_write();
        let s = l
            .accept_timeout(LONG)
            .expect("no error")
            .expect("a connection");
        assert_eq!(s.local_port(), 5000);
        assert!(s.peer_port() > 0);
        let mut got = Vec::new();
        (&s).read_to_end(&mut got).expect("the guest's bytes");
        assert_eq!(sha(&got), sha(&data));
        (&s).write_all(&got).expect("the echo");
        s.shutdown(Shutdown::Write).unwrap();
        let back = end.read_to_end(LONG).expect("the echo reaches the guest");
        assert_eq!(sha(&back), sha(&data));
        assert_eq!(s.wait_closed(Some(LONG)), Some(VsockClose::Closed));
    }

    /// The host connects to a guest listener, which speaks first and half-closes.
    fn host_to_guest_listener(rig: &ApiRig) {
        let m = &rig.machine;
        guest(rig).listen_guest(5001);
        let s = m.vsock_connect(5001, None).expect("connected");
        assert!(s.local_port() >= 49_152);
        assert_eq!(s.peer_port(), 5001);
        let end = guest(rig).accepted_guest(5001).expect("the guest accepted");
        end.write(b"reply-42\n");
        end.shutdown_write();
        let data = xorshift_bytes(MIB4);
        for chunk in data.chunks(100_000) {
            (&s).write_all(chunk).expect("a write");
        }
        s.shutdown(Shutdown::Write).unwrap();
        let mut got = Vec::new();
        (&s).read_to_end(&mut got).expect("the guest's bytes");
        assert_eq!(got, b"reply-42\n");
        let sent = end.read_to_end(LONG).expect("the guest got the bytes");
        assert_eq!(sha(&sent), sha(&data));
        assert_eq!(s.wait_closed(Some(LONG)), Some(VsockClose::Closed));
    }

    /// Refusals both ways, and a reset by the host.
    fn refused_and_reset(rig: &ApiRig) {
        let m = &rig.machine;
        let e = m.vsock_connect(5999, Some(5 * SEC)).expect_err("refused");
        assert_eq!(e.code, VsockCode::Econnrefused);
        let end = guest(rig).dial(5002);
        eventually("the dial is refused", LONG, || {
            end.state() == GuestEndState::Refused
        });
        let l = m.vsock_listen(5003).expect("a listener");
        let end = guest(rig).dial(5003);
        end.write(b"hello");
        let s = l
            .accept_timeout(LONG)
            .expect("no error")
            .expect("a connection");
        let mut b = [0; 16];
        assert!((&s).read(&mut b).expect("a chunk") > 0);
        s.reset();
        eventually("the guest sees the RST", LONG, || {
            end.state() == GuestEndState::Reset
        });
        assert_eq!(s.wait_closed(Some(LONG)), Some(VsockClose::Reset));
        assert_eq!(
            (&s).read(&mut b).unwrap_err().kind(),
            ErrorKind::ConnectionReset
        );
        assert_eq!(
            (&s).write(b"x").unwrap_err().kind(),
            ErrorKind::ConnectionReset
        );
    }

    fn mute_rig() -> ApiRig {
        rig_of(|| Prog::Mute)
    }

    #[test]
    fn guest_to_a_host_listener_both_ways_with_a_half_close() {
        guest_to_host_listener(&mute_rig());
    }

    #[test]
    fn host_to_a_guest_listener_after_the_guests_half_close() {
        host_to_guest_listener(&mute_rig());
    }

    #[test]
    fn refused_both_ways_and_a_reset_by_the_host() {
        refused_and_reset(&mute_rig());
    }

    #[test]
    fn a_reset_by_the_guest_fails_the_host_stream() {
        let rig = mute_rig();
        let l = rig.machine.vsock_listen(5009).expect("a listener");
        let end = guest(&rig).dial(5009);
        end.write(b"abc");
        let s = l
            .accept_timeout(LONG)
            .expect("no error")
            .expect("a connection");
        let mut b = [0; 3];
        s.set_read_timeout(Some(LONG)).unwrap();
        (&s).read_exact(&mut b).expect("the bytes");
        end.reset();
        assert_eq!(s.wait_closed(Some(LONG)), Some(VsockClose::Reset));
        assert_eq!(
            (&s).read(&mut b).unwrap_err().kind(),
            ErrorKind::ConnectionReset
        );
        assert!((&s).write(b"x").is_err());
    }

    #[test]
    fn a_write_after_the_guest_shut_its_reading_side_has_nodes_text() {
        let rig = mute_rig();
        let l = rig.machine.vsock_listen(5010).expect("a listener");
        let end = guest(&rig).dial(5010);
        end.shutdown_read();
        let s = l
            .accept_timeout(LONG)
            .expect("no error")
            .expect("a connection");
        eventually("a write fails", LONG, || (&s).write(b"x").is_err());
        let e = (&s).write(b"x").unwrap_err();
        assert_eq!(e.kind(), ErrorKind::BrokenPipe, "{e:?}");
        assert_eq!(
            e.to_string(),
            "vsock: the guest shut down its receiving side"
        );
    }

    #[test]
    fn stats_have_nodes_fields() {
        let rig = mute_rig();
        assert_eq!(rig.machine.guest_cid(), 3);
        guest_to_host_listener(&rig);
        host_to_guest_listener(&rig);
        refused_and_reset(&rig);
        // The last connection's release comes after its reset; the counts settle.
        eventually("no connection is open", LONG, || {
            rig.machine.vsock_stats().is_ok_and(|s| s.open == 0)
        });
        let s = rig.machine.vsock_stats().expect("the counts");
        assert!(s.accepted >= 2, "{s:?}");
        assert!(s.connected >= 1, "{s:?}");
        assert!(s.refused >= 2, "{s:?}");
        assert!(s.resets >= 1, "{s:?}");
        assert_eq!((s.violations, s.open), (0, 0), "{s:?}");
        assert_eq!(s.bytes_out, 2 * MIB4 as u64, "{s:?}");
    }

    #[test]
    fn a_host_buffer_larger_than_the_guests_window_does_not_stall() {
        let limits = ChannelLimits {
            vsock_buffer: 1 << 20,
            ..ChannelLimits::closed()
        };
        let rig = ApiRig::new(limits, |_| Prog::Mute);
        let l = rig.machine.vsock_listen(5000).expect("a listener");
        let data = xorshift_bytes(2 << 20);
        let end = guest(&rig).dial(5000);
        end.write(&data);
        let s = l
            .accept_timeout(LONG)
            .expect("no error")
            .expect("a connection");
        let mut got = vec![0; data.len()];
        s.set_read_timeout(Some(LONG)).unwrap();
        (&s).read_exact(&mut got).expect("2 MiB");
        assert_eq!(sha(&got), sha(&data));
    }

    #[test]
    fn an_accept_that_times_out_as_a_connection_arrives_loses_nothing() {
        const N: usize = 200;
        let limits = ChannelLimits {
            backlog: 256,
            conns_per_listener: 256,
            conns: 512,
            ..ChannelLimits::closed()
        };
        let rig = ApiRig::new(limits, |_| Prog::Mute);
        let l = rig.machine.vsock_listen(5004).expect("a listener");
        let kw = rig.kw.clone();
        let dialer = thread::spawn(move || {
            let mut ends = Vec::new();
            for _ in 0..N {
                let end = kw
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .dial(5004);
                ends.push(end);
                thread::sleep(Duration::from_micros(300));
            }
            ends
        });
        let mut streams = Vec::new();
        while !dialer.is_finished() {
            match l.accept_timeout(MS) {
                Ok(Some(s)) => streams.push(s),
                Ok(None) => panic!("the listener ended"),
                Err(e) => assert_eq!(e.code, VsockCode::Etimedout),
            }
        }
        let ends = dialer.join().unwrap();
        while streams.len() < N {
            let s = l.accept_timeout(LONG).expect("no error");
            streams.push(s.expect("every connection is accepted"));
        }
        assert_eq!((streams.len(), ends.len()), (N, N));
        // The N accepts above catch a lost connection; an end may still wait for its RESPONSE.
        eventually("every guest end is open", LONG, || {
            ends.iter().all(|e| e.state() == GuestEndState::Open)
        });
    }

    #[test]
    fn an_accept_that_finds_nothing_times_out_with_etimedout() {
        let rig = mute_rig();
        let l = rig.machine.vsock_listen(5008).expect("a listener");
        let e = l.accept_timeout(50 * MS).expect_err("a timeout");
        assert_eq!(e.code, VsockCode::Etimedout);
        assert_eq!(
            e.message,
            "accept on vsock port 5008: no connection within 50 ms"
        );
    }

    #[test]
    fn closing_a_listener_ends_waiting_accepts_and_resets_waiting_connections() {
        let rig = mute_rig();
        let l = Arc::new(rig.machine.vsock_listen(5005).expect("a listener"));
        let (tx, rx) = mpsc::channel();
        let l2 = l.clone();
        thread::spawn(move || tx.send(l2.accept().map(|s| s.is_some())));
        thread::sleep(50 * MS);
        let waiting = rig.machine.vsock_listen(5006).expect("a listener");
        let end = guest(&rig).dial(5006);
        eventually("the guest is connected", LONG, || {
            end.state() == GuestEndState::Open
        });
        waiting.close();
        eventually("the guest sees the RST", LONG, || {
            end.state() == GuestEndState::Reset
        });
        l.close();
        assert_eq!(rx.recv_timeout(LONG), Ok(Ok(false)));
        assert!(matches!(l.accept(), Ok(None)));
    }

    #[test]
    fn the_machine_end_ends_listeners_and_streams() {
        let rig = mute_rig();
        let l = Arc::new(rig.machine.vsock_listen(5007).expect("a listener"));
        let end = guest(&rig).dial(5007);
        end.write(b"x");
        let s = l
            .accept_timeout(LONG)
            .expect("no error")
            .expect("a connection");
        let (tx, rx) = mpsc::channel();
        let l2 = l.clone();
        thread::spawn(move || tx.send(l2.accept().map(|s| s.is_some())));
        thread::sleep(50 * MS);
        rig.stop();
        assert_eq!(rx.recv_timeout(LONG), Ok(Ok(false)));
        let mut b = [0; 8];
        s.set_read_timeout(Some(LONG)).unwrap();
        // The byte the guest sent before the end is read first, then the failure.
        let kind = loop {
            match (&s).read(&mut b) {
                Ok(n) => assert!(n > 0, "no end of file"),
                Err(e) => break e.kind(),
            }
        };
        assert_eq!(kind, ErrorKind::ConnectionAborted);
        assert_eq!(s.wait_closed(Some(LONG)), Some(VsockClose::Reset));
        let e = rig.machine.vsock_connect(5001, None).expect_err("aborted");
        assert_eq!(e.code, VsockCode::Econnaborted);
        assert_eq!(e.message, "vsock: the kernel exited");
        let stats = rig.machine.vsock_stats().expect("the last counts");
        assert!(stats.accepted >= 1, "{stats:?}");
    }

    #[test]
    fn without_the_device_the_calls_are_enodev() {
        let (m, _done) = without_device();
        let no = |what: &str| VsockError {
            code: VsockCode::Enodev,
            message: format!(
                "{what} needs the vsock device, which this machine has not (Options.vsock is None)"
            ),
        };
        assert_eq!(m.vsock_listen(1).unwrap_err(), no("vsock_listen"));
        assert_eq!(m.vsock_connect(1, None).unwrap_err(), no("vsock_connect"));
        assert_eq!(m.vsock_stats().unwrap_err(), no("vsock_stats"));
    }

    // Host commands, through the rig's fake kwtty (Prog::CmdSync) and kwcmd (FakeKwcmd).

    use crate::cmdtest::{CmdResult, CmdStart, FakeKwcmd};
    use crate::commands::{
        CommandCode, CommandContext, CommandError, CommandExit, CommandFailure, CommandHandler,
        CommandOptions, CommandSpec,
    };

    fn is_sync(o: &OpenSeen) -> bool {
        matches!(argv(o).as_slice(), [k, c, s, ..] if k == KWBOX && c == "cmd" && s == "sync")
    }

    /// The guest of the command tests: every sync works; anything else exits 0.
    fn syncing(o: &OpenSeen) -> Prog {
        match is_sync(o) {
            true => Prog::CmdSync { fail: None },
            false => print(b"", b"", 0, 0),
        }
    }

    fn cmd_rig() -> ApiRig {
        ApiRig::new(ChannelLimits::closed(), syncing)
    }

    fn hello(ctx: &mut CommandContext) -> Result<CommandExit, CommandFailure> {
        let mut text = ctx.name.clone();
        for a in &ctx.args {
            text.push(' ');
            text.push_str(a);
        }
        text.push('\n');
        Ok(CommandExit::Output(text.into_bytes()))
    }

    fn shout(ctx: &mut CommandContext) -> Result<CommandExit, CommandFailure> {
        let mut text = String::new();
        io::Read::read_to_string(ctx.stdin(), &mut text)?;
        Ok(CommandExit::Output(text.to_uppercase().into_bytes()))
    }

    fn boom(_: &mut CommandContext) -> Result<CommandExit, CommandFailure> {
        Err("it broke".into())
    }

    /// One run of `argv` by a guest process, over a dial to port 1020.
    fn run_cmd(rig: &ApiRig, argv: &[&str]) -> CmdResult {
        let end = guest(rig).dial(1020);
        FakeKwcmd::start(&*end, argv, &[], &CmdStart::default()).run(&[])
    }

    fn synced(rig: &ApiRig) -> Vec<Vec<String>> {
        guest(rig).synced().to_vec()
    }

    fn opts(ms: u64) -> CommandOptions {
        CommandOptions {
            timeout: Duration::from_millis(ms),
        }
    }

    /// A handler that exits with its code and records the thread that dropped it.
    struct Tracked {
        code: u8,
        drops: Arc<Mutex<Vec<Option<String>>>>,
    }

    impl CommandHandler for Tracked {
        fn run(&self, _: &mut CommandContext) -> Result<CommandExit, CommandFailure> {
            Ok(CommandExit::Status(self.code))
        }
    }

    impl Drop for Tracked {
        fn drop(&mut self) {
            let name = thread::current().name().map(str::to_string);
            lock(&self.drops).push(name);
        }
    }

    fn cmd_err<T: std::fmt::Debug>(r: Result<T, CommandError>) -> (CommandCode, String) {
        let e = r.expect_err("an error");
        (e.code, e.message)
    }

    #[test]
    fn add_links_the_name_and_a_guest_run_reaches_it() {
        let rig = cmd_rig();
        let m = &rig.machine;
        m.add_command("hello", hello, &CommandOptions::default())
            .expect("added");
        assert_eq!(synced(&rig), [["hello"]]);
        let r = run_cmd(&rig, &["hello", "a"]);
        assert_eq!(r.stdout, b"hello a\n");
        assert_eq!(r.exit, Some(vec![0, 0]));
        assert_eq!(m.commands(), ["hello"]);
    }

    #[test]
    fn boot_commands_hold_exec_until_synced() {
        let list = vec![
            CommandSpec::new("hello", hello),
            CommandSpec::new("upper", shout),
            CommandSpec::new("boom", boom),
        ];
        let rig = ApiRig::with_boot_commands(ChannelLimits::closed(), list, syncing);
        let m = rig.machine.clone();
        let exec = thread::spawn(move || m.exec(&Command::new("true")));
        let got = exec.join().unwrap().expect("the exec runs");
        assert_eq!(got.status, End::Exited(0));
        assert_eq!(synced(&rig), [["hello", "upper", "boom"]]);
        let kw = guest(&rig);
        assert!(is_sync(&kw.opens[0]), "the sync's OPEN came first");
        assert_eq!(argv(&kw.opens[1]), ["true"]);
        drop(kw);
        assert_eq!(rig.machine.commands(), ["hello", "upper", "boom"]);
    }

    #[test]
    fn replace_needs_no_sync_and_remove_syncs() {
        let rig = cmd_rig();
        let m = &rig.machine;
        let drops = Arc::new(Mutex::new(Vec::new()));
        let tracked = |code| Tracked {
            code,
            drops: drops.clone(),
        };
        m.add_command("late", tracked(7), &CommandOptions::default())
            .unwrap();
        assert_eq!(run_cmd(&rig, &["late"]).exit, Some(vec![0, 7]));
        m.add_command("other", hello, &CommandOptions::default())
            .unwrap();
        m.add_command("late", tracked(8), &CommandOptions::default())
            .unwrap();
        assert_eq!(synced(&rig).len(), 2, "a replace is not synced");
        assert_eq!(run_cmd(&rig, &["late"]).exit, Some(vec![0, 8]));
        assert_eq!(
            m.commands(),
            ["late", "other"],
            "a replaced one keeps its place"
        );
        let here = thread::current().name().map(str::to_string);
        assert_eq!(
            *lock(&drops),
            std::slice::from_ref(&here),
            "the old handler dropped here"
        );
        m.remove_command("late", &CommandOptions::default())
            .unwrap();
        assert_eq!(synced(&rig).last().unwrap(), &["other"]);
        let r = run_cmd(&rig, &["late"]);
        assert_eq!(
            r.error.as_deref(),
            Some("the host does not provide this command")
        );
        assert_eq!(m.commands(), ["other"]);
        assert_eq!(*lock(&drops), [here.clone(), here], "the removed one too");
        m.remove_command("late", &CommandOptions::default())
            .unwrap();
        assert_eq!(
            synced(&rig).len(),
            3,
            "a name the table lacks is Ok at once"
        );
    }

    #[test]
    fn bad_names_are_einval_before_anything_else() {
        let rig = cmd_rig();
        for name in ["", "-x", ".x", "kwcmd", "kwbox", "a/b", &"n".repeat(65)] {
            let e = rig
                .machine
                .add_command(name, hello, &CommandOptions::default())
                .expect_err(name);
            assert_eq!(e.code, CommandCode::Einval, "{name}");
        }
        assert!(synced(&rig).is_empty());
        rig.machine
            .vsock_listen(1020)
            .expect("1020 was never listened on");
    }

    #[test]
    fn sync_failures_map_to_nodes_codes() {
        let try_with = |pick: fn(&OpenSeen) -> Prog, ms: u64| {
            let rig = ApiRig::new(ChannelLimits::closed(), pick);
            let r = rig.machine.add_command("x", hello, &opts(ms));
            assert!(rig.machine.commands().is_empty(), "the name is gone again");
            cmd_err(r)
        };
        let denied = |o: &OpenSeen| match is_sync(o) {
            true => Prog::CmdSync {
                fail: Some((1, "kwcmd: sync: Permission denied (errno 13)".into())),
            },
            false => print(b"", b"", 0, 0),
        };
        assert_eq!(
            try_with(denied, 5_000),
            (
                CommandCode::Eremote,
                "host commands: sync: Permission denied".into()
            )
        );
        let missing =
            |_: &OpenSeen| Prog::Refuse("exec /usr/bin/kwbox: No such file or directory".into());
        assert_eq!(
            try_with(missing, 5_000),
            (
                CommandCode::Enoent,
                "host commands: the guest has no /usr/bin/kwbox (a base from before kwbox)".into()
            )
        );
        let slow = |_: &OpenSeen| Prog::Sleep;
        assert_eq!(
            try_with(slow, 200),
            (
                CommandCode::Etimedout,
                "host commands: /usr/bin/kwbox did not finish within 200 ms (it was killed)".into()
            )
        );
        let rig = ApiRig::deaf_guest(ChannelLimits::closed());
        let r = rig.machine.add_command("x", hello, &opts(200));
        assert_eq!(
            cmd_err(r),
            (
                CommandCode::Etimedout,
                "host commands: no answer from the guest's kwtty within 200 ms (an image without kwtty, or still booting?)".into()
            )
        );
        assert!(rig.machine.commands().is_empty());
        let coded = |_: &OpenSeen| print(b"", b"", 0, 3);
        assert_eq!(
            try_with(coded, 5_000),
            (
                CommandCode::Eremote,
                "host commands: kwbox cmd sync exited with 3".into()
            )
        );
    }

    #[test]
    fn a_stop_during_a_sync_fails_the_add_with_econnaborted() {
        let rig = ApiRig::new(ChannelLimits::closed(), |_: &OpenSeen| Prog::Sleep);
        let m = rig.machine.clone();
        let add = thread::spawn(move || m.add_command("x", hello, &CommandOptions::default()));
        eventually("the sync's OPEN", SEC, || !guest(&rig).opens.is_empty());
        rig.stop();
        assert_eq!(
            cmd_err(add.join().unwrap()),
            (
                CommandCode::Econnaborted,
                "host commands: the kernel exited".into()
            )
        );
        let e = rig
            .machine
            .add_command("y", hello, &CommandOptions::default());
        assert_eq!(
            cmd_err(e),
            (CommandCode::Econnaborted, "the kernel exited".into())
        );
        assert!(rig.machine.commands().is_empty());
    }

    fn failing_sync(o: &OpenSeen) -> Prog {
        match is_sync(o) {
            true => Prog::CmdSync {
                fail: Some((1, "kwcmd: link: File exists (errno 17)".into())),
            },
            false => print(b"", b"", 0, 0),
        }
    }

    /// How long the rig's guest waits so a spawned call is queued at the boot gate first.
    const GATE_HOLD: Duration = Duration::from_millis(500);

    #[test]
    fn a_failed_boot_sync_fails_the_waiting_calls_and_later_ones_run() {
        let list = vec![CommandSpec::new("hello", hello)];
        let rig = ApiRig::with_boot_held(
            ChannelLimits::closed(),
            Vec::new(),
            list,
            Some(GATE_HOLD),
            failing_sync,
        );
        let m = rig.machine.clone();
        let e = thread::spawn(move || m.exec(&Command::new("true")))
            .join()
            .unwrap()
            .expect_err("the call that waited fails");
        assert_eq!(e.code, SessionCode::Command(CommandCode::Eremote));
        assert_eq!(e.message, "host commands: link: File exists");
        let ok = rig.machine.exec(&Command::new("true"));
        assert_eq!(
            ok.map(|o| o.status),
            Ok(End::Exited(0)),
            "a later call runs"
        );
        let log = lock(&rig.lines).clone();
        let mine: Vec<_> = log
            .iter()
            .filter(|l| l.starts_with("[host] host commands: "))
            .collect();
        assert_eq!(mine.len(), 1, "{log:?}");
    }

    #[test]
    fn mounts_gate_first_then_commands() {
        let enotdir = "kw9p: mount /etc/passwd: Not a directory (errno 20)\n";
        let pick = move |o: &OpenSeen| match is_sync(o) {
            true => Prog::CmdSync {
                fail: Some((1, "kwcmd: link: File exists (errno 17)".into())),
            },
            false => match argv(o).as_slice() {
                [k, ..] if k == KWBOX => print(b"", enotdir.as_bytes(), 1, 1),
                _ => print(b"", b"", 0, 0),
            },
        };
        let mounts = vec![boot_spec("/etc/passwd")];
        let list = vec![CommandSpec::new("hello", hello)];
        let rig =
            ApiRig::with_boot_held(ChannelLimits::closed(), mounts, list, Some(GATE_HOLD), pick);
        let m = rig.machine.clone();
        let e = thread::spawn(move || m.exec(&Command::new("true")))
            .join()
            .unwrap()
            .expect_err("the call that waited fails");
        assert_eq!(e.code, SessionCode::Mount(MountCode::Enotdir), "{e:?}");
        let ok = rig.machine.exec(&Command::new("true"));
        assert_eq!(
            ok.map(|o| o.status),
            Ok(End::Exited(0)),
            "a later call runs"
        );
    }

    #[test]
    fn port_1020_taken_is_eaddrinuse() {
        let rig = cmd_rig();
        let _l = rig.machine.vsock_listen(1020).expect("listened first");
        let e = rig
            .machine
            .add_command("x", hello, &CommandOptions::default());
        assert_eq!(
            cmd_err(e),
            (
                CommandCode::Eaddrinuse,
                "cannot serve host commands on vsock port 1020: vsock port 1020 is already listening".into()
            )
        );
        assert!(synced(&rig).is_empty());
    }

    /// A handler that counts itself in and waits for the guest process to go.
    struct Waits {
        entered: Arc<AtomicUsize>,
        seen: mpsc::Sender<bool>,
    }

    impl CommandHandler for Waits {
        fn run(&self, ctx: &mut CommandContext) -> Result<CommandExit, CommandFailure> {
            self.entered.fetch_add(1, SeqCst);
            let _ = self.seen.send(ctx.wait_gone(None));
            Ok(CommandExit::Status(0))
        }
    }

    #[test]
    fn commands_past_the_cap_get_error() {
        let limits = ChannelLimits {
            commands_running: 2,
            ..ChannelLimits::closed()
        };
        let rig = ApiRig::new(limits, syncing);
        let (seen, gone) = mpsc::channel();
        let entered = Arc::new(AtomicUsize::new(0));
        let waits = Waits {
            entered: entered.clone(),
            seen,
        };
        let m = &rig.machine;
        m.add_command("wait", waits, &CommandOptions::default())
            .unwrap();
        m.add_command("hello", hello, &CommandOptions::default())
            .unwrap();
        let a = guest(&rig).dial(1020);
        let b = guest(&rig).dial(1020);
        let _runs: Vec<_> = [&a, &b]
            .into_iter()
            .map(|e| FakeKwcmd::start(&**e, &["wait"], &[], &CmdStart::default()))
            .collect();
        eventually("two runs", 5 * SEC, || entered.load(SeqCst) == 2);
        let third = run_cmd(&rig, &["hello"]);
        assert_eq!(
            third.error.as_deref(),
            Some("the host runs its limit of 2 commands")
        );
        a.reset();
        assert_eq!(gone.recv_timeout(5 * SEC), Ok(true));
        let t = Instant::now();
        let fourth = loop {
            let r = run_cmd(&rig, &["hello"]);
            if r.error.is_none() || t.elapsed() > 5 * SEC {
                break r;
            }
            thread::sleep(10 * MS);
        };
        assert_eq!(fourth.stdout, b"hello\n");
    }

    #[test]
    fn the_guest_process_gone_sets_the_flag() {
        let rig = cmd_rig();
        let (seen, gone) = mpsc::channel();
        let entered = Arc::new(AtomicUsize::new(0));
        let waits = Waits {
            entered: entered.clone(),
            seen,
        };
        rig.machine
            .add_command("wait", waits, &CommandOptions::default())
            .unwrap();
        let end = guest(&rig).dial(1020);
        let _run = FakeKwcmd::start(&*end, &["wait"], &[], &CmdStart::default());
        eventually("the handler runs", 5 * SEC, || entered.load(SeqCst) == 1);
        let t = Instant::now();
        end.reset();
        assert_eq!(gone.recv_timeout(SEC), Ok(true));
        assert!(t.elapsed() < SEC);
    }

    /// A handler that ignores `gone`, sleeps, then writes; its drop is recorded.
    struct Hung {
        wrote: mpsc::Sender<io::ErrorKind>,
        entered: Arc<AtomicUsize>,
        drops: Arc<Mutex<Vec<Option<String>>>>,
    }

    impl CommandHandler for Hung {
        fn run(&self, ctx: &mut CommandContext) -> Result<CommandExit, CommandFailure> {
            self.entered.fetch_add(1, SeqCst);
            thread::sleep(3 * SEC);
            let kind = ctx
                .stdout()
                .write(b"late")
                .map_or_else(|e| e.kind(), |_| ErrorKind::Other);
            let _ = self.wrote.send(kind);
            Ok(CommandExit::Status(0))
        }
    }

    impl Drop for Hung {
        fn drop(&mut self) {
            let name = thread::current().name().map(str::to_string);
            lock(&self.drops).push(name);
        }
    }

    #[test]
    fn the_machine_end_with_a_hung_handler_completes() {
        let rig = cmd_rig();
        let (wrote, written) = mpsc::channel();
        let (entered, drops) = (
            Arc::new(AtomicUsize::new(0)),
            Arc::new(Mutex::new(Vec::new())),
        );
        let hung = Hung {
            wrote,
            entered: entered.clone(),
            drops: drops.clone(),
        };
        rig.machine
            .add_command("hung", hung, &CommandOptions::default())
            .unwrap();
        let end = guest(&rig).dial(1020);
        let _run = FakeKwcmd::start(&*end, &["hung"], &[], &CmdStart::default());
        eventually("the handler runs", 5 * SEC, || entered.load(SeqCst) == 1);
        let t = Instant::now();
        rig.stop();
        assert!(t.elapsed() < 2 * SEC, "{:?}", t.elapsed());
        assert_eq!(written.recv_timeout(10 * SEC), Ok(ErrorKind::BrokenPipe));
        eventually("the handler's drop", 10 * SEC, || !lock(&drops).is_empty());
        let names = lock(&drops).clone();
        assert_eq!(names.len(), 1);
        assert_ne!(names[0].as_deref(), Some("chan"), "{names:?}");
    }

    #[test]
    fn without_the_device_add_command_is_enodev() {
        let (m, _done) = without_device();
        let e = m.add_command("x", hello, &CommandOptions::default());
        assert_eq!(
            cmd_err(e),
            (
                CommandCode::Enodev,
                "add_command needs the vsock device, which this machine has not (Options.vsock is None)".into()
            )
        );
        assert_eq!(m.remove_command("x", &CommandOptions::default()), Ok(()));
        assert!(m.commands().is_empty());
    }

    fn wasi_rig() -> ApiRig {
        ApiRig::new(ChannelLimits::closed(), |_| Prog::Mute)
    }

    /// One run of `module` as `/w/prog.wasm` over a dial to port 1021: its exit status.
    fn wasi_run(rig: &ApiRig, module: &[u8], tag: u64) -> Option<u32> {
        use crate::wasitest::{FakeKwwasi, WasiStart};
        let end = guest(rig).dial(1021);
        let k = FakeKwwasi::start(&*end, &WasiStart::of(module, tag), module);
        let r = k.serve(|_, p| (0, (p.len() as u32 - 4).to_le_bytes().to_vec()));
        end.shutdown_write();
        r.exit.map(|e| e.0)
    }

    #[test]
    fn serve_wasi_listens_and_close_stops_new_programs() {
        let rig = wasi_rig();
        let server = rig.machine.serve_wasi(&WasiOptions::closed()).unwrap();
        assert_eq!(server.port(), 1021);
        let m = crate::wasitest::hello_wasm();
        assert_eq!(wasi_run(&rig, &m, 1), Some(3));
        server.close();
        // The stats request is queued after the unlisten.
        rig.machine.vsock_stats().unwrap();
        let end = guest(&rig).dial(1021);
        end.read_to_end(5 * Duration::from_secs(1))
            .expect("the dial ends");
        assert_eq!(end.state(), GuestEndState::Refused);
    }

    #[test]
    fn serve_wasi_twice_is_eaddrinuse() {
        let rig = wasi_rig();
        let _first = rig.machine.serve_wasi(&WasiOptions::closed()).unwrap();
        let e = rig
            .machine
            .serve_wasi(&WasiOptions::closed())
            .err()
            .unwrap();
        assert_eq!(e.code, VsockCode::Eaddrinuse);
        let other = WasiOptions {
            port: 1022,
            ..WasiOptions::closed()
        };
        assert_eq!(rig.machine.serve_wasi(&other).unwrap().port(), 1022);
    }

    #[test]
    fn without_the_device_serve_wasi_is_enodev() {
        let (m, _done) = without_device();
        let e = m.serve_wasi(&WasiOptions::closed()).err().unwrap();
        assert_eq!(e.code, VsockCode::Enodev);
        assert_eq!(
            e.message,
            "serve_wasi needs the vsock device, which this machine has not (Options.vsock is None)"
        );
    }

    #[test]
    fn serve_wasi_after_the_end_is_econnaborted() {
        let rig = wasi_rig();
        rig.stop();
        let e = rig
            .machine
            .serve_wasi(&WasiOptions::closed())
            .err()
            .unwrap();
        assert_eq!(e.code, VsockCode::Econnaborted);
    }

    #[test]
    fn the_machine_end_kills_running_programs() {
        use crate::wasitest::{FakeKwwasi, WasiStart, loop_wasm};
        let rig = wasi_rig();
        let server = rig.machine.serve_wasi(&WasiOptions::closed()).unwrap();
        let m = loop_wasm();
        let end = guest(&rig).dial(1021);
        let _k = FakeKwwasi::start(&*end, &WasiStart::of(&m, 1), &m);
        eventually("it runs", 5 * Duration::from_secs(1), || {
            server.stats().running == 1
        });
        thread::sleep(Duration::from_millis(100));
        rig.stop();
        // Wider in a debug build, whose full-suite load slows the kill's sweep.
        let limit = Duration::from_secs(if cfg!(debug_assertions) { 5 } else { 1 });
        eventually("it ends", limit, || server.stats().running == 0);
    }

    #[test]
    fn a_boot_wasi_option_serves_its_port_before_the_kernel_runs() {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &idle_kernel());
        opts.vsock = Some(Vsock {
            wasi: Some(WasiOptions::closed()),
            ..Vsock::closed()
        });
        let (m, _, _) = start(&opts);
        let m = m.expect("the machine starts");
        let taken = m.vsock_listen(1021).expect_err("the port is served");
        assert_eq!(taken.code, VsockCode::Eaddrinuse);
        m.stop(test_stop());
    }

    /// A distro guest whose image has the account `user` (`has`) or lacks it: kwtty refuses an
    /// OPEN that names `user` with "no user user"; every other program prints `0`.
    fn account_rig(has: bool) -> ApiRig {
        ApiRig::watching(ChannelLimits::closed(), move |o| match o.option(O_USER) {
            Some(b"user") if !has => Prog::Refuse("no user user".into()),
            _ => print(b"0\n", b"", 0, 0),
        })
    }

    /// The USER of each OPEN the guest saw, with whether it was critical.
    fn users(rig: &ApiRig) -> Vec<(String, bool)> {
        let kw = lock(&rig.kw);
        let user = |o: &OpenSeen| match (o.option(O_USER), o.option(O_USER | O_CRITICAL)) {
            (Some(u), None) => (String::from_utf8_lossy(u).into_owned(), false),
            (None, Some(u)) => (String::from_utf8_lossy(u).into_owned(), true),
            other => panic!("one USER expected, got {other:?}"),
        };
        kw.opens.iter().map(user).collect()
    }

    fn warnings(rig: &ApiRig) -> usize {
        lock(&rig.lines).iter().filter(|l| *l == NO_ACCOUNT).count()
    }

    fn out_of(r: Result<Output, SessionError>) -> String {
        String::from_utf8(r.expect("the exec runs").stdout).unwrap()
    }

    #[test]
    fn the_first_program_without_a_user_asks_for_user_not_critically() {
        let rig = account_rig(true);
        assert_eq!(out_of(rig.machine.exec(&Command::new("id"))), "0\n");
        assert_eq!(out_of(rig.machine.exec(&Command::new("id"))), "0\n");
        let want = [("user".to_string(), false), (String::new(), false)];
        assert_eq!(users(&rig), want);
        assert_eq!(warnings(&rig), 0);
    }

    #[test]
    fn no_user_user_warns_once_and_opens_again_with_the_default() {
        let rig = account_rig(false);
        for _ in 0..3 {
            assert_eq!(out_of(rig.machine.exec(&Command::new("id"))), "0\n");
        }
        let (user, empty) = (("user".to_string(), false), (String::new(), false));
        assert_eq!(users(&rig), [user, empty.clone(), empty.clone(), empty]);
        assert_eq!(warnings(&rig), 1);
    }

    #[test]
    fn a_named_user_is_never_checked() {
        let rig = account_rig(true);
        let root = Command::new("id").user(User::Name("root".into()));
        assert_eq!(out_of(rig.machine.exec(&root)), "0\n");
        assert_eq!(out_of(rig.machine.exec(&Command::new("id"))), "0\n");
        let want = [("root".to_string(), false), ("user".to_string(), false)];
        assert_eq!(users(&rig), want);
    }

    #[test]
    fn spawn_and_spawn_pty_are_checked_too() {
        let rig = account_rig(false);
        let p = rig.machine.spawn(&Command::new("id")).expect("spawn");
        assert_eq!(p.wait_with_output().unwrap().stdout, b"0\n");
        let rig2 = account_rig(false);
        let mut pty = rig2
            .machine
            .spawn_pty(&Command::new("id"), &PtyOptions::default())
            .expect("spawn_pty");
        let mut got = Vec::new();
        io::Read::read_to_end(pty.reader.as_mut().unwrap(), &mut got).unwrap();
        assert_eq!(got, b"0\n");
        for r in [&rig, &rig2] {
            let want = [("user".to_string(), false), (String::new(), false)];
            assert_eq!(users(r), want);
            assert_eq!(warnings(r), 1);
        }
    }

    #[test]
    fn connect_and_attach_are_not_checked() {
        let rig = account_rig(false);
        let _ = rig.machine.connect(80, &ConnectOptions::default());
        let _ = rig.machine.attach("nosuch", &AttachOptions::default());
        let kw = lock(&rig.kw);
        let asked = kw.opens.iter().any(|o| o.option(O_USER) == Some(b"user"));
        assert!(!asked, "no OPEN asked for the default user");
        drop(kw);
        assert_eq!(warnings(&rig), 0);
    }

    #[test]
    fn no_distro_no_check() {
        let rig = rig_of(|| print(b"0\n", b"", 0, 0));
        assert_eq!(out_of(rig.machine.exec(&Command::new("id"))), "0\n");
        assert_eq!(users(&rig), [(String::new(), false)]);
    }

    #[test]
    fn two_threads_settle_it_with_one_warning() {
        let rig = account_rig(false);
        let m = rig.machine.clone();
        let t = thread::spawn(move || out_of(m.exec(&Command::new("id"))));
        assert_eq!(out_of(rig.machine.exec(&Command::new("id"))), "0\n");
        assert_eq!(t.join().unwrap(), "0\n");
        assert_eq!(warnings(&rig), 1);
    }
}
