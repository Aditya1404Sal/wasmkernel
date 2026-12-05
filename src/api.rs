// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The embedding API: the handle of a machine that runs on a thread of its own, and the
//! programs it runs in the guest through kwtty.

use std::fmt;
use std::io::{self, Write};
use std::net::{Shutdown, SocketAddr};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::Duration;

use crate::chanloop::{ChanApi, Request, SessionKey};
use crate::console::{Control, Exit};
use crate::forward::{ForwardId, connect_spec};
use crate::machine::{Options, run_machine};
use crate::release::Lookup;
use crate::stream::{Lost, PipeEnd, PipeRx, PipeTx, Read, Waiter, WrittenCount, oneshot, pipe};
use crate::tty::{
    Cmd, End, Ends, Exec, Mode, OPEN_TIMEOUT, OpenOpts, OpenSpec, Opening, Output, PIPES_SIZE,
    SessionCode, SessionError, Sink, TTY_PORT, User, aborted, encode_open, kernel_gone, over_cap,
    signal_name,
};
use crate::vsock::ForwardSpec;

/// The stack of the thread `cpu`: what the CLI's main thread gives `run`.
const CPU_STACK: usize = 8 << 20;

/// One running machine; any thread can wait on it or stop it. Dropping the last clone stops it:
/// an embedder that wants the machine to run on keeps a clone.
#[derive(Clone)]
pub struct Machine(Arc<Inner>);

/// What the clones share. No part of the machine holds it, so the last clone's drop comes.
struct Inner {
    control: Arc<Control>,
    chan: Option<ChanApi>,
    exit: Waiter<Exit>,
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
    /// Returns once the kernel is loaded, compiled and instantiated; Err is the exit `run` would have returned.
    pub fn start(
        opts: Options,
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        log: Box<dyn Write + Send>,
    ) -> Result<Machine, Exit> {
        let lookup = Lookup {
            cwd: opts.cwd.clone(),
            ..Lookup::from_env()
        };
        Machine::start_in(opts, lookup, control, out, log)
    }

    /// `start` with the release lookup `l`, whose `cwd` is `opts.cwd`.
    pub(crate) fn start_in(
        opts: Options,
        l: Lookup,
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        log: Box<dyn Write + Send>,
    ) -> Result<Machine, Exit> {
        let (done, exit) = oneshot();
        let (booted, boot) = oneshot();
        let c = control.clone();
        let spawned = thread::Builder::new()
            .name("cpu".into())
            .stack_size(CPU_STACK)
            .spawn(move || {
                let on_boot = |b: Result<_, &Exit>| booted.complete(b.map_err(Exit::clone));
                done.complete(run_machine(&opts, &l, c, out, log, on_boot));
            });
        if let Err(e) = spawned {
            let exit = Exit {
                code: 1,
                reason: format!("cannot start the machine's thread: {e}"),
            };
            control.stop(exit.clone());
            return Err(exit);
        }
        match boot.wait(None) {
            Some(Ok(Ok(chan))) => Ok(Machine(Arc::new(Inner {
                control,
                chan,
                exit,
            }))),
            Some(Ok(Err(e))) => Err(e),
            // The thread ended before its boot was told.
            _ => Err(exit_of(&exit)),
        }
    }

    /// The machine's exit, once it has ended; any number of times, from any clone.
    pub fn wait(&self) -> Exit {
        exit_of(&self.0.exit)
    }

    /// `wait` for at most `d`: None while the machine runs.
    pub fn wait_timeout(&self, d: Duration) -> Option<Exit> {
        self.0.exit.wait(Some(d)).map(ended)
    }

    /// Stops the machine with `exit` unless it has ended or another stop came first; its exit.
    pub fn stop(&self, exit: Exit) -> Exit {
        self.0.control.stop(exit);
        self.wait()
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
        let spec = cmd.spec(Some(Exec {
            cap,
            run_timeout: cmd.run_timeout,
        }))?;
        let (ends, result, _) = Ends::exec(cmd.stdin.clone().unwrap_or_default(), cap);
        let _hook = open_session(api, spec, ends, cmd.cancel.as_ref())?;
        // Lost: the loop went away with the machine.
        result
            .wait(None)
            .and_then(Result::ok)
            .unwrap_or_else(|| Err(kernel_gone()))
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
        let spec = cmd.spec(None)?;
        let pipe_size = api.limits().pipe;
        let (out, stdout) = output_stream(pipe_size, cmd.discard_stdout);
        let (err, stderr) = output_stream(pipe_size, cmd.discard_stderr);
        let s = open_streams(api, spec, out, err, cmd.cancel.as_ref())?;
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
        Ok(GuestStream(Arc::new(Connection {
            session: s.session,
            rx,
            tx: s.input,
            read_timeout: Mutex::new(None),
            write_timeout: Mutex::new(None),
            port,
        })))
    }

    /// Forwards TCP connections to `host` (port 0 picks one) to `guest_port` on the guest's
    /// 127.0.0.1, each through a CONNECT session; a dropped `Forward` goes on until the end.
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
            Some(Ok(Err((kind, message)))) => Err(io::Error::new(kind, message)),
            _ => Err(ended()),
        }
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
            exit,
        }))
    }
}

/// The most `wait_with_output` takes from a stream at once.
const READ_CHUNK: usize = 65_536;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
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
    fn on_cancel(&self, f: Box<dyn FnOnce() + Send>) -> CancelHook {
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
struct CancelHook(Option<(CancelToken, u64)>);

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
#[derive(Clone, Debug)]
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

    /// The session's spec on pipes; a value kwtty would refuse is `Range`.
    fn spec(&self, exec: Option<Exec>) -> Result<OpenSpec, SessionError> {
        let payload = encode_open(&OpenOpts {
            size: PIPES_SIZE,
            term: None,
            env: &self.env,
            file: self.program.as_deref(),
            args: &self.args,
            cwd: self.cwd.as_deref(),
            pipes: true,
            connect: None,
            user: self.user.as_ref(),
            detach: None,
        })
        .map_err(range)?;
        Ok(OpenSpec {
            mode: Mode::Pipes,
            payload,
            port: TTY_PORT,
            timeout: self.open_timeout,
            size: PIPES_SIZE,
            detach_id: None,
            exec,
        })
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
struct SessionHandle {
    key: SessionKey,
    api: ChanApi,
    ended: Waiter<Result<End, SessionError>>,
    count: WrittenCount,
}

impl SessionHandle {
    /// `cmd` to the session, unless it has ended.
    fn command(&self, cmd: Cmd) {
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

impl StreamReader {
    fn new(rx: PipeRx) -> StreamReader {
        StreamReader { rx, timeout: None }
    }

    /// A read that waits longer than `d` fails with `TimedOut`; None waits without end.
    pub fn set_timeout(&mut self, d: Option<Duration>) {
        self.timeout = d;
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
/// behind another clone's read or write.
struct Connection {
    /// First, so a drop closes the session before its pipes end.
    session: SessionHandle,
    rx: PipeRx,
    /// `shutdown(Write)` ends it: a write waiting for room, and every later one, fail.
    tx: PipeTx,
    read_timeout: Mutex<Option<Duration>>,
    write_timeout: Mutex<Option<Duration>>,
    port: u16,
}

impl GuestStream {
    /// The guest's TCP port.
    pub fn port(&self) -> u16 {
        self.0.port
    }

    /// Write: a half-close after what was written; Read: the guest's later bytes are dropped;
    /// Both: a close, which still sends what was written.
    pub fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        match how {
            Shutdown::Write => self.0.tx.end(PipeEnd::Eof),
            Shutdown::Read => self.0.session.command(Cmd::ShutRead),
            Shutdown::Both => self.0.session.close(),
        }
        Ok(())
    }

    /// Another handle of the same stream; the timeouts are shared, as a socket's are.
    pub fn try_clone(&self) -> io::Result<GuestStream> {
        Ok(GuestStream(self.0.clone()))
    }

    /// A read that waits longer than `d` fails with `TimedOut`; None waits without end.
    pub fn set_read_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        *lock(&self.0.read_timeout) = nonzero(d)?;
        Ok(())
    }

    /// A write that waits longer than `d` for room fails with `TimedOut`; None waits without end.
    pub fn set_write_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        *lock(&self.0.write_timeout) = nonzero(d)?;
        Ok(())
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
        let limit = *lock(&self.0.read_timeout);
        self.0.rx.read(buf, limit)
    }
}

impl io::Write for &GuestStream {
    /// `BrokenPipe` after `shutdown(Write)` or a close, or once the guest shut its reading side.
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let limit = *lock(&self.0.write_timeout);
        self.0.tx.write(buf, limit)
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
struct Bell {
    rung: Mutex<bool>,
    cv: Condvar,
}

impl Bell {
    fn ring(&self) {
        *lock(&self.rung) = true;
        self.cv.notify_all();
    }

    fn wait(&self) {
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
    use std::io::{self, ErrorKind, Read as _};
    use std::net::TcpStream;
    use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
    use std::sync::mpsc;
    use std::time::Instant;

    use super::*;
    use crate::chanloop::Request;
    use crate::limits::{ChannelLimits, MIN_QUEUE};
    use crate::machine::tests::{
        Sink, idle_kernel, kernel_options, lookup, options, run, tiny, wat, yielding_kernel,
    };
    use crate::testdir::TempDir;
    use crate::tty::{
        KILL_WAIT, O_ARG, O_CONNECT, O_CRITICAL, O_CWD, O_ENV, O_PIPES, O_USER, Size, Stage,
        T_DATA, T_EOF,
    };
    use crate::ttytest::{ApiRig, OpenSeen, Prog};
    use crate::vsock::Vsock;
    use crate::vsockhost::{OP_RST, OP_SHUTDOWN, SHUT_RCV, SHUT_SEND};

    /// `Machine::start_in` on `opts` with the tests' lookup; `out` and `log` both go to the sink.
    fn start(opts: &Options) -> (Result<Machine, Exit>, Arc<Control>, Sink) {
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
        assert_eq!(m.err().as_ref(), Some(&ran));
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
        assert_eq!(m.wait().code, 0);
        assert!(m.chan().expect("the device's channel").is_down());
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
    fn a_cancel_from_another_thread_ends_exec_aborted() {
        let rig = rig_of(|| Prog::Sleep);
        let cancel_after = |token: &CancelToken, d: Duration| {
            let token = token.clone();
            thread::spawn(move || {
                thread::sleep(d);
                token.cancel();
            })
        };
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

    #[test]
    fn without_the_device_every_call_is_enodev() {
        let (_done, exit) = oneshot::<Exit>();
        let m = Machine::for_test(Control::new(), None, exit);
        for (what, e) in [
            ("exec", m.exec(&Command::new("true")).unwrap_err()),
            ("spawn", m.spawn(&Command::new("true")).unwrap_err()),
        ] {
            let text = format!(
                "{what} needs the vsock device, which this machine has not (Options.vsock is None)"
            );
            assert_eq!((e.code, e.message), (SessionCode::Enodev, text));
        }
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
        let rig = rig_of(|| Prog::Sleep);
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
        let canceller = thread::spawn({
            let token = token.clone();
            move || {
                thread::sleep(100 * MS);
                token.cancel();
            }
        });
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
    fn connect_without_the_device_is_enodev() {
        let (_done, exit) = oneshot::<Exit>();
        let m = Machine::for_test(Control::new(), None, exit);
        let e = m.connect(80, &ConnectOptions::default()).unwrap_err();
        let text =
            "connect needs the vsock device, which this machine has not (Options.vsock is None)";
        assert_eq!((e.code, e.message.as_str()), (SessionCode::Enodev, text));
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

    fn local(port: u16) -> SocketAddr {
        SocketAddr::from(([127, 0, 0, 1], port))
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
}
