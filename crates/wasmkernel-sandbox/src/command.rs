// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Commands and files in a sandbox: the call's types and checks, the start (admission, deadline,
//! spawn), the poll driver run on the caller's thread, the answer, the group kill, and the files.

use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker, ready};
use std::thread::{self, Thread};
use std::time::{Duration, Instant};

use wasmkernel::{
    Command, End, Exit as MachineExit, Machine, Process, SessionCode, SessionError, StreamReader,
    StreamWriter, User,
};

use crate::Owner;
use crate::config::Config;
use crate::error::{Error, Limit};
use crate::keeper::Keeper;
use crate::running::{EndGuard, Job, Running, Stop, end_later, stop};
use crate::shell;
use crate::slot::Slot;

/// How long a lost session waits for its machine's end to show: a guest that shuts down kills
/// kwtty before the kernel halts.
pub(crate) const MACHINE_END_WAIT: Duration = Duration::from_secs(3);
/// The group kill's bound for reaching kwtty and for running.
const KILL_TIMEOUT: Duration = Duration::from_secs(5);
/// One read of a command's output.
pub(crate) const READ_CHUNK: usize = 64 << 10;
/// Reads of one stream per poll before the driver yields.
pub(crate) const READS_PER_POLL: usize = 16;
/// Kills the process group `$1`: kwtty's `setsid` makes a command's pid its group id.
const GROUP_KILL: &str = r#"kill -KILL -- "-$1""#;

/// Who runs a command or a file call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Who {
    /// The image's user `user`.
    User,
    Root,
}

/// One command: a script run by `/bin/sh` in its user's shell state. One that sets its own `EXIT`
/// trap or ends in `exec` writes no state, nor does any once `guest_state_dir` is removed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cmd {
    pub(crate) script: String,
    pub(crate) fresh: bool,
    pub(crate) cwd: Option<String>,
    pub(crate) env: Vec<(String, String)>,
    pub(crate) who: Who,
    pub(crate) stdin: Option<Vec<u8>>,
}

impl Cmd {
    pub fn new(script: impl Into<String>) -> Cmd {
        Cmd {
            script: script.into(),
            fresh: false,
            cwd: None,
            env: Vec::new(),
            who: Who::User,
            stdin: None,
        }
    }

    /// Ignores the kept shell state; the command's end writes a new one.
    pub fn fresh(mut self) -> Cmd {
        self.fresh = true;
        self
    }

    pub fn cwd(mut self, dir: impl Into<String>) -> Cmd {
        self.cwd = Some(dir.into());
        self
    }

    /// `key` must be a shell variable name.
    pub fn env(mut self, key: impl Into<String>, value: impl Into<String>) -> Cmd {
        self.env.push((key.into(), value.into()));
        self
    }

    pub fn root(mut self) -> Cmd {
        self.who = Who::Root;
        self
    }

    pub fn stdin(mut self, bytes: impl Into<Vec<u8>>) -> Cmd {
        self.stdin = Some(bytes.into());
        self
    }
}

impl From<&str> for Cmd {
    fn from(script: &str) -> Cmd {
        Cmd::new(script)
    }
}

impl From<String> for Cmd {
    fn from(script: String) -> Cmd {
        Cmd::new(script)
    }
}

/// What a call asks for below the host's limits; None is the host's default.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Limits {
    pub time: Option<Duration>,
    /// Per stream.
    pub output_bytes: Option<usize>,
}

impl Limits {
    pub fn time(d: Duration) -> Limits {
        Limits {
            time: Some(d),
            output_bytes: None,
        }
    }
}

/// How a command ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Exit {
    Status(u8),
    Signal(u8),
    TimedOut,
    Interrupted,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Output {
    pub exit: Exit,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// A stream went past its cap; the rest of it was dropped.
    pub truncated: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stream {
    Stdout,
    Stderr,
}

pub(crate) fn user_of(who: Who) -> User {
    User::Name(
        match who {
            Who::User => "user",
            Who::Root => "root",
        }
        .into(),
    )
}

/// `exit {code}: {reason}`, a machine's end as the errors say it.
pub(crate) fn end_reason(exit: &MachineExit) -> String {
    format!("exit {}: {}", exit.code, exit.reason)
}

/// The command's time limit: the host's default, or the call's when it is within the max.
pub(crate) fn time_limit(limits: &Limits, cfg: &Config) -> Result<Duration, Error> {
    let Some(limit) = limits.time else {
        return Ok(cfg.limits.default_time_limit);
    };
    if limit.is_zero() {
        return Err(Error::Other("a time limit must be above zero".into()));
    }
    if limit > cfg.limits.max_time_limit {
        return Err(Error::LimitReached(Limit::TimeLimit));
    }
    Ok(limit)
}

/// `[A-Za-z_][A-Za-z0-9_]*`: a name the shell can hold.
fn is_shell_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|b| b == b'_' || b.is_ascii_alphabetic())
        && bytes.all(|b| b == b'_' || b.is_ascii_alphanumeric())
}

/// The time limit of a command whose env and stdin pass the host's rules.
pub(crate) fn checked(cfg: &Config, cmd: &Cmd, limits: &Limits) -> Result<Duration, Error> {
    let limit = time_limit(limits, cfg)?;
    if let Some((name, _)) = cmd.env.iter().find(|(name, _)| !is_shell_name(name)) {
        return Err(Error::Other(format!(
            "env: {name} is not a shell variable name"
        )));
    }
    if cmd
        .stdin
        .as_ref()
        .is_some_and(|s| s.len() > cfg.limits.max_file_bytes)
    {
        return Err(Error::FileTooLarge);
    }
    Ok(limit)
}

/// The cap of each stream: the host's, or the call's when lower.
fn output_cap(limits: &Limits, cfg: &Config) -> usize {
    let max = cfg.limits.max_output_bytes;
    limits.output_bytes.map_or(max, |n| n.min(max))
}

/// Kills process group `pid` with a second exec as root. Blocks until it ran; a group that has
/// gone already is no error.
pub(crate) fn group_kill(machine: &Machine, pid: u32) -> Result<(), SessionError> {
    let kill = Command::new("/bin/sh")
        .args(["-c", GROUP_KILL, "sh"])
        .arg(pid.to_string())
        .user(User::Name("root".into()))
        .open_timeout(KILL_TIMEOUT)
        .run_timeout(KILL_TIMEOUT);
    machine.exec(&kill).map(drop)
}

pub(crate) fn kill_now(machine: &Machine, pid: u32, prefix: &str) {
    if let Err(e) = group_kill(machine, pid)
        && machine.wait_timeout(Duration::ZERO).is_none()
    {
        tracing::warn!(pid, "{prefix}: the group kill failed: {e}");
    }
}

/// Where a call runs: the handle's owner, the sandbox's slot and its machine.
pub(crate) struct Place<'a> {
    pub(crate) owner: &'a Owner,
    pub(crate) slot: &'a Arc<Slot>,
    pub(crate) machine: Machine,
}

impl Place<'_> {
    fn cfg(&self) -> &Config {
        &self.owner.inner.config
    }

    fn keeper(&self) -> &Keeper {
        &self.owner.inner.keeper
    }
}

/// A command admitted and spawned: its job, its guard, its pid and its streams.
pub(crate) struct Started {
    pub(crate) job: Arc<Job>,
    pub(crate) guard: EndGuard,
    pub(crate) pid: u32,
    pub(crate) io: Drive,
}

/// Admits `cmd` with its deadline from now (to the keeper), then spawns it on this thread.
fn start(
    at: &Place<'_>,
    cmd: &Command,
    stdin: Option<Vec<u8>>,
    limit: Duration,
) -> Result<Started, Error> {
    let cfg = at.cfg();
    #[cfg(test)]
    crate::testing::BEFORE_ADMIT.pass();
    let max = cfg.limits.max_running_per_sandbox;
    let job = at.owner.inner.admit(&at.owner.state, at.slot, max)?;
    let timer = at.keeper().deadline(Instant::now() + limit, &job);
    let guard = EndGuard::new(at.owner.clone(), job.clone(), timer);
    let mut process = job
        .machine
        .spawn(cmd)
        .map_err(|e| session_failed(&job.machine, e))?;
    let pid = process.pid();
    let io = Drive::new(&mut process, stdin);
    if let Some(pid) = job.begin(process) {
        end_later(job.clone(), pid);
    }
    Ok(Started {
        job,
        guard,
        pid,
        io,
    })
}

/// `SandboxEnded` once the machine shows its end within `MACHINE_END_WAIT`, else `otherwise`.
fn machine_ended(machine: &Machine, otherwise: Error) -> Error {
    match machine.wait_timeout(MACHINE_END_WAIT) {
        Some(exit) => Error::SandboxEnded(end_reason(&exit)),
        None => otherwise,
    }
}

fn ended_now(machine: &Machine) -> Option<Error> {
    let exit = machine.wait_timeout(Duration::ZERO)?;
    Some(Error::SandboxEnded(end_reason(&exit)))
}

pub(crate) fn session_failed(machine: &Machine, e: SessionError) -> Error {
    let text = Error::Other(format!("{}: {}", e.code.name(), e.message));
    if e.code == SessionCode::Econnaborted {
        return machine_ended(machine, text);
    }
    ended_now(machine).unwrap_or(text)
}

/// Wakes the thread that drives.
struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

/// Polls `poll` on this thread until it is ready, parked in between; its waker unparks the thread.
pub(crate) fn block_on<T>(mut poll: impl FnMut(&mut Context<'_>) -> Poll<T>) -> T {
    let waker = Waker::from(Arc::new(Unpark(thread::current())));
    let mut cx = Context::from_waker(&waker);
    loop {
        if let Poll::Ready(v) = poll(&mut cx) {
            return v;
        }
        thread::park();
    }
}

/// `block_on` until `deadline`: None once it has passed.
pub(crate) fn block_on_until<T>(
    deadline: Instant,
    mut poll: impl FnMut(&mut Context<'_>) -> Poll<T>,
) -> Option<T> {
    let waker = Waker::from(Arc::new(Unpark(thread::current())));
    let mut cx = Context::from_waker(&waker);
    loop {
        if let Poll::Ready(v) = poll(&mut cx) {
            return Some(v);
        }
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return None;
        }
        thread::park_timeout(left);
    }
}

/// Output kept up to a cap per stream; the rest is dropped.
pub(crate) struct Keep {
    pub(crate) out: Vec<u8>,
    pub(crate) err: Vec<u8>,
    caps: (usize, usize),
    pub(crate) truncated: bool,
}

impl Keep {
    pub(crate) fn new(caps: (usize, usize)) -> Keep {
        Keep {
            out: Vec::new(),
            err: Vec::new(),
            caps,
            truncated: false,
        }
    }

    pub(crate) fn take(&mut self, which: Stream, bytes: &[u8]) {
        let (buf, cap) = match which {
            Stream::Stdout => (&mut self.out, self.caps.0),
            Stream::Stderr => (&mut self.err, self.caps.1),
        };
        let take = bytes.len().min(cap.saturating_sub(buf.len()));
        buf.extend_from_slice(bytes.get(..take).unwrap_or_default());
        self.truncated |= take < bytes.len();
    }
}

/// The command's stdin: the call's bytes, then its end.
struct Input {
    writer: Option<StreamWriter>,
    data: Vec<u8>,
    at: usize,
}

impl Input {
    fn poll(&mut self, cx: &mut Context<'_>) {
        let Some(writer) = &mut self.writer else {
            return;
        };
        while let Some(rest) = self.data.get(self.at..).filter(|r| !r.is_empty()) {
            match writer.poll_write(cx, rest) {
                Poll::Ready(Ok(n)) => self.at += n,
                // The program stopped reading: the rest is dropped.
                Poll::Ready(Err(_)) => break,
                Poll::Pending => return,
            }
        }
        self.writer = None;
    }
}

/// Reads what `reader` has into `sink`; true at the stream's end.
fn pump(
    reader: &mut Option<StreamReader>,
    which: Stream,
    cx: &mut Context<'_>,
    scratch: &mut [u8],
    sink: &mut dyn FnMut(Stream, &[u8]),
) -> bool {
    let Some(r) = reader else {
        return true;
    };
    for _ in 0..READS_PER_POLL {
        match r.poll_read(cx, scratch) {
            // A failed stream ends too: the session's end tells why.
            Poll::Ready(Ok(0) | Err(_)) => {
                *reader = None;
                return true;
            }
            Poll::Ready(Ok(n)) => sink(which, scratch.get(..n).unwrap_or_default()),
            Poll::Pending => return false,
        }
    }
    cx.waker().wake_by_ref();
    false
}

/// A spawned command as its driver sees it: its stdin bytes and the streams not taken.
pub(crate) struct Drive {
    input: Input,
    pub(crate) out: Option<StreamReader>,
    pub(crate) err: Option<StreamReader>,
    scratch: Vec<u8>,
    end: Option<Result<End, SessionError>>,
}

impl Drive {
    /// Without `stdin` the input ends at once.
    fn new(process: &mut Process, stdin: Option<Vec<u8>>) -> Drive {
        let writer = process.stdin.take();
        Drive {
            input: Input {
                writer: writer.filter(|_| stdin.is_some()),
                data: stdin.unwrap_or_default(),
                at: 0,
            },
            out: process.stdout.take(),
            err: process.stderr.take(),
            scratch: Vec::new(),
            end: None,
        }
    }

    /// Drops the streams not taken: the rest of their output is discarded.
    pub(crate) fn discard(&mut self) {
        self.out = None;
        self.err = None;
    }

    /// Writes stdin and hands the streams' bytes to `sink`; the end, once both streams ended too.
    pub(crate) fn poll_end(
        &mut self,
        cx: &mut Context<'_>,
        job: &Job,
        sink: &mut dyn FnMut(Stream, &[u8]),
    ) -> Poll<Result<End, SessionError>> {
        self.input.poll(cx);
        if self.scratch.is_empty() && (self.out.is_some() || self.err.is_some()) {
            self.scratch = vec![0; READ_CHUNK];
        }
        let out = pump(&mut self.out, Stream::Stdout, cx, &mut self.scratch, sink);
        let err = pump(&mut self.err, Stream::Stderr, cx, &mut self.scratch, sink);
        if self.end.is_none()
            && let Poll::Ready(end) = job.poll_end(cx)
        {
            self.end = Some(end);
        }
        match &self.end {
            Some(end) if out && err => Poll::Ready(end.clone()),
            _ => Poll::Pending,
        }
    }
}

/// What a session's end says, unless it waits for the machine's end.
enum Said {
    Now(Result<Exit, Error>),
    Lost(Error),
}

fn said(end: &Result<End, SessionError>, machine: &Machine) -> Said {
    match end {
        Ok(End::Exited(n)) => Said::Now(Ok(Exit::Status(*n))),
        Ok(End::Signaled { signal, .. }) => Said::Now(Ok(Exit::Signal(*signal))),
        Ok(End::Closed) => Said::Now(Err(Error::Other("the command's session was closed".into()))),
        Ok(End::Lost) => Said::Lost(Error::Other("the command's session was lost".into())),
        Err(e) => {
            let text = Error::Other(format!("{}: {}", e.code.name(), e.message));
            if e.code == SessionCode::Econnaborted {
                return Said::Lost(text);
            }
            Said::Now(Err(ended_now(machine).unwrap_or(text)))
        }
    }
}

/// The answer: the machine's end wins, then a stop, then the command's own end (part 1's order).
fn settle(stop: Option<Stop>, said: Result<Exit, Error>) -> Result<Exit, Error> {
    match (stop, said) {
        (_, Err(Error::SandboxEnded(reason))) => Err(Error::SandboxEnded(reason)),
        (Some(Stop::TimedOut), _) => Ok(Exit::TimedOut),
        (Some(Stop::Interrupted), _) => Ok(Exit::Interrupted),
        (None, said) => said,
    }
}

/// The exit, waiting on this thread up to `MACHINE_END_WAIT` for a lost session's machine end.
pub(crate) fn exit_here(job: &Job, end: &Result<End, SessionError>) -> Result<Exit, Error> {
    let said = match said(end, &job.machine) {
        Said::Now(said) => said,
        Said::Lost(otherwise) => Err(machine_ended(&job.machine, otherwise)),
    };
    settle(job.stopped(), said)
}

/// A lost session's wait for its machine's end, polled: the exit wakes the poller, and a keeper
/// timer for the last poller's waker ends the wait.
pub(crate) struct LostWait {
    until: Instant,
    otherwise: Error,
    /// The waker the keeper wakes at `until`.
    armed: Option<Waker>,
}

impl LostWait {
    fn new(until: Instant, otherwise: Error) -> LostWait {
        LostWait {
            until,
            otherwise,
            armed: None,
        }
    }

    fn poll(&mut self, cx: &mut Context<'_>, machine: &Machine, keeper: &Keeper) -> Poll<Error> {
        if let Poll::Ready(exit) = machine.poll_wait(cx) {
            return Poll::Ready(Error::SandboxEnded(end_reason(&exit)));
        }
        if Instant::now() >= self.until {
            return Poll::Ready(self.otherwise.clone());
        }
        // A poll from another task (the handle moved) arms the timer for that task too.
        if !self.armed.as_ref().is_some_and(|w| w.will_wake(cx.waker())) {
            keeper.wake_at(self.until, cx.waker().clone());
            self.armed = Some(cx.waker().clone());
        }
        Poll::Pending
    }
}

/// The exit, polled: a lost session waits in `lost` for its machine's end.
pub(crate) fn poll_exit(
    job: &Job,
    end: &Result<End, SessionError>,
    lost: &mut Option<LostWait>,
    cx: &mut Context<'_>,
    keeper: &Keeper,
) -> Poll<Result<Exit, Error>> {
    let said = match said(end, &job.machine) {
        Said::Now(said) => said,
        Said::Lost(otherwise) => {
            let wait = lost
                .get_or_insert_with(|| LostWait::new(Instant::now() + MACHINE_END_WAIT, otherwise));
            Err(ready!(wait.poll(cx, &job.machine, keeper)))
        }
    };
    Poll::Ready(settle(job.stopped(), said))
}

/// Starts `cmd` in its user's shell state and drives it to its end on this thread.
fn drive_here(
    at: &Place<'_>,
    cmd: Cmd,
    limit: Duration,
    sink: &mut dyn FnMut(Stream, &[u8]),
) -> Result<Exit, Error> {
    let wrapped = shell::wrapped(&cmd, &at.cfg().guest_state_dir);
    let Started {
        job,
        guard: _guard,
        mut io,
        ..
    } = start(at, &wrapped, cmd.stdin, limit)?;
    let end = block_on(|cx| io.poll_end(cx, &job, sink));
    exit_here(&job, &end)
}

/// Runs `cmd` to its end, its time limit or an interrupt on this thread, keeping up to the
/// output cap of each stream.
pub(crate) fn run(at: &Place<'_>, cmd: Cmd, limits: Limits) -> Result<Output, Error> {
    let limit = checked(at.cfg(), &cmd, &limits)?;
    let cap = output_cap(&limits, at.cfg());
    let mut keep = Keep::new((cap, cap));
    let exit = drive_here(at, cmd, limit, &mut |which, bytes| keep.take(which, bytes))?;
    Ok(Output {
        exit,
        truncated: keep.truncated,
        stdout: keep.out,
        stderr: keep.err,
    })
}

/// `run`, handing each chunk to `on_output` on this thread as it comes.
pub(crate) fn run_with(
    at: &Place<'_>,
    cmd: Cmd,
    limits: Limits,
    on_output: &mut dyn FnMut(Stream, &[u8]),
) -> Result<Exit, Error> {
    let limit = checked(at.cfg(), &cmd, &limits)?;
    drive_here(at, cmd, limit, on_output)
}

/// Starts `cmd` and returns at once; the keeper holds its time limit.
pub(crate) fn spawn(at: &Place<'_>, cmd: Cmd, limits: Limits) -> Result<Running, Error> {
    let cfg = at.cfg();
    let limit = checked(cfg, &cmd, &limits)?;
    let cap = output_cap(&limits, cfg);
    let wrapped = shell::wrapped(&cmd, &cfg.guest_state_dir);
    let started = start(at, &wrapped, cmd.stdin, limit)?;
    Ok(Running::new(at.owner.clone(), started, cap))
}

/// Stops every command of the sandbox as `Interrupted`; how many were running.
pub(crate) fn interrupt(slot: &Slot) -> u32 {
    let mut count = 0u32;
    for job in slot.jobs() {
        if stop(&job, Stop::Interrupted) {
            count = count.saturating_add(1);
        }
    }
    count
}

/// Runs a file command under the default time limit; its stdout, kept up to
/// `max_file_bytes + 1` when `read`. A non-zero exit is `FileError(stderr)`.
fn file_command(
    at: &Place<'_>,
    cmd: Command,
    stdin: Option<Vec<u8>>,
    read: bool,
) -> Result<Vec<u8>, Error> {
    let cfg = at.cfg();
    let Started {
        job,
        guard: _guard,
        mut io,
        ..
    } = start(at, &cmd, stdin, cfg.limits.default_time_limit)?;
    let max = cfg.limits.max_file_bytes;
    let (out_cap, watch) = if read {
        (max.saturating_add(1), Some(max))
    } else {
        (0, None)
    };
    let mut keep = Keep::new((out_cap, cfg.limits.max_output_bytes));
    let end = block_on(|cx| {
        let end = io.poll_end(cx, &job, &mut |which, bytes| keep.take(which, bytes));
        if watch.is_some_and(|max| keep.out.len() > max) {
            return Poll::Ready(None);
        }
        end.map(Some)
    });
    let Some(end) = end else {
        // Past the cap: the rest is not read.
        if let Some(pid) = job.claim_kill() {
            kill_now(&job.machine, pid, &job.prefix);
        }
        job.hang_up();
        return Err(Error::FileTooLarge);
    };
    match exit_here(&job, &end)? {
        Exit::Status(0) => Ok(keep.out),
        Exit::Status(n) => Err(file_error(&keep.err, format!("exit status {n}"))),
        Exit::Signal(n) => Err(file_error(&keep.err, format!("signal {n}"))),
        Exit::TimedOut => Err(Error::FileError("timed out".into())),
        Exit::Interrupted => Err(Error::FileError("interrupted".into())),
    }
}

/// `FileError` with the command's stderr, or `otherwise` when it said nothing.
fn file_error(stderr: &[u8], otherwise: String) -> Error {
    let text = String::from_utf8_lossy(stderr);
    let text = text.trim();
    Error::FileError(if text.is_empty() {
        otherwise
    } else {
        text.into()
    })
}

/// Writes `data` to `path` (from the user's home when relative) with `cat`.
pub(crate) fn write_file(at: &Place<'_>, path: &str, data: &[u8], who: Who) -> Result<(), Error> {
    if data.len() > at.cfg().limits.max_file_bytes {
        return Err(Error::FileTooLarge);
    }
    let cmd = Command::new("/bin/sh")
        .args(["-c", r#"cat > "$1""#, "sh", path])
        .user(user_of(who));
    file_command(at, cmd, Some(data.to_vec()), false).map(drop)
}

/// Reads `path` (from the user's home when relative) with `cat`, up to `max_file_bytes`.
pub(crate) fn read_file(at: &Place<'_>, path: &str, who: Who) -> Result<Vec<u8>, Error> {
    let cmd = Command::new("/bin/cat")
        .args(["--", path])
        .user(user_of(who));
    file_command(at, cmd, None, true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_time_limit_is_the_default_or_within_the_max() {
        let mut cfg = Config::default();
        cfg.limits.default_time_limit = Duration::from_secs(7);
        cfg.limits.max_time_limit = Duration::from_secs(9);
        let secs = Duration::from_secs;
        assert_eq!(time_limit(&Limits::default(), &cfg), Ok(secs(7)));
        assert_eq!(time_limit(&Limits::time(secs(9)), &cfg), Ok(secs(9)));
        assert_eq!(
            time_limit(&Limits::time(secs(10)), &cfg),
            Err(Error::LimitReached(Limit::TimeLimit))
        );
        assert!(matches!(
            time_limit(&Limits::time(Duration::ZERO), &cfg),
            Err(Error::Other(_))
        ));
    }

    #[test]
    fn env_names_and_stdin_follow_the_hosts_rules() {
        let mut cfg = Config::default();
        cfg.limits.max_file_bytes = 4;
        for good in ["A", "_", "a_1", "_9Z"] {
            assert!(is_shell_name(good), "{good}");
        }
        for bad in ["", "1A", "A-B", "A B", "é", "A="] {
            assert!(!is_shell_name(bad), "{bad}");
        }
        let cmd = Cmd::new("true").env("OK", "1").env("1A", "v");
        assert_eq!(
            checked(&cfg, &cmd, &Limits::default()),
            Err(Error::Other("env: 1A is not a shell variable name".into()))
        );
        let ok = Cmd::new("true").stdin(vec![0; 4]);
        assert!(checked(&cfg, &ok, &Limits::default()).is_ok());
        let big = Cmd::new("true").stdin(vec![0; 5]);
        assert_eq!(
            checked(&cfg, &big, &Limits::default()),
            Err(Error::FileTooLarge)
        );
    }

    #[test]
    fn the_end_order_is_part_1s() {
        let ended = || Err(Error::SandboxEnded("exit 0: halt".into()));
        let closed = || Err(Error::Other("the command's session was closed".into()));
        let cases = [
            (Some(Stop::TimedOut), ended(), ended()),
            (None, ended(), ended()),
            (
                Some(Stop::TimedOut),
                Ok(Exit::Signal(9)),
                Ok(Exit::TimedOut),
            ),
            (Some(Stop::Interrupted), closed(), Ok(Exit::Interrupted)),
            (
                Some(Stop::Interrupted),
                Ok(Exit::Status(0)),
                Ok(Exit::Interrupted),
            ),
            (None, Ok(Exit::Status(3)), Ok(Exit::Status(3))),
            (None, closed(), closed()),
        ];
        for (stop, said, want) in cases {
            assert_eq!(settle(stop, said.clone()), want, "{stop:?} {said:?}");
        }
    }

    #[test]
    fn keep_holds_each_stream_to_its_cap() {
        let mut keep = Keep::new((3, 1));
        keep.take(Stream::Stdout, b"ab");
        assert!(!keep.truncated);
        keep.take(Stream::Stdout, b"cd");
        keep.take(Stream::Stderr, b"xy");
        assert_eq!(
            (keep.out, keep.err, keep.truncated),
            (b"abc".to_vec(), b"x".to_vec(), true)
        );
    }

    #[derive(Default)]
    struct Count(std::sync::atomic::AtomicUsize);

    impl Wake for Count {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        }
    }

    /// A lost session's wait polled by one task, then by another (a `Running` moved between tasks).
    #[test]
    fn a_lost_wait_wakes_its_last_poller_at_its_bound() {
        let Some(cfg) = crate::testing::config() else {
            return;
        };
        let _serial = crate::testing::serial();
        let sbs = crate::Sandboxes::new(cfg).unwrap();
        sbs.open("a").unwrap();
        let inner = &sbs.inner;
        let (_, machine) = inner.running(&inner.default_owner, "a").unwrap();
        let until = Instant::now() + Duration::from_millis(200);
        let mut wait = LostWait::new(until, Error::Other("lost".into()));
        let (first, second) = (Arc::new(Count::default()), Arc::new(Count::default()));
        for count in [&first, &second] {
            let waker = Waker::from(count.clone());
            let polled = wait.poll(&mut Context::from_waker(&waker), &machine, &inner.keeper);
            assert!(polled.is_pending());
        }
        let woken = || second.0.load(std::sync::atomic::Ordering::SeqCst);
        let end = Instant::now() + Duration::from_secs(5);
        while woken() == 0 && Instant::now() < end {
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(woken(), 1, "the second poller is never woken");
        sbs.shutdown();
    }

    #[test]
    fn the_handles_cross_threads() {
        fn send<T: Send>() {}
        fn shared<T: Send + Sync>() {}
        send::<Running>();
        send::<crate::OutputStream>();
        send::<crate::Guard>();
        shared::<Job>();
        shared::<crate::Sandboxes>();
        shared::<crate::Sandbox>();
        shared::<crate::Owner>();
    }
}
