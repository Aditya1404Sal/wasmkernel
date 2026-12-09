// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Commands and files in a sandbox: the call's types, the job and its guard, the poll driver run on
//! the caller's thread, and the group kill.

use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};
use std::time::{Duration, Instant};

use wasmkernel::{
    Command, End, Exit as MachineExit, Machine, Process, SessionCode, SessionError, StreamReader,
    StreamWriter, User,
};

use crate::config::Config;
use crate::error::{Error, Limit};
use crate::shell;
use crate::slot::Slot;

/// How long a lost session waits for its machine's end to show.
const MACHINE_END_WAIT: Duration = Duration::from_secs(3);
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

/// One command: a script run by `/bin/sh` in its user's shell state.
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

fn kill_now(machine: &Machine, pid: u32, prefix: &str) {
    if let Err(e) = group_kill(machine, pid)
        && machine.wait_timeout(Duration::ZERO).is_none()
    {
        tracing::warn!(pid, "{prefix}: the group kill failed: {e}");
    }
}

/// `kill_now` on a `wks-job` thread; never waits.
fn kill_later(machine: Machine, pid: u32, prefix: Arc<str>) {
    let shown = prefix.clone();
    let spawned = thread::Builder::new()
        .name("wks-job".into())
        .spawn(move || kill_now(&machine, pid, &prefix));
    if let Err(e) = spawned {
        tracing::warn!(pid, "{shown}: no thread for a group kill: {e}");
    }
}

/// A command in its sandbox's job table.
pub(crate) struct Job {
    id: u64,
    machine: Machine,
    progress: Mutex<Progress>,
}

#[derive(Default)]
struct Progress {
    /// Known once the spawn returned.
    pid: Option<u32>,
    ended: bool,
    /// Every handle that could see it went away.
    abandoned: bool,
}

/// What the spawn does once it knows the pid.
enum Begin {
    Go,
    /// Abandoned during the spawn: kill the group now.
    Kill,
}

impl Job {
    pub(crate) fn new(id: u64, machine: Machine) -> Job {
        Job {
            id,
            machine,
            progress: Mutex::new(Progress::default()),
        }
    }

    pub(crate) fn id(&self) -> u64 {
        self.id
    }

    fn progress(&self) -> MutexGuard<'_, Progress> {
        self.progress.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn started(&self, pid: u32) -> Begin {
        let mut p = self.progress();
        p.pid = Some(pid);
        if p.abandoned { Begin::Kill } else { Begin::Go }
    }

    fn end(&self) {
        self.progress().ended = true;
    }

    /// The pid to kill, if the command runs.
    fn abandon(&self) -> Option<u32> {
        let mut p = self.progress();
        p.abandoned = true;
        p.pid.filter(|_| !p.ended)
    }
}

/// Kills the command's group if the last holder goes before its end; takes it out of the table.
pub(crate) struct EndGuard {
    slot: Arc<Slot>,
    job: Arc<Job>,
}

impl Drop for EndGuard {
    fn drop(&mut self) {
        if let Some(pid) = self.job.abandon() {
            kill_later(self.job.machine.clone(), pid, self.slot.prefix().clone());
        }
        self.slot.dismiss(self.job.id());
    }
}

/// The spawn; an abandon by the time the pid is known kills the group at once.
fn spawn(job: &Job, cmd: &Command, prefix: &str) -> Result<Process, Error> {
    match job.machine.spawn(cmd) {
        Ok(process) => {
            if let Begin::Kill = job.started(process.pid()) {
                kill_now(&job.machine, process.pid(), prefix);
            }
            Ok(process)
        }
        Err(e) => Err(session_failed(&job.machine, e)),
    }
}

/// `SandboxEnded` once the machine shows its end within `MACHINE_END_WAIT`, else `otherwise`.
fn machine_ended(machine: &Machine, otherwise: Error) -> Error {
    match machine.wait_timeout(MACHINE_END_WAIT) {
        Some(exit) => Error::SandboxEnded(end_reason(&exit)),
        None => otherwise,
    }
}

fn session_failed(machine: &Machine, e: SessionError) -> Error {
    let text = Error::Other(format!("{}: {}", e.code.name(), e.message));
    if e.code == SessionCode::Econnaborted {
        return machine_ended(machine, text);
    }
    match machine.wait_timeout(Duration::ZERO) {
        Some(exit) => Error::SandboxEnded(end_reason(&exit)),
        None => text,
    }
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

/// One output stream, kept up to a cap; the rest is read and dropped.
struct Collect {
    reader: Option<StreamReader>,
    buf: Vec<u8>,
    cap: usize,
    truncated: bool,
}

impl Collect {
    fn new(reader: Option<StreamReader>, cap: usize) -> Collect {
        Collect {
            reader,
            buf: Vec::new(),
            cap,
            truncated: false,
        }
    }

    /// Reads what is there; true at the stream's end.
    fn poll(&mut self, cx: &mut Context<'_>, scratch: &mut [u8]) -> bool {
        let Collect {
            reader,
            buf,
            cap,
            truncated,
        } = self;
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
                Poll::Ready(Ok(n)) => {
                    let bytes = scratch.get(..n).unwrap_or_default();
                    let take = bytes.len().min(cap.saturating_sub(buf.len()));
                    buf.extend_from_slice(bytes.get(..take).unwrap_or_default());
                    *truncated |= take < bytes.len();
                }
                Poll::Pending => return false,
            }
        }
        cx.waker().wake_by_ref();
        false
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

/// A spawned command, driven by polls: its input, its output and its end.
struct Drive {
    watch: Option<usize>,
    process: Process,
    input: Input,
    out: Collect,
    err: Collect,
    scratch: Vec<u8>,
    end: Option<Result<End, SessionError>>,
}

impl Drive {
    /// Without `stdin` the input ends at once. `watch`: the stdout size past which the drive ends
    /// at once (`over`).
    fn new(
        mut process: Process,
        stdin: Option<Vec<u8>>,
        caps: (usize, usize),
        watch: Option<usize>,
    ) -> Drive {
        let writer = process.stdin.take();
        let input = Input {
            writer: writer.filter(|_| stdin.is_some()),
            data: stdin.unwrap_or_default(),
            at: 0,
        };
        let out = Collect::new(process.stdout.take(), caps.0);
        let err = Collect::new(process.stderr.take(), caps.1);
        Drive {
            watch,
            process,
            input,
            out,
            err,
            scratch: vec![0; READ_CHUNK],
            end: None,
        }
    }

    /// Stdout went past the watched size.
    fn over(&self) -> bool {
        self.watch.is_some_and(|max| self.out.buf.len() > max)
    }

    /// The end, once both collected streams have ended too.
    fn poll_end(&mut self, cx: &mut Context<'_>) -> Poll<Result<End, SessionError>> {
        self.input.poll(cx);
        let out = self.out.poll(cx, &mut self.scratch);
        let err = self.err.poll(cx, &mut self.scratch);
        if self.over() {
            return Poll::Ready(Ok(End::Closed));
        }
        if self.end.is_none()
            && let Poll::Ready(end) = self.process.poll_wait(cx)
        {
            self.end = Some(end);
        }
        match &self.end {
            Some(end) if out && err => Poll::Ready(end.clone()),
            _ => Poll::Pending,
        }
    }
}

fn exit_of_end(end: Result<End, SessionError>, machine: &Machine) -> Result<Exit, Error> {
    match end {
        Ok(End::Exited(n)) => Ok(Exit::Status(n)),
        Ok(End::Signaled { signal, .. }) => Ok(Exit::Signal(signal)),
        Ok(End::Closed) => Err(Error::Other("the command's session was closed".into())),
        Ok(End::Lost) => {
            let lost = Error::Other("the command's session was lost".into());
            Err(machine_ended(machine, lost))
        }
        Err(e) => Err(session_failed(machine, e)),
    }
}

/// Runs `cmd` to its end on this thread, keeping up to the output cap of each stream.
pub(crate) fn run(
    slot: &Arc<Slot>,
    machine: Machine,
    cfg: &Config,
    cmd: Cmd,
    limits: Limits,
) -> Result<Output, Error> {
    checked(cfg, &cmd, &limits)?;
    let job = slot.admit(cfg.limits.max_running_per_sandbox, machine)?;
    let _guard = EndGuard {
        slot: slot.clone(),
        job: job.clone(),
    };
    let wrapped = shell::wrapped(&cmd, &cfg.guest_state_dir);
    let process = spawn(&job, &wrapped, slot.prefix())?;
    let max = cfg.limits.max_output_bytes;
    let cap = limits.output_bytes.map_or(max, |n| n.min(max));
    let mut drive = Drive::new(process, cmd.stdin, (cap, cap), None);
    let end = block_on(|cx| drive.poll_end(cx));
    let exit = exit_of_end(end, &job.machine);
    job.end();
    let Drive { out, err, .. } = drive;
    Ok(Output {
        exit: exit?,
        truncated: out.truncated || err.truncated,
        stdout: out.buf,
        stderr: err.buf,
    })
}

/// Runs a file command; its stdout, kept up to `max_file_bytes + 1` when `read`. A non-zero exit
/// is `FileError(stderr)`.
fn file_command(
    slot: &Arc<Slot>,
    machine: Machine,
    cfg: &Config,
    cmd: Command,
    stdin: Option<Vec<u8>>,
    read: bool,
) -> Result<Vec<u8>, Error> {
    let job = slot.admit(cfg.limits.max_running_per_sandbox, machine)?;
    let _guard = EndGuard {
        slot: slot.clone(),
        job: job.clone(),
    };
    let process = spawn(&job, &cmd, slot.prefix())?;
    let pid = process.pid();
    let max = cfg.limits.max_file_bytes;
    let (out_cap, watch) = if read {
        (max.saturating_add(1), Some(max))
    } else {
        (0, None)
    };
    let mut drive = Drive::new(
        process,
        stdin,
        (out_cap, cfg.limits.max_output_bytes),
        watch,
    );
    let end = block_on(|cx| drive.poll_end(cx));
    if drive.over() {
        kill_now(&job.machine, pid, slot.prefix());
        drive.process.close();
        job.end();
        return Err(Error::FileTooLarge);
    }
    let exit = exit_of_end(end, &job.machine);
    job.end();
    match exit? {
        Exit::Status(0) => Ok(drive.out.buf),
        Exit::Status(n) => Err(file_error(&drive.err.buf, format!("exit status {n}"))),
        Exit::Signal(n) => Err(file_error(&drive.err.buf, format!("signal {n}"))),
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
pub(crate) fn write_file(
    slot: &Arc<Slot>,
    machine: Machine,
    cfg: &Config,
    path: &str,
    data: &[u8],
    who: Who,
) -> Result<(), Error> {
    if data.len() > cfg.limits.max_file_bytes {
        return Err(Error::FileTooLarge);
    }
    let cmd = Command::new("/bin/sh")
        .args(["-c", r#"cat > "$1""#, "sh", path])
        .user(user_of(who));
    file_command(slot, machine, cfg, cmd, Some(data.to_vec()), false).map(drop)
}

/// Reads `path` (from the user's home when relative) with `cat`, up to `max_file_bytes`.
pub(crate) fn read_file(
    slot: &Arc<Slot>,
    machine: Machine,
    cfg: &Config,
    path: &str,
    who: Who,
) -> Result<Vec<u8>, Error> {
    let cmd = Command::new("/bin/cat")
        .args(["--", path])
        .user(user_of(who));
    file_command(slot, machine, cfg, cmd, None, true)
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
}
