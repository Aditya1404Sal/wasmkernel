// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Host commands: one guest process that runs a command of the host, over kwcmd's frames (port 1020).

use crate::chanloop::{ChanApi, LoopParts, Request};
use crate::cpu::panic_text;
use crate::disk::Log;
use crate::guestrun::{ExecOutcome, GuestRuns, Op, RunId};
use crate::limits::ChannelLimits;
use crate::mounts::{Gate, KWBOX, exit_text, last_line, split_errno};
use crate::netstack::escape;
use crate::stream::{Completer, PipeEnd, WakeFn};
use crate::tty::{Cmd, End, F_CRITICAL, Frame, FrameParser, SessionCode};
use crate::tty::{T_DATA, T_EOF, T_ERROR, T_EXIT, T_STDERR, encode_frame, signal_name};
use crate::vsockapi::{ConnSink, RawParts, VsockStream};
use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::io::{self, Read, Write};
use std::net::Shutdown;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread;
use std::time::{Duration, Instant};

pub(crate) const CMD_PORT: u32 = 1020;
const CMD_VERSION_MIN: u16 = 1;
const MAX_WRITE: usize = 16_384;
const T_START: u8 = 1;
const T_STDIN: u8 = 9;
const T_ARG: u8 = 10;
const T_ENV: u8 = 11;
const START_SIZE: usize = 20;
/// How long a call's sync may take by default.
const DEFAULT_TIMEOUT: Duration = Duration::from_secs(30);
/// The same for the machine's own commands.
const BOOT_TIMEOUT: Duration = Duration::from_secs(120);
/// A run's thread: its handler's stack is the embedder's, so give it room.
const RUN_STACK: usize = 2 << 20;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// A host command: the embedder's blocking code, run once per guest process on a thread of its own.
pub trait CommandHandler: Send + Sync {
    fn run(&self, ctx: &mut CommandContext) -> Result<CommandExit, CommandFailure>;
}

impl<F> CommandHandler for F
where
    F: Fn(&mut CommandContext) -> Result<CommandExit, CommandFailure> + Send + Sync,
{
    fn run(&self, ctx: &mut CommandContext) -> Result<CommandExit, CommandFailure> {
        self(ctx)
    }
}

/// What a failed handler returns; its text goes to the guest's stderr.
pub type CommandFailure = Box<dyn std::error::Error + Send + Sync>;

/// How a command ends the guest process.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommandExit {
    /// An exit status.
    Status(u8),
    /// Bytes for stdout, then status 0.
    Output(Vec<u8>),
    /// Death by a signal ("TERM" or "SIGTERM", one of the 30 names).
    Signal(String),
}

/// Which of the guest process's stdio are terminals.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ttys {
    pub stdin: bool,
    pub stdout: bool,
    pub stderr: bool,
}

/// What a command gets: the guest process that runs it.
pub struct CommandContext {
    pub name: String,
    pub args: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub cwd: String,
    pub pid: u32,
    pub uid: u32,
    pub gid: u32,
    pub ttys: Ttys,
    pub rows: u16,
    pub cols: u16,
    stdin: CommandInput,
    out: Arc<Wire>,
    gone: Gone,
}

impl CommandContext {
    /// The guest process's stdin; the guest reads its own stdin only as this is read.
    pub fn stdin(&mut self) -> &mut CommandInput {
        &mut self.stdin
    }

    pub fn stdout(&self) -> CommandOutput {
        self.output(T_DATA)
    }

    pub fn stderr(&self) -> CommandOutput {
        self.output(T_STDERR)
    }

    fn output(&self, kind: u8) -> CommandOutput {
        CommandOutput {
            wire: self.out.clone(),
            kind,
            name: Arc::from(self.name.as_str()),
            gone: self.gone.clone(),
        }
    }

    /// True once the guest process is gone (killed, Ctrl-C, a closed pipe, the machine ended).
    pub fn is_gone(&self) -> bool {
        self.gone.is_set()
    }

    /// Waits until the guest process is gone (true) or the timeout passes (false).
    pub fn wait_gone(&self, timeout: Option<Duration>) -> bool {
        self.gone.wait(timeout)
    }
}

/// A flag set once, with waiters.
#[derive(Clone, Default)]
pub(crate) struct Gone(Arc<(Mutex<bool>, Condvar)>);

impl Gone {
    pub(crate) fn set(&self) {
        *lock(&self.0.0) = true;
        self.0.1.notify_all();
    }

    pub(crate) fn is_set(&self) -> bool {
        *lock(&self.0.0)
    }

    /// True once set; false when the timeout passes first. None waits for ever.
    pub(crate) fn wait(&self, timeout: Option<Duration>) -> bool {
        let g = lock(&self.0.0);
        match timeout {
            None => *self
                .0
                .1
                .wait_while(g, |s| !*s)
                .unwrap_or_else(|e| e.into_inner()),
            Some(t) => {
                *self
                    .0
                    .1
                    .wait_timeout_while(g, t, |s| !*s)
                    .unwrap_or_else(|e| e.into_inner())
                    .0
            }
        }
    }
}

/// The write half: every frame goes out whole under the lock, so stdout and stderr never interleave inside one.
struct Wire(Mutex<Box<dyn Write + Send>>);

impl Wire {
    fn frame(&self, kind: u8, payload: &[u8]) -> io::Result<()> {
        let f = encode_frame(kind, 0, payload);
        let mut w = lock(&self.0);
        w.write_all(&f)?;
        w.flush()
    }

    /// The payload in frames of at most MAX_WRITE.
    fn chunks(&self, kind: u8, data: &[u8]) -> io::Result<()> {
        data.chunks(MAX_WRITE).try_for_each(|c| self.frame(kind, c))
    }
}

fn gone_error(name: &str) -> io::Error {
    io::Error::new(
        io::ErrorKind::BrokenPipe,
        format!("{name}: the guest process is gone"),
    )
}

/// The guest's stdout or stderr as a blocking writer.
#[derive(Clone)]
pub struct CommandOutput {
    wire: Arc<Wire>,
    kind: u8,
    name: Arc<str>,
    gone: Gone,
}

impl Write for CommandOutput {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.gone.is_set() {
            return Err(gone_error(&self.name));
        }
        self.wire.chunks(self.kind, buf).map_err(|_| {
            self.gone.set();
            gone_error(&self.name)
        })?;
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Reads frames from the guest, however the stream is chunked.
struct FrameReader {
    input: Box<dyn Read + Send>,
    parser: FrameParser,
    eof: bool,
}

impl FrameReader {
    /// The next whole frame, or None at the end of the stream.
    fn next(&mut self) -> Option<Frame> {
        loop {
            if let Some(f) = self.parser.next() {
                return Some(f);
            }
            if self.eof {
                return None;
            }
            let mut b = [0u8; 16_384];
            match self.input.read(&mut b) {
                Ok(0) => self.eof = true,
                Ok(n) => self.parser.push(&b[..n]),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(_) => self.eof = true,
            }
        }
    }
}

/// The guest's stdin as a blocking reader: each read that needs bytes asks the guest for one.
pub struct CommandInput {
    reader: FrameReader,
    /// The DATA payload being read, and where its unread bytes start (a read moves none).
    left: Vec<u8>,
    left_at: usize,
    ended: bool,
    wire: Arc<Wire>,
    name: Arc<str>,
    gone: Gone,
}

impl CommandInput {
    /// The DATA payload being read and how much of it was read.
    #[cfg(test)]
    fn left_parts(&self) -> (usize, usize) {
        (self.left.len(), self.left_at)
    }
}

impl Read for CommandInput {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.gone.is_set() {
            return Err(gone_error(&self.name));
        }
        if buf.is_empty() {
            return Ok(0);
        }
        if self.left_at == self.left.len() {
            if self.ended {
                return Ok(0);
            }
            if self.wire.frame(T_STDIN, &[]).is_err() {
                self.gone.set();
                return Err(gone_error(&self.name));
            }
            loop {
                match self.reader.next() {
                    None => {
                        self.ended = true;
                        return Ok(0);
                    }
                    Some(f) if f.kind == T_EOF => {
                        self.ended = true;
                        return Ok(0);
                    }
                    Some(f) if f.kind == T_DATA && !f.payload.is_empty() => {
                        (self.left, self.left_at) = (f.payload, 0);
                        break;
                    }
                    Some(_) => {}
                }
            }
        }
        let rest = &self.left[self.left_at..];
        let n = buf.len().min(rest.len());
        buf[..n].copy_from_slice(&rest[..n]);
        self.left_at += n;
        Ok(n)
    }
}

/// Why a command call failed; the codes are Node's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommandCode {
    Enodev,
    Enoent,
    Einval,
    Eaddrinuse,
    Etimedout,
    Econnaborted,
    Eremote,
}

impl CommandCode {
    pub fn name(&self) -> &'static str {
        match self {
            CommandCode::Enodev => "ENODEV",
            CommandCode::Enoent => "ENOENT",
            CommandCode::Einval => "EINVAL",
            CommandCode::Eaddrinuse => "EADDRINUSE",
            CommandCode::Etimedout => "ETIMEDOUT",
            CommandCode::Econnaborted => "ECONNABORTED",
            CommandCode::Eremote => "EREMOTE",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct CommandError {
    pub code: CommandCode,
    pub message: String,
}

impl std::fmt::Display for CommandError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for CommandError {}

/// What the caller does with the connection after `serve_command`.
pub(crate) enum Served {
    /// Half-close: everything was sent.
    Done,
    /// Reset: the guest sent no usable start.
    Reset,
}

/// A JSON string literal, as JSON.stringify writes it.
fn json_quote(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\u{8}' => o.push_str("\\b"),
            '\u{c}' => o.push_str("\\f"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// Node's rule (kwcmd.c valid_name()): 1 to 64 of letters, digits and `. _ + -`, not starting with `.` or `-`, not kwcmd or kwbox.
pub(crate) fn check_command_name(name: &str) -> Result<(), CommandError> {
    let b = name.as_bytes();
    let ok = (1..=64).contains(&b.len())
        && b.iter()
            .all(|c| c.is_ascii_alphanumeric() || b"._+-".contains(c))
        && !matches!(b[0], b'.' | b'-')
        && name != "kwcmd"
        && name != "kwbox";
    if ok {
        return Ok(());
    }
    Err(CommandError {
        code: CommandCode::Einval,
        message: format!(
            "command name {}: 1 to 64 letters, digits, \".\", \"_\", \"+\" or \"-\", not starting with \".\" or \"-\", and not \"kwcmd\" or \"kwbox\"",
            json_quote(name)
        ),
    })
}

fn u16_at(b: &[u8], i: usize) -> u16 {
    b.get(i..i + 2)
        .map_or(0, |s| u16::from_le_bytes([s[0], s[1]]))
}

fn u32_at(b: &[u8], i: usize) -> u32 {
    b.get(i..i + 4)
        .map_or(0, |s| u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

/// Serves one guest process: reads its frames up to START, runs the handler on this thread, relays, sends EXIT.
pub(crate) fn serve_command(
    input: Box<dyn Read + Send>,
    output: Box<dyn Write + Send>,
    gone: &Gone,
    lookup: &dyn Fn(&str) -> Option<Arc<dyn CommandHandler>>,
    arg_cap: usize,
    log: &Log,
) -> Served {
    let wire = Arc::new(Wire(Mutex::new(output)));
    let mut reader = FrameReader {
        input,
        parser: FrameParser::default(),
        eof: false,
    };
    let mut argv: Vec<String> = Vec::new();
    let mut env: BTreeMap<String, String> = BTreeMap::new();
    let mut used = 0usize;
    let mut start: Option<Vec<u8>> = None;
    while let Some(f) = reader.next() {
        match f.kind {
            T_START => {
                start = Some(f.payload);
                break;
            }
            T_ARG | T_ENV => {}
            _ if f.flags & F_CRITICAL != 0 => break,
            _ => {}
        }
        // One more byte per frame bounds the count of empty ones; skipped frames count too.
        used = used.saturating_add(f.payload.len() + 1);
        if used > arg_cap {
            let _ = wire.frame(
                T_ERROR,
                format!("the arguments and environment are over {arg_cap} bytes").as_bytes(),
            );
            return Served::Done;
        }
        if f.kind == T_ARG || f.kind == T_ENV {
            let text = String::from_utf8_lossy(&f.payload).into_owned();
            if f.kind == T_ARG {
                argv.push(text);
            } else if let Some(eq) = text.find('=').filter(|eq| *eq > 0) {
                env.insert(text[..eq].to_string(), text[eq + 1..].to_string());
            }
        }
    }
    let Some(start) = start.filter(|s| s.len() >= START_SIZE && !argv.is_empty()) else {
        return Served::Reset;
    };
    let refuse = |msg: &str| {
        let _ = wire.frame(T_ERROR, msg.as_bytes());
        Served::Done
    };
    if u16_at(&start, 0) < CMD_VERSION_MIN {
        return refuse("kwcmd speaks no protocol version of this host");
    }
    let name = argv.remove(0);
    let Some(handler) = lookup(&name) else {
        return refuse("the host does not provide this command");
    };
    let ttys = u16_at(&start, 2);
    let cwd = String::from_utf8_lossy(&start[START_SIZE..]).into_owned();
    let shared_name: Arc<str> = Arc::from(name.as_str());
    let mut ctx = CommandContext {
        name: name.clone(),
        args: argv,
        env,
        cwd: if cwd.is_empty() { "/".to_string() } else { cwd },
        pid: u32_at(&start, 8),
        uid: u32_at(&start, 12),
        gid: u32_at(&start, 16),
        ttys: Ttys {
            stdin: ttys & 1 != 0,
            stdout: ttys & 2 != 0,
            stderr: ttys & 4 != 0,
        },
        rows: u16_at(&start, 4),
        cols: u16_at(&start, 6),
        stdin: CommandInput {
            reader,
            left: Vec::new(),
            left_at: 0,
            ended: false,
            wire: wire.clone(),
            name: shared_name,
            gone: gone.clone(),
        },
        out: wire.clone(),
        gone: gone.clone(),
    };

    let result = catch_unwind(AssertUnwindSafe(|| handler.run(&mut ctx)))
        .unwrap_or_else(|p| Err(panic_text(&*p).into()));
    let outcome = match result {
        Ok(CommandExit::Status(c)) => Ok(vec![0, c]),
        Ok(CommandExit::Output(b)) => wire.chunks(T_DATA, &b).map(|()| vec![0, 0]),
        Ok(CommandExit::Signal(s)) => match signal_name(&s) {
            Some(n) => Ok([&[1u8, 0][..], n.as_bytes()].concat()),
            None => {
                return failed(&wire, &name, gone, log, &format!("unknown signal \"{s}\""));
            }
        },
        Err(e) => return failed(&wire, &name, gone, log, &e.to_string()),
    };
    match outcome {
        Ok(exit) => {
            let _ = wire.frame(T_EXIT, &exit);
        }
        Err(_) => gone.set(),
    }
    Served::Done
}

/// A handler's failure: unless the guest is gone, its text on stderr and in the log, then EXIT 1.
fn failed(wire: &Wire, name: &str, gone: &Gone, log: &Log, msg: &str) -> Served {
    if !gone.is_set() {
        let _ = wire.chunks(T_STDERR, format!("{name}: {msg}\n").as_bytes());
        log(&format!(
            "[host] command {name} failed: {}",
            escape(msg.as_bytes())
        ));
    }
    let _ = wire.frame(T_EXIT, &[0, 1]);
    Served::Done
}

/// A command and its handler, as `Vsock.commands` and `add_command` take them.
#[derive(Clone)]
pub struct CommandSpec {
    pub name: String,
    pub handler: Arc<dyn CommandHandler>,
}

impl CommandSpec {
    pub fn new(name: &str, handler: impl CommandHandler + 'static) -> CommandSpec {
        CommandSpec {
            name: name.to_string(),
            handler: Arc::new(handler),
        }
    }
}

impl fmt::Debug for CommandSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CommandSpec")
            .field("name", &self.name)
            .field("handler", &"handler")
            .finish()
    }
}

impl PartialEq for CommandSpec {
    fn eq(&self, other: &CommandSpec) -> bool {
        self.name == other.name && Arc::ptr_eq(&self.handler, &other.handler)
    }
}

/// What `add_command` and `remove_command` wait for.
#[derive(Clone, Debug, PartialEq)]
pub struct CommandOptions {
    /// The guest's link may take this long (the sync's whole run); 30 s.
    pub timeout: Duration,
}

impl Default for CommandOptions {
    fn default() -> CommandOptions {
        CommandOptions {
            timeout: DEFAULT_TIMEOUT,
        }
    }
}

type HandlerList = Arc<Mutex<Vec<(String, Arc<dyn CommandHandler>)>>>;

/// What a call hears: the handler it replaced or removed (to drop on its own thread), or why not.
pub(crate) type CommandDone = Completer<Result<Option<Arc<dyn CommandHandler>>, CommandError>>;

fn down_error(text: &str) -> CommandError {
    CommandError {
        code: CommandCode::Econnaborted,
        message: text.to_string(),
    }
}

/// Node's mapping of a failed `kwbox cmd sync`. `opened`: kwtty answered OPENED.
pub(crate) fn sync_failure(
    r: &ExecOutcome,
    timeout: Duration,
    opened: bool,
    down: bool,
) -> CommandError {
    let ms = timeout.as_millis();
    let fail = |code, text: String| CommandError {
        code,
        message: format!("host commands: {text}"),
    };
    let exited = || fail(CommandCode::Econnaborted, "the kernel exited".into());
    let silent = || {
        let text = format!(
            "no answer from the guest's kwtty within {ms} ms (an image without kwtty, or still booting?)"
        );
        fail(CommandCode::Etimedout, text)
    };
    if down {
        return exited();
    }
    match r {
        ExecOutcome::Failed(e) => match e.code {
            SessionCode::Econnaborted | SessionCode::Econnreset => exited(),
            SessionCode::Etimedout => silent(),
            SessionCode::Eremote if e.message.contains(&format!("exec {KWBOX}: No such file")) => {
                let text = format!("the guest has no {KWBOX} (a base from before kwbox)");
                fail(CommandCode::Enoent, text)
            }
            _ => fail(CommandCode::Eremote, e.message.clone()),
        },
        ExecOutcome::Deadline if opened => {
            let text = format!("{KWBOX} did not finish within {ms} ms (it was killed)");
            fail(CommandCode::Etimedout, text)
        }
        ExecOutcome::Deadline => silent(),
        ExecOutcome::Output(o) => {
            let line = last_line(o);
            let (text, _) = split_errno(&line);
            let text = text.strip_prefix("kwcmd: ").unwrap_or(text);
            let text = if text.is_empty() {
                exit_text("kwbox cmd sync", &o.status)
            } else {
                text.to_string()
            };
            fail(CommandCode::Eremote, text)
        }
    }
}

/// A queued sync and who waits for it.
struct SyncJob {
    timeout: Duration,
    kind: SyncKind,
}

enum SyncKind {
    /// `serial` names this add: a later replace or remove of the name makes it stale.
    Add {
        name: String,
        serial: u64,
        done: CommandDone,
    },
    /// The handler that was removed goes back to the caller with the result.
    Remove {
        old: Option<Arc<dyn CommandHandler>>,
        done: CommandDone,
    },
    /// The machine's own commands.
    Boot,
}

/// The host commands of one machine, on the channel loop. Its list is shared with the run
/// threads; a handler it lets go goes back to the caller or to the Closer, never dropped here.
pub(crate) struct CommandTable {
    log: Log,
    api: ChanApi,
    limits: ChannelLimits,
    list: HandlerList,
    /// The serial of each name's handler, to tell a failed add's own handler from a later one.
    serials: BTreeMap<String, u64>,
    next_serial: u64,
    /// Syncs wait here, one caller thread each, and run one at a time.
    queue: VecDeque<SyncJob>,
    current: Option<(RunId, SyncJob)>,
    runs: GuestRuns,
    running: Arc<AtomicUsize>,
    /// The machine's own commands are still being linked.
    boot: bool,
    /// The boot sync's failure, until the gate gives it.
    failure: Option<CommandError>,
    /// A mount failure was given to the calls that waited: this one is only logged.
    forgiven: bool,
    down: bool,
}

impl CommandTable {
    pub(crate) fn new(limits: &ChannelLimits, log: Log, api: ChanApi) -> CommandTable {
        CommandTable {
            log,
            runs: GuestRuns::new(api.clone()),
            api,
            limits: limits.clone(),
            list: Arc::new(Mutex::new(Vec::new())),
            serials: BTreeMap::new(),
            next_serial: 1,
            queue: VecDeque::new(),
            current: None,
            running: Arc::new(AtomicUsize::new(0)),
            boot: false,
            failure: None,
            forgiven: false,
            down: false,
        }
    }

    /// Sets `name`'s handler; the one it replaced, if any, keeps the list's place.
    fn put(
        &mut self,
        name: String,
        handler: Arc<dyn CommandHandler>,
    ) -> Option<Arc<dyn CommandHandler>> {
        let serial = self.next_serial;
        self.next_serial += 1;
        self.serials.insert(name.clone(), serial);
        let mut list = lock(&self.list);
        match list.iter_mut().find(|(n, _)| *n == name) {
            Some(slot) => Some(std::mem::replace(&mut slot.1, handler)),
            None => {
                list.push((name, handler));
                None
            }
        }
    }

    /// The names in the order they were added.
    pub(crate) fn names(&self) -> Vec<String> {
        lock(&self.list).iter().map(|(n, _)| n.clone()).collect()
    }

    /// Adds or replaces `spec`'s handler. A replace is Ok at once with the old handler; a new name
    /// waits for its sync.
    pub(crate) fn add(
        &mut self,
        spec: CommandSpec,
        timeout: Duration,
        done: CommandDone,
        _lp: &mut LoopParts,
        _now: Instant,
    ) {
        if self.down {
            return done.complete(Err(down_error("the kernel exited")));
        }
        let serial = self.next_serial;
        let CommandSpec { name, handler } = spec;
        if let Some(old) = self.put(name.clone(), handler) {
            return done.complete(Ok(Some(old)));
        }
        let kind = SyncKind::Add { name, serial, done };
        self.queue.push_back(SyncJob { timeout, kind });
    }

    /// Removes `name`: a name the table lacks is Ok at once; else a sync follows.
    pub(crate) fn remove(
        &mut self,
        name: &str,
        timeout: Duration,
        done: CommandDone,
        _lp: &mut LoopParts,
        _now: Instant,
    ) {
        let old = {
            let mut list = lock(&self.list);
            list.iter()
                .position(|(n, _)| n == name)
                .map(|at| list.remove(at).1)
        };
        self.serials.remove(name);
        match old {
            Some(old) if !self.down => {
                let kind = SyncKind::Remove {
                    old: Some(old),
                    done,
                };
                self.queue.push_back(SyncJob { timeout, kind });
            }
            old => done.complete(Ok(old)),
        }
    }

    /// The machine's own commands: all added, then one sync of 120 s. A name that is not valid
    /// fails the whole set.
    pub(crate) fn boot(&mut self, specs: Vec<CommandSpec>, lp: &mut LoopParts, _now: Instant) {
        if let Some(e) = specs.iter().find_map(|s| check_command_name(&s.name).err()) {
            return self.boot_failed(e);
        }
        self.boot = true;
        for spec in specs {
            if let Some(old) = self.put(spec.name, spec.handler) {
                lp.let_go_any(Box::new(old));
            }
        }
        let kind = SyncKind::Boot;
        self.queue.push_back(SyncJob {
            timeout: BOOT_TIMEOUT,
            kind,
        });
    }

    /// The machine's own commands cannot be served (`error` says why): logged, and given to the
    /// calls that wait.
    pub(crate) fn boot_failed(&mut self, error: CommandError) {
        (self.log)(&format!("[host] {}", error.message));
        self.failure = Some(error);
    }

    /// The runs that ended, the next sync's start; the sessions to open and to cancel.
    pub(crate) fn turn(&mut self, lp: &mut LoopParts, now: Instant) -> Vec<Op> {
        loop {
            let ended = self.runs.turn(now);
            let current = self.current.as_ref().map(|(id, _)| *id);
            if let Some((id, out)) = ended.into_iter().find(|(id, _)| Some(*id) == current) {
                let opened = self.runs.opened(id);
                if let Some((_, sync)) = self.current.take() {
                    self.settle(sync, out, opened, lp);
                }
            }
            if self.current.is_some() || self.down {
                break;
            }
            let Some(sync) = self.queue.pop_front() else {
                break;
            };
            let mut args = vec!["cmd".to_string(), "sync".to_string()];
            args.extend(self.names());
            let id = self.runs.run(KWBOX, args, sync.timeout, now);
            self.current = Some((id, sync));
        }
        self.runs.take_ops()
    }

    /// A sync ended with `out`: its caller hears, and a failed add is taken back.
    fn settle(&mut self, sync: SyncJob, out: ExecOutcome, opened: bool, lp: &mut LoopParts) {
        let ok = matches!(&out, ExecOutcome::Output(o) if o.status == End::Exited(0));
        let (down, timeout) = (self.down, sync.timeout);
        let failed = || sync_failure(&out, timeout, opened, down);
        match sync.kind {
            SyncKind::Add { done, .. } if ok => done.complete(Ok(None)),
            SyncKind::Remove { old, done } if ok => done.complete(Ok(old)),
            SyncKind::Boot if ok => self.boot = false,
            SyncKind::Add { name, serial, done } => {
                let err = failed();
                if self.serials.get(&name) == Some(&serial) {
                    self.serials.remove(&name);
                    let mut list = lock(&self.list);
                    let gone = list
                        .iter()
                        .position(|(n, _)| *n == name)
                        .map(|at| list.remove(at).1);
                    drop(list);
                    if let Some(h) = gone {
                        lp.let_go_any(Box::new(h));
                    }
                }
                done.complete(Err(err));
            }
            SyncKind::Remove { old, done } => {
                if let Some(h) = old {
                    lp.let_go_any(Box::new(h));
                }
                done.complete(Err(failed()));
            }
            SyncKind::Boot => {
                self.boot = false;
                let err = failed();
                (self.log)(&format!("[host] {}", err.message));
                if !std::mem::take(&mut self.forgiven) {
                    self.failure = Some(err);
                }
            }
        }
    }

    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        self.runs.next_deadline()
    }

    /// Whether exec, spawn and connect may run: not while the machine's own commands link; a
    /// failure is given once.
    pub(crate) fn gate(&mut self) -> Gate<CommandError> {
        if self.boot {
            return Gate::Waiting;
        }
        match self.failure.take() {
            Some(e) => Gate::Failed(e),
            None => Gate::Open,
        }
    }

    /// The mounts' failure went to the calls that waited: this table's own is only logged.
    pub(crate) fn forgive(&mut self) {
        if self.boot {
            self.forgiven = true;
        } else {
            self.failure = None;
        }
    }

    /// The machine ended: every waiting call fails ECONNABORTED, and the handlers go to the
    /// Closer to drop.
    pub(crate) fn shutdown(&mut self, lp: &mut LoopParts) {
        self.down = true;
        self.boot = false;
        let waiting = self
            .current
            .take()
            .map(|(_, s)| s)
            .into_iter()
            .chain(self.queue.drain(..));
        for sync in waiting {
            let err = down_error("host commands: the kernel exited");
            match sync.kind {
                SyncKind::Add { done, .. } => done.complete(Err(err)),
                SyncKind::Remove { old, done } => {
                    if let Some(h) = old {
                        lp.let_go_any(Box::new(h));
                    }
                    done.complete(Err(err));
                }
                SyncKind::Boot => {}
            }
        }
        self.runs.shutdown();
        self.serials.clear();
        let handlers = std::mem::take(&mut *lock(&self.list));
        lp.let_go_any(Box::new(handlers));
    }

    /// What the loop does with a connection to port 1020: a thread of its own up to the cap, an
    /// ERROR past it. It never blocks and never runs a handler.
    pub(crate) fn sink(&self) -> ConnSink {
        let (list, running, log) = (self.list.clone(), self.running.clone(), self.log.clone());
        let (api, limits) = (self.api.clone(), self.limits.clone());
        let mut next = 0u64;
        Box::new(move |parts| {
            if running.load(SeqCst) >= limits.commands_running {
                let text = format!(
                    "the host runs its limit of {} commands",
                    limits.commands_running
                );
                return refuse(parts, &text);
            }
            next += 1;
            let key = parts.key;
            running.fetch_add(1, SeqCst);
            let guard = RunGuard(running.clone());
            let (list2, log2, api2) = (list.clone(), log.clone(), api.clone());
            let args = limits.command_args;
            let run = move || {
                let _guard = guard;
                serve_connection(parts, api2, &list2, args, &log2);
            };
            let built = thread::Builder::new()
                .name(format!("cmd-{next}"))
                .stack_size(RUN_STACK)
                .spawn(run);
            if let Err(e) = built {
                log(&format!("[host] host command: cannot start a thread: {e}"));
                api.queue_local(Request::Cmd(key, Cmd::Reset));
            }
        })
    }
}

/// Lowers the count of running commands when its thread ends.
struct RunGuard(Arc<AtomicUsize>);

impl Drop for RunGuard {
    fn drop(&mut self) {
        self.0.fetch_sub(1, SeqCst);
    }
}

/// Past the cap: ERROR and a half-close at once; what the guest still sends is dropped, and the
/// connection ends when the guest's does.
fn refuse(parts: RawParts, text: &str) {
    let RawParts { tx, rx, .. } = parts;
    let _ = tx.try_write(&encode_frame(T_ERROR, 0, text.as_bytes()));
    tx.end(PipeEnd::Eof);
    drop((tx, rx));
}

/// One guest process on its own thread: serves it, then half-closes or resets.
fn serve_connection(parts: RawParts, api: ChanApi, list: &HandlerList, arg_cap: usize, log: &Log) {
    let gone = Gone::default();
    let g = gone.clone();
    let on_closed: WakeFn = Arc::new(move || g.set());
    let stream = VsockStream::from_parts_with(parts, api, Some(on_closed));
    let (Ok(input), Ok(output)) = (stream.try_clone(), stream.try_clone()) else {
        return stream.reset();
    };
    let lookup = |name: &str| {
        let list = lock(list);
        list.iter().find(|(n, _)| n == name).map(|(_, h)| h.clone())
    };
    match serve_command(
        Box::new(input),
        Box::new(output),
        &gone,
        &lookup,
        arg_cap,
        log,
    ) {
        Served::Done => {
            let _ = stream.shutdown(Shutdown::Write);
        }
        Served::Reset => stream.reset(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cmdtest::{CmdResult, CmdStart, FakeKwcmd};
    use crate::tty::{F_CRITICAL, encode_frame};
    use crate::vsocktest::Rng;
    use std::collections::HashMap;
    use std::os::unix::net::UnixStream;
    use std::sync::Mutex;

    type Handlers = HashMap<String, Arc<dyn CommandHandler>>;

    fn handler<F>(f: F) -> Arc<dyn CommandHandler>
    where
        F: Fn(&mut CommandContext) -> Result<CommandExit, CommandFailure> + Send + Sync + 'static,
    {
        Arc::new(f)
    }

    fn handlers(list: Vec<(&str, Arc<dyn CommandHandler>)>) -> Handlers {
        list.into_iter().map(|(n, h)| (n.to_string(), h)).collect()
    }

    fn log_sink() -> (Log, Arc<Mutex<Vec<String>>>) {
        let lines = Arc::new(Mutex::new(Vec::new()));
        let l = lines.clone();
        let log: Log = Arc::new(move |s: &str| l.lock().unwrap().push(s.to_string()));
        (log, lines)
    }

    fn serve_on(
        s: UnixStream,
        hs: Handlers,
        gone: Gone,
        cap: usize,
        log: Log,
    ) -> std::thread::JoinHandle<Served> {
        let input = s.try_clone().unwrap();
        serve_halves(input, s, hs, gone, cap, log)
    }

    fn serve_halves(
        input: UnixStream,
        output: UnixStream,
        hs: Handlers,
        gone: Gone,
        cap: usize,
        log: Log,
    ) -> std::thread::JoinHandle<Served> {
        std::thread::spawn(move || {
            serve_command(
                Box::new(input),
                Box::new(output),
                &gone,
                &|n: &str| hs.get(n).cloned(),
                cap,
                &log,
            )
        })
    }

    /// A connection as two sockets, the guest's (tx, rx) and the host's (input, output); the guest
    /// half-closes by dropping tx, since macOS can leave a recv asleep after the peer's shutdown(2).
    fn split_conn() -> ((UnixStream, UnixStream), (UnixStream, UnixStream)) {
        let (tx, input) = UnixStream::pair().unwrap();
        let (output, rx) = UnixStream::pair().unwrap();
        ((tx, rx), (input, output))
    }

    struct Run {
        res: CmdResult,
        served: Served,
        log: Vec<String>,
    }

    fn run_with(hs: Handlers, argv: &[&str], env: &[&str], st: &CmdStart, stdin: &[&[u8]]) -> Run {
        let (a, b) = UnixStream::pair().unwrap();
        let (log, lines) = log_sink();
        let t = serve_on(b, hs, Gone::default(), 2 << 20, log);
        let res = FakeKwcmd::start(a, argv, env, st).run(stdin);
        let served = t.join().unwrap();
        let log = lines.lock().unwrap().clone();
        Run { res, served, log }
    }

    fn st() -> CmdStart {
        CmdStart {
            cwd: "/tmp".into(),
            pid: 77,
            ..CmdStart::default()
        }
    }

    #[test]
    fn hello_gets_args_env_cwd_and_ids() {
        let seen = Arc::new(Mutex::new(String::new()));
        let s2 = seen.clone();
        let h = handler(move |ctx| {
            *s2.lock().unwrap() = format!(
                "{:?} {:?} {} {} {} {} {:?}",
                ctx.args,
                ctx.env.get("FOO"),
                ctx.cwd,
                ctx.uid,
                ctx.pid,
                ctx.gid,
                ctx.ttys
            );
            Ok(CommandExit::Output(
                format!("hello {}\n", ctx.args.join(",")).into_bytes(),
            ))
        });
        let r = run_with(
            handlers(vec![("hello", h)]),
            &["hello", "a", "b c"],
            &["FOO=bar"],
            &st(),
            &[],
        );
        assert_eq!(r.res.stdout, b"hello a,b c\n");
        assert_eq!(r.res.exit, Some(vec![0, 0]));
        assert!(matches!(r.served, Served::Done));
        assert_eq!(
            *seen.lock().unwrap(),
            "[\"a\", \"b c\"] Some(\"bar\") /tmp 0 77 0 Ttys { stdin: false, stdout: false, stderr: false }"
        );
    }

    #[test]
    fn an_empty_cwd_is_root() {
        let h = handler(|ctx| Ok(CommandExit::Output(ctx.cwd.clone().into_bytes())));
        let s = CmdStart {
            cwd: String::new(),
            ttys: 0b101,
            rows: 30,
            cols: 100,
            ..CmdStart::default()
        };
        let r = run_with(handlers(vec![("c", h)]), &["c"], &[], &s, &[]);
        assert_eq!(r.res.stdout, b"/");
        let h = handler(|ctx| {
            Ok(CommandExit::Output(
                format!("{:?} {} {}", ctx.ttys, ctx.rows, ctx.cols).into_bytes(),
            ))
        });
        let r = run_with(handlers(vec![("c", h)]), &["c"], &[], &s, &[]);
        assert_eq!(
            r.res.stdout,
            b"Ttys { stdin: true, stdout: false, stderr: true } 30 100"
        );
    }

    #[test]
    fn stdin_to_the_handler_and_back_with_a_status() {
        let h = handler(|ctx| {
            let mut s = Vec::new();
            ctx.stdin().read_to_end(&mut s)?;
            let up = s.to_ascii_uppercase();
            ctx.stdout().write_all(&up)?;
            Ok(CommandExit::Status(3))
        });
        let r = run_with(
            handlers(vec![("upper", h)]),
            &["upper"],
            &[],
            &st(),
            &[b"abc\n"],
        );
        assert_eq!(r.res.stdout, b"ABC\n");
        assert_eq!(r.res.exit, Some(vec![0, 3]));
    }

    #[test]
    fn stdin_is_read_only_as_the_handler_reads() {
        let h = handler(|ctx| {
            let mut b = [0u8; 100];
            let n = ctx.stdin().read(&mut b)?;
            let mut o = b"first:".to_vec();
            o.extend_from_slice(&b[..n]);
            Ok(CommandExit::Output(o))
        });
        let r = run_with(
            handlers(vec![("first", h)]),
            &["first"],
            &[],
            &st(),
            &[b"one\n", b"two\n"],
        );
        assert_eq!(r.res.stdout, b"first:one\n");
        assert_eq!(r.res.stdin_asks, 1);
    }

    #[test]
    fn a_failure_prints_name_and_message_and_exits_1() {
        let h = handler(|_| Err("it broke".into()));
        let r = run_with(handlers(vec![("boom", h)]), &["boom"], &[], &st(), &[]);
        assert_eq!(r.res.stderr, b"boom: it broke\n");
        assert_eq!(r.res.exit, Some(vec![0, 1]));
        assert_eq!(r.log, vec!["[host] command boom failed: it broke"]);
    }

    #[test]
    fn a_failure_text_is_escaped_in_the_log_only() {
        let h = handler(|_| Err("a\x1b[31mb".into()));
        let r = run_with(handlers(vec![("e", h)]), &["e"], &[], &st(), &[]);
        assert_eq!(r.res.stderr, b"e: a\x1b[31mb\n");
        assert_eq!(r.log, vec!["[host] command e failed: a\\x1b[31mb"]);
    }

    #[test]
    fn a_panic_is_a_failure() {
        let h = handler(|_| panic!("bad"));
        let r = run_with(handlers(vec![("p", h)]), &["p"], &[], &st(), &[]);
        assert_eq!(r.res.stderr, b"p: bad\n");
        assert_eq!(r.res.exit, Some(vec![0, 1]));
        let h = handler(|_| std::panic::panic_any(5u8));
        let r = run_with(handlers(vec![("p", h)]), &["p"], &[], &st(), &[]);
        assert_eq!(r.res.stderr, b"p: a panic without text\n");
    }

    #[test]
    fn five_writes_then_a_return_arrive_in_order() {
        let h = handler(|ctx| {
            let (mut o, mut e) = (ctx.stdout(), ctx.stderr());
            for i in 0..5 {
                writeln!(o, "line {i}")?;
            }
            e.write_all(b"err\n")?;
            Ok(CommandExit::Status(0))
        });
        let r = run_with(
            handlers(vec![("noawait", h)]),
            &["noawait"],
            &[],
            &st(),
            &[],
        );
        assert_eq!(
            r.res.stdout,
            b"line 0\nline 1\nline 2\nline 3\nline 4\n".to_vec()
        );
        assert_eq!(r.res.stderr, b"err\n");
        assert_eq!(r.res.exit, Some(vec![0, 0]));
    }

    #[test]
    fn four_mib_goes_out_in_frames_of_at_most_16_kib() {
        let h = handler(|ctx| {
            ctx.stdout().write_all(&vec![b'x'; 4 << 20])?;
            Ok(CommandExit::Status(0))
        });
        let r = run_with(handlers(vec![("big", h)]), &["big"], &[], &st(), &[]);
        assert_eq!(r.res.stdout.len(), 4_194_304);
        assert!(r.res.stdout.iter().all(|b| *b == b'x'));
        assert!(r.res.max_frame <= 16_384);
        assert_eq!(r.res.exit, Some(vec![0, 0]));
    }

    #[test]
    fn an_early_reader_gone_ends_the_handler_quietly() {
        let seen = Arc::new(Mutex::new(None));
        let s2 = seen.clone();
        let h = handler(move |ctx| {
            let r = ctx.stdout().write_all(&vec![b'x'; 8 << 20]);
            *s2.lock().unwrap() = r.as_ref().err().map(|e| (e.kind(), e.to_string()));
            r?;
            Ok(CommandExit::Status(0))
        });
        let (a, b) = UnixStream::pair().unwrap();
        let (log, lines) = log_sink();
        let t = serve_on(b, handlers(vec![("big", h)]), Gone::default(), 2 << 20, log);
        let mut k = FakeKwcmd::start(a, &["big"], &[], &st());
        assert_eq!(k.next().unwrap().payload.len(), 16_384);
        drop(k);
        assert!(matches!(t.join().unwrap(), Served::Done));
        assert_eq!(
            *seen.lock().unwrap(),
            Some((
                io::ErrorKind::BrokenPipe,
                "big: the guest process is gone".to_string()
            ))
        );
        assert!(lines.lock().unwrap().is_empty());
    }

    #[test]
    fn signal_results_and_an_unknown_signal() {
        let h = handler(|ctx| Ok(CommandExit::Signal(ctx.args[0].clone())));
        let hs = || handlers(vec![("die", h.clone())]);
        let r = run_with(hs(), &["die", "TERM"], &[], &st(), &[]);
        assert_eq!(r.res.exit, Some(vec![1, 0, b'T', b'E', b'R', b'M']));
        let r = run_with(hs(), &["die", "SIGUSR1"], &[], &st(), &[]);
        assert_eq!(r.res.exit, Some([&[1u8, 0][..], b"USR1"].concat()));
        let r = run_with(hs(), &["die", "NOPE"], &[], &st(), &[]);
        assert_eq!(r.res.stderr, b"die: unknown signal \"NOPE\"\n");
        assert_eq!(r.res.exit, Some(vec![0, 1]));
    }

    #[test]
    fn unknown_names_and_old_versions_get_error() {
        let h = handler(|_| Ok(CommandExit::Status(0)));
        let r = run_with(handlers(vec![("a", h.clone())]), &["nope"], &[], &st(), &[]);
        assert_eq!(
            r.res.error.as_deref(),
            Some("the host does not provide this command")
        );
        assert!(r.res.exit.is_none());
        assert!(matches!(r.served, Served::Done));
        let old = CmdStart { version: 0, ..st() };
        let r = run_with(handlers(vec![("a", h)]), &["a"], &[], &old, &[]);
        assert_eq!(
            r.res.error.as_deref(),
            Some("kwcmd speaks no protocol version of this host")
        );
    }

    #[test]
    fn a_short_start_or_no_args_is_reset() {
        let cases: Vec<Vec<Vec<u8>>> = vec![
            vec![
                encode_frame(10, 0, b"a"),
                encode_frame(1, 0, &CmdStart::default().payload()[..19]),
            ],
            vec![encode_frame(1, 0, &CmdStart::default().payload())],
            vec![
                encode_frame(10, 0, b"a"),
                encode_frame(77, F_CRITICAL, b"?"),
                encode_frame(1, 0, &CmdStart::default().payload()),
            ],
            vec![encode_frame(10, 0, b"a")],
        ];
        for frames in cases {
            let ((mut tx, mut rx), (input, output)) = split_conn();
            let (log, _) = log_sink();
            let h = handler(|_| Ok(CommandExit::Status(0)));
            let hs = handlers(vec![("a", h)]);
            let t = serve_halves(input, output, hs, Gone::default(), 1 << 20, log);
            // The host may reset before the last frame; the guest's write then fails.
            for f in frames {
                let _ = tx.write_all(&f);
            }
            drop(tx);
            assert!(matches!(t.join().unwrap(), Served::Reset));
            let mut rest = Vec::new();
            rx.read_to_end(&mut rest).unwrap();
            assert!(rest.is_empty());
        }
    }

    #[test]
    fn arguments_over_the_cap_get_error() {
        let (a, b) = UnixStream::pair().unwrap();
        let (log, _) = log_sink();
        let t = serve_on(b, handlers(vec![]), Gone::default(), 100, log);
        let long = "x".repeat(101);
        let res = FakeKwcmd::start(a, &["c", &long], &[], &st()).run(&[]);
        assert_eq!(
            res.error.as_deref(),
            Some("the arguments and environment are over 100 bytes")
        );
        assert!(matches!(t.join().unwrap(), Served::Done));
    }

    #[test]
    fn stdin_read_a_byte_at_a_time_moves_no_bytes() {
        const FRAMES: usize = 4;
        let payload: Vec<u8> = (0..65_535u32).map(|i| (i % 251) as u8).collect();
        let frames = encode_frame(T_DATA, 0, &payload).repeat(FRAMES);
        let mut stdin = CommandInput {
            reader: FrameReader {
                input: Box::new(io::Cursor::new(frames)),
                parser: FrameParser::default(),
                eof: false,
            },
            left: Vec::new(),
            left_at: 0,
            ended: false,
            wire: Arc::new(Wire(Mutex::new(Box::new(io::sink())))),
            name: Arc::from("t"),
            gone: Gone::default(),
        };
        let mut b = [0u8; 1];
        for i in 0..FRAMES * payload.len() {
            assert_eq!(stdin.read(&mut b).unwrap(), 1);
            assert_eq!(b[0], payload[i % payload.len()]);
            if i == 100 {
                // Moving the rest at every read copies about 2 GiB per frame of 64 KiB.
                assert_eq!(stdin.left_parts(), (payload.len(), 101));
            }
        }
        assert_eq!(stdin.read(&mut b).unwrap(), 0);
    }

    #[test]
    fn silent_frames_before_start_count_against_the_cap() {
        let ((mut tx, mut rx), (input, output)) = split_conn();
        let (log, _) = log_sink();
        let t = serve_halves(input, output, handlers(vec![]), Gone::default(), 100, log);
        tx.write_all(&encode_frame(T_ARG, 0, b"a")).unwrap();
        // The host may stop reading at the cap; the guest's write then fails.
        let _ = tx.write_all(&encode_frame(77, 0, b"").repeat(200));
        drop(tx);
        assert!(matches!(t.join().unwrap(), Served::Done));
        let mut rest = Vec::new();
        rx.read_to_end(&mut rest).unwrap();
        let mut p = FrameParser::default();
        p.push(&rest);
        let f = p.next().expect("an ERROR frame");
        let text = "the arguments and environment are over 100 bytes";
        assert_eq!((f.kind, f.payload), (T_ERROR, text.as_bytes().to_vec()));
    }

    #[test]
    fn gone_fails_reads_and_writes_and_wakes_wait_gone() {
        let seen = Arc::new(Mutex::new(Vec::new()));
        let s2 = seen.clone();
        let h = handler(move |ctx| {
            assert!(!ctx.is_gone());
            assert!(!ctx.wait_gone(Some(Duration::from_millis(10))));
            assert!(ctx.wait_gone(None));
            assert!(ctx.is_gone());
            let w = ctx.stdout().write_all(b"x").unwrap_err();
            let r = ctx.stdin().read(&mut [0u8; 4]).unwrap_err();
            *s2.lock().unwrap() = vec![(w.kind(), w.to_string()), (r.kind(), r.to_string())];
            Ok(CommandExit::Status(0))
        });
        let (a, b) = UnixStream::pair().unwrap();
        let (log, lines) = log_sink();
        let gone = Gone::default();
        let t = serve_on(b, handlers(vec![("hang", h)]), gone.clone(), 1 << 20, log);
        let k = std::thread::spawn(move || FakeKwcmd::start(a, &["hang"], &[], &st()).run(&[]));
        std::thread::sleep(Duration::from_millis(100));
        gone.set();
        t.join().unwrap();
        k.join().unwrap();
        let m = "hang: the guest process is gone".to_string();
        assert_eq!(
            *seen.lock().unwrap(),
            vec![
                (io::ErrorKind::BrokenPipe, m.clone()),
                (io::ErrorKind::BrokenPipe, m)
            ]
        );
        assert!(lines.lock().unwrap().is_empty());
    }

    #[test]
    fn bad_names_are_einval() {
        let long = "a".repeat(65);
        for bad in [
            "",
            "a/b",
            ".x",
            "-x",
            "kwcmd",
            "kwbox",
            "a b",
            long.as_str(),
        ] {
            let e = check_command_name(bad).unwrap_err();
            assert_eq!(e.code, CommandCode::Einval, "{bad:?}");
            assert_eq!(
                e.message,
                format!(
                    "command name {}: 1 to 64 letters, digits, \".\", \"_\", \"+\" or \"-\", not starting with \".\" or \"-\", and not \"kwcmd\" or \"kwbox\"",
                    json_quote(bad)
                )
            );
        }
        assert_eq!(
            check_command_name("").unwrap_err().message,
            "command name \"\": 1 to 64 letters, digits, \".\", \"_\", \"+\" or \"-\", not starting with \".\" or \"-\", and not \"kwcmd\" or \"kwbox\""
        );
        assert!(check_command_name(&"a".repeat(64)).is_ok());
        assert!(check_command_name("a.b+c-d_").is_ok());
        assert!(check_command_name("_x").is_ok());
        assert_eq!(CommandCode::Eremote.name(), "EREMOTE");
    }

    #[test]
    fn random_kwcmd_frames_never_panic() {
        let cap = 4096;
        let mut rng = Rng::new(0xc0d);
        for run in 0..2_000 {
            let ((mut tx, mut rx), (input, output)) = split_conn();
            let h = handler(move |ctx| {
                let sum: usize = ctx.args.iter().map(|s| s.len()).sum::<usize>()
                    + ctx
                        .env
                        .iter()
                        .map(|(k, v)| k.len() + v.len())
                        .sum::<usize>();
                assert!(sum <= cap + 65_535);
                let mut sink = Vec::new();
                ctx.stdin().read_to_end(&mut sink)?;
                ctx.stdout().write_all(b"ok")?;
                Ok(CommandExit::Status(0))
            });
            let (log, _) = log_sink();
            let hs = handlers(vec![("x", h)]);
            let t = serve_halves(input, output, hs, Gone::default(), cap, log);
            let d = std::thread::spawn(move || {
                let mut sink = Vec::new();
                let _ = rx.read_to_end(&mut sink);
            });
            let mut bytes = Vec::new();
            if rng.below(2) == 0 {
                bytes.extend(encode_frame(10, 0, b"x"));
                bytes.extend(encode_frame(1, 0, &CmdStart::default().payload()));
            }
            for _ in 0..rng.below(6) {
                let kind = rng.below(13) as u8;
                let flags = rng.below(256) as u8;
                let len = if rng.below(4) == 0 {
                    rng.below(65_536) as usize
                } else {
                    rng.below(40) as usize
                };
                let mut p = vec![0u8; len];
                for c in p.chunks_mut(8) {
                    let v = rng.next().to_le_bytes();
                    c.copy_from_slice(&v[..c.len()]);
                }
                bytes.extend(encode_frame(kind, flags, &p));
            }
            let cut = rng.below(bytes.len() as u64 + 1) as usize;
            let _ = tx.write_all(&bytes[..cut]);
            drop(tx);
            t.join().unwrap_or_else(|_| panic!("run {run} panicked"));
            d.join().unwrap();
        }
    }

    /// A machine on the kernel that `UNKERNEL_TEST_KERNEL` names, with `vsock`; None, with the
    /// skip line, without that variable.
    fn real_machine(
        vsock: crate::vsock::Vsock,
    ) -> Option<(crate::api::Machine, crate::testdir::TempDir)> {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return None;
        };
        let dir = crate::testdir::TempDir::new();
        let opts = crate::machine::Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            vsock: Some(vsock),
            ..crate::machine::Options::default()
        };
        let (control, sink) = (
            crate::console::Control::new(),
            crate::machine::tests::Sink::default(),
        );
        let (out, log) = (Box::new(sink.clone()), Box::new(sink));
        let lookup = crate::machine::tests::lookup(&opts);
        let m = crate::api::Machine::start_in(opts.clone(), lookup, control, out, log);
        Some((m.expect("the machine starts"), dir))
    }

    #[test]
    fn host_commands_on_the_real_kernel() {
        use crate::api::Command;
        use crate::tty::End;
        use crate::vsock::Vsock;
        let boot = Vsock {
            commands: vec![CommandSpec::new("upper", |ctx: &mut CommandContext| {
                let mut text = String::new();
                ctx.stdin().read_to_string(&mut text)?;
                Ok(CommandExit::Output(text.to_uppercase().into_bytes()))
            })],
            ..Vsock::closed()
        };
        let Some((m, _dir)) = real_machine(boot) else {
            return;
        };
        // The first call waits for the boot, kwtty and the boot commands' link.
        let up = m.exec(&Command::new("true").open_timeout(Duration::from_secs(60)));
        assert_eq!(up.map(|o| o.status), Ok(End::Exited(0)), "kwtty answers");
        assert_eq!(m.commands(), ["upper"]);
        let hello = |ctx: &mut CommandContext| {
            let text = format!("hello {}\n", ctx.args.join(" "));
            ctx.stderr().write_all(b"to stderr\n")?;
            Ok(CommandExit::Output(text.into_bytes()))
        };
        m.add_command("hello", hello, &CommandOptions::default())
            .expect("added");
        let run = m
            .exec(&Command::new("hello").args(["a", "b"]))
            .expect("hello");
        assert_eq!(run.stdout, b"hello a b\n");
        assert_eq!(run.stderr, b"to stderr\n");
        let sh = Command::new("sh").args(["-c", "echo quiet | upper"]);
        let piped = m.exec(&sh).expect("upper");
        assert_eq!(piped.stdout, b"QUIET\n");
        m.remove_command("hello", &CommandOptions::default())
            .expect("removed");
        let gone = m.exec(&Command::new("sh").args(["-c", "command -v hello"]));
        assert_ne!(
            gone.map(|o| o.status),
            Ok(End::Exited(0)),
            "the link is gone"
        );
        assert_eq!(m.commands(), ["upper"]);
        let exit = crate::console::Exit {
            code: 124,
            reason: "test".into(),
        };
        assert_eq!(m.stop(exit.clone()), exit);
    }
}
