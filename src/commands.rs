// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Host commands: one guest process that runs a command of the host, over kwcmd's frames (port 1020).

use crate::disk::Log;
use crate::netstack::escape;
use crate::tty::{F_CRITICAL, Frame, FrameParser, T_DATA, T_EOF, T_ERROR, T_EXIT, T_STDERR};
use crate::tty::{encode_frame, signal_name};
use std::collections::BTreeMap;
use std::io::{self, Read, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::Duration;

pub(crate) const CMD_PORT: u32 = 1020;
const CMD_VERSION_MIN: u16 = 1;
const MAX_WRITE: usize = 16_384;
const T_START: u8 = 1;
const T_STDIN: u8 = 9;
const T_ARG: u8 = 10;
const T_ENV: u8 = 11;
const START_SIZE: usize = 20;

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
    left: Vec<u8>,
    ended: bool,
    wire: Arc<Wire>,
    name: Arc<str>,
    gone: Gone,
}

impl Read for CommandInput {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if self.gone.is_set() {
            return Err(gone_error(&self.name));
        }
        if buf.is_empty() {
            return Ok(0);
        }
        if self.left.is_empty() {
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
                        self.left = f.payload;
                        break;
                    }
                    Some(_) => {}
                }
            }
        }
        let n = buf.len().min(self.left.len());
        buf[..n].copy_from_slice(&self.left[..n]);
        self.left.drain(..n);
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

fn panic_text(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| p.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "the handler panicked".to_string())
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
            T_ARG | T_ENV => {
                // One more byte per entry, as its terminator, bounds the count of empty ones.
                used = used.saturating_add(f.payload.len() + 1);
                if used > arg_cap {
                    let _ = wire.frame(
                        T_ERROR,
                        format!("the arguments and environment are over {arg_cap} bytes")
                            .as_bytes(),
                    );
                    return Served::Done;
                }
                let text = String::from_utf8_lossy(&f.payload).into_owned();
                if f.kind == T_ARG {
                    argv.push(text);
                } else if let Some(eq) = text.find('=').filter(|eq| *eq > 0) {
                    env.insert(text[..eq].to_string(), text[eq + 1..].to_string());
                }
            }
            T_START => {
                start = Some(f.payload);
                break;
            }
            _ if f.flags & F_CRITICAL != 0 => break,
            _ => {}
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
        std::thread::spawn(move || {
            let input = s.try_clone().unwrap();
            serve_command(
                Box::new(input),
                Box::new(s),
                &gone,
                &|n: &str| hs.get(n).cloned(),
                cap,
                &log,
            )
        })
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
        assert_eq!(r.res.stderr, b"p: the handler panicked\n");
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
            let (mut a, b) = UnixStream::pair().unwrap();
            let (log, _) = log_sink();
            let h = handler(|_| Ok(CommandExit::Status(0)));
            let t = serve_on(b, handlers(vec![("a", h)]), Gone::default(), 1 << 20, log);
            for f in frames {
                a.write_all(&f).unwrap();
            }
            a.shutdown(std::net::Shutdown::Write).unwrap();
            assert!(matches!(t.join().unwrap(), Served::Reset));
            let mut rest = Vec::new();
            a.read_to_end(&mut rest).unwrap();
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
            let (mut a, b) = UnixStream::pair().unwrap();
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
            let t = serve_on(b, handlers(vec![("x", h)]), Gone::default(), cap, log);
            let mut drain = a.try_clone().unwrap();
            let d = std::thread::spawn(move || {
                let mut sink = Vec::new();
                let _ = drain.read_to_end(&mut sink);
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
            let _ = a.write_all(&bytes[..cut]);
            let _ = a.shutdown(std::net::Shutdown::Write);
            t.join().unwrap_or_else(|_| panic!("run {run} panicked"));
            d.join().unwrap();
        }
    }
}
