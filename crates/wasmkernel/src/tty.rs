// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! kwtty's wire format: frames, OPEN's options, start failures. A port of `js/core/tty.ts`; no I/O.

use std::collections::VecDeque;
use std::fmt;
use std::io;
use std::time::{Duration, Instant};

use crate::commands::CommandCode;
use crate::mounts::MountCode;
use crate::stream::{Completer, PipeEnd, PipeRx, PipeTx, Read, Waiter, WakeFn, oneshot, pipe};
use crate::vsockhost::{
    CLOSE_WAIT, ConnId, ConnState, Event, Got, VsockCode, VsockError, VsockHost,
};

pub(crate) const TTY_PORT: u32 = 1022;
pub(crate) const VERSION: u16 = 1;
pub(crate) const FRAME_HEADER: usize = 4;
pub(crate) const MAX_FRAME: usize = 65_535;
pub(crate) const MAX_WRITE: usize = 4_096;
pub(crate) const OPEN_TIMEOUT: Duration = Duration::from_secs(30);
pub(crate) const RETRY: Duration = Duration::from_millis(100);
pub(crate) const DEFAULT_TERM: &str = "xterm-256color";
/// The longest ERROR message kwtty sends; one this long may be cut short.
pub(crate) const ERROR_MAX: usize = 255;

// Host to guest: OPEN, DATA, RESIZE, SIGNAL, EOF. Guest to host: OPENED, DATA, EXIT, ERROR, STDERR.
pub(crate) const T_OPEN: u8 = 1;
pub(crate) const T_OPENED: u8 = 1;
pub(crate) const T_DATA: u8 = 2;
pub(crate) const T_RESIZE: u8 = 3;
pub(crate) const T_EXIT: u8 = 4;
pub(crate) const T_ERROR: u8 = 5;
pub(crate) const T_SIGNAL: u8 = 6;
pub(crate) const T_EOF: u8 = 7;
pub(crate) const T_STDERR: u8 = 8;
pub(crate) const F_CRITICAL: u8 = 1;

// OPEN's option tags (bit 7: critical).
pub(crate) const O_TERM: u8 = 1;
pub(crate) const O_ENV: u8 = 2;
pub(crate) const O_ARG: u8 = 3;
pub(crate) const O_CWD: u8 = 4;
pub(crate) const O_PIPES: u8 = 5;
pub(crate) const O_CONNECT: u8 = 6;
pub(crate) const O_USER: u8 = 7;
pub(crate) const O_DETACH: u8 = 8;
pub(crate) const O_ATTACH: u8 = 9;
pub(crate) const O_REPLAY: u8 = 10;
pub(crate) const O_CRITICAL: u8 = 0x80;

// OPENED's feature bits.
#[cfg(test)]
pub(crate) const FEAT_PIPES: u32 = 1;
pub(crate) const FEAT_CONNECT: u32 = 2;
#[cfg(test)]
pub(crate) const FEAT_USER: u32 = 4;
pub(crate) const FEAT_DETACH: u32 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Size {
    pub cols: u16,
    pub rows: u16,
    pub xpixel: u16,
    pub ypixel: u16,
}

impl Default for Size {
    fn default() -> Self {
        Size {
            cols: 80,
            rows: 24,
            xpixel: 0,
            ypixel: 0,
        }
    }
}

/// OPEN's size on pipes, as Node sends it.
pub(crate) const PIPES_SIZE: Size = Size {
    cols: 0,
    rows: 0,
    xpixel: 0,
    ypixel: 0,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum User {
    Name(String),
    Uid(u32),
}

pub(crate) struct OpenOpts<'a> {
    pub size: Size,
    pub term: Option<&'a str>,
    pub env: &'a [(String, String)],
    pub file: Option<&'a str>,
    pub args: &'a [String],
    pub cwd: Option<&'a str>,
    pub pipes: bool,
    pub connect: Option<u16>,
    pub user: Option<&'a User>,
    /// USER "user" without O_CRITICAL: a guest whose image lacks the account answers "no user user".
    pub as_default: bool,
    /// The session id and the timeout in ms.
    pub detach: Option<(&'a str, u32)>,
}

/// A frame: type, flags, little-endian length, payload. The caller keeps payloads to MAX_FRAME.
pub(crate) fn encode_frame(kind: u8, flags: u8, payload: &[u8]) -> Vec<u8> {
    let mut f = Vec::with_capacity(FRAME_HEADER + payload.len());
    f.push(kind);
    f.push(flags);
    f.extend_from_slice(&(payload.len() as u16).to_le_bytes());
    f.extend_from_slice(payload);
    f
}

/// RESIZE's payload: rows come first, as in struct winsize.
pub(crate) fn encode_resize(size: Size) -> [u8; 8] {
    let mut b = [0u8; 8];
    for (i, v) in [size.rows, size.cols, size.xpixel, size.ypixel]
        .into_iter()
        .enumerate()
    {
        b[i * 2..i * 2 + 2].copy_from_slice(&v.to_le_bytes());
    }
    b
}

/// OPEN's head (version, size) and a way to add one option.
struct Open(Vec<u8>);

impl Open {
    fn new(size: Size) -> Open {
        let mut v = VERSION.to_le_bytes().to_vec();
        v.extend_from_slice(&encode_resize(size));
        Open(v)
    }

    fn opt(&mut self, tag: u8, value: &[u8]) {
        self.0.push(tag);
        self.0
            .extend_from_slice(&(value.len() as u16).to_le_bytes());
        self.0.extend_from_slice(value);
    }

    fn finish(self) -> Result<Vec<u8>, String> {
        if self.0.len() > MAX_FRAME {
            return Err(format!(
                "kwtty: the OPEN frame would be {} bytes (at most {MAX_FRAME}); pass less environment",
                self.0.len()
            ));
        }
        Ok(self.0)
    }
}

fn session_id(id: &str) -> Result<&[u8], String> {
    let ok = (1..=64).contains(&id.len())
        && id
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_' | b'-'));
    if ok {
        Ok(id.as_bytes())
    } else {
        Err(format!(
            "kwtty: session id {id:?} is not 1 to 64 of A-Z a-z 0-9 . _ -"
        ))
    }
}

/// OPEN's payload, in Node's option order. Err: the value the guest would refuse.
pub(crate) fn encode_open(o: &OpenOpts) -> Result<Vec<u8>, String> {
    let mut open = Open::new(o.size);
    let term = o.term.or(if o.pipes || o.connect.is_some() {
        None
    } else {
        Some(DEFAULT_TERM)
    });
    if let Some(t) = term {
        if !(1..=64).contains(&t.len()) || !t.bytes().all(|c| (0x20..=0x7e).contains(&c)) {
            return Err(format!(
                "kwtty: TERM {t:?} is not 1 to 64 printable ASCII characters"
            ));
        }
        open.opt(O_TERM, t.as_bytes());
    }
    for (k, v) in o.env {
        if k.is_empty() || k.contains(['=', '\0']) || v.contains('\0') {
            return Err(format!(
                "kwtty: environment variable {k:?}: a name must be non-empty without \"=\", and neither may contain NUL"
            ));
        }
        let kv = format!("{k}={v}");
        if kv.len() > MAX_FRAME {
            return Err(format!("kwtty: environment variable {k} is too long"));
        }
        open.opt(O_ENV, kv.as_bytes());
    }
    match o.file {
        Some(file) => {
            for a in std::iter::once(file).chain(o.args.iter().map(String::as_str)) {
                if a.contains('\0') {
                    return Err(format!("kwtty: argument {a:?} contains NUL"));
                }
                open.opt(O_ARG | O_CRITICAL, a.as_bytes());
            }
            if file.is_empty() {
                return Err("kwtty: the program name is empty".into());
            }
        }
        None if !o.args.is_empty() => return Err("kwtty: args without a program (file)".into()),
        None => {}
    }
    if let Some(cwd) = o.cwd {
        if cwd.is_empty() || cwd.contains('\0') {
            return Err(format!("kwtty: cwd {cwd:?} is empty or contains NUL"));
        }
        open.opt(O_CWD | O_CRITICAL, cwd.as_bytes());
    }
    if o.pipes {
        open.opt(O_PIPES | O_CRITICAL, &[]);
    }
    if let Some(port) = o.connect {
        if port == 0 {
            return Err("kwtty: TCP port 0 is not an integer from 1 to 65535".into());
        }
        open.opt(O_CONNECT | O_CRITICAL, &port.to_le_bytes());
    } else {
        let u = match o.user {
            None => String::new(),
            Some(User::Uid(n)) => n.to_string(),
            Some(User::Name(s)) => s.clone(),
        };
        let named_ok = !matches!(o.user, Some(User::Name(s)) if s.is_empty()
            || s.encode_utf16().count() > 64
            || s.contains([':', '\n', '\0']));
        if !named_ok {
            return Err(format!(
                "kwtty: user {u:?} is not a uid or a name of 1 to 64 characters without \":\", newline or NUL"
            ));
        }
        // A guest from before USER runs every session as root: it may ignore a request for root or its default.
        let critical = if o.as_default || matches!(u.as_str(), "" | "root" | "0") {
            0
        } else {
            O_CRITICAL
        };
        open.opt(O_USER | critical, u.as_bytes());
    }
    if let Some((id, timeout)) = o.detach {
        if o.pipes || o.connect.is_some() {
            return Err("kwtty: only a session on a pty can be detachable".into());
        }
        let mut v = timeout.to_le_bytes().to_vec();
        v.extend_from_slice(session_id(id)?);
        // Not critical: a guest without DETACH opens an ordinary session.
        open.opt(O_DETACH, &v);
    }
    open.finish()
}

/// ATTACH's OPEN payload: the head, ATTACH (critical) and REPLAY.
pub(crate) fn encode_attach(size: Size, id: &str, replay: bool) -> Result<Vec<u8>, String> {
    let mut open = Open::new(size);
    open.opt(O_ATTACH | O_CRITICAL, session_id(id)?);
    if replay {
        open.opt(O_REPLAY, &[]);
    }
    open.finish()
}

const SIGNALS: [&str; 30] = [
    "HUP", "INT", "QUIT", "ILL", "TRAP", "ABRT", "BUS", "FPE", "KILL", "USR1", "SEGV", "USR2",
    "PIPE", "ALRM", "TERM", "CHLD", "CONT", "STOP", "TSTP", "TTIN", "TTOU", "URG", "XCPU", "XFSZ",
    "VTALRM", "PROF", "WINCH", "IO", "PWR", "SYS",
];

/// "TERM" or "SIGTERM" gives "TERM"; any other text is not one of the 30 names.
pub(crate) fn signal_name(s: &str) -> Option<&'static str> {
    let name = s.strip_prefix("SIG").unwrap_or(s);
    SIGNALS.iter().copied().find(|n| *n == name)
}

/// 128 random bits as 32 hex digits; Err when the system gives no entropy.
pub(crate) fn new_session_id() -> std::io::Result<String> {
    let mut b = [0u8; 16];
    crate::entropy::fill(&mut b)?;
    Ok(b.iter().map(|x| format!("{x:02x}")).collect())
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Frame {
    pub kind: u8,
    pub flags: u8,
    pub payload: Vec<u8>,
}

/// Splits a byte stream into frames, however it is chunked.
#[derive(Default)]
pub(crate) struct FrameParser {
    buf: Vec<u8>,
    /// Where the frames not handed out start: a frame moves no bytes (Node's head offset).
    at: usize,
}

impl FrameParser {
    pub(crate) fn push(&mut self, bytes: &[u8]) {
        if self.at > self.buf.len() / 2 {
            self.buf.drain(..self.at);
            self.at = 0;
        }
        self.buf.extend_from_slice(bytes);
    }

    /// One whole frame, else None.
    pub(crate) fn next(&mut self) -> Option<Frame> {
        let rest = &self.buf[self.at..];
        let head = rest.get(..FRAME_HEADER)?;
        let (kind, flags) = (head[0], head[1]);
        let n = usize::from(u16::from_le_bytes([head[2], head[3]]));
        let payload = rest.get(FRAME_HEADER..FRAME_HEADER + n)?.to_vec();
        self.at += FRAME_HEADER + n;
        if self.at == self.buf.len() {
            self.buf.clear();
            self.at = 0;
        }
        Some(Frame {
            kind,
            flags,
            payload,
        })
    }

    /// Bytes held that next() has not handed out.
    pub(crate) fn buffered(&self) -> usize {
        self.buf.len() - self.at
    }

    /// Takes the bytes held (after CONNECT's OPENED they belong to the stream).
    pub(crate) fn rest(&mut self) -> Vec<u8> {
        let mut rest = std::mem::take(&mut self.buf);
        rest.drain(..std::mem::take(&mut self.at));
        rest
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Exec,
    Chdir,
    User,
}

/// strerror() texts of the errors execvp, chdir and becoming a user give, in musl and glibc.
const STRERROR: [(&str, &str); 25] = [
    ("Argument list too long", "E2BIG"),
    ("Permission denied", "EACCES"),
    ("Resource temporarily unavailable", "EAGAIN"),
    ("Bad address", "EFAULT"),
    ("Invalid argument", "EINVAL"),
    ("I/O error", "EIO"),
    ("Input/output error", "EIO"),
    ("Is a directory", "EISDIR"),
    ("Accessing a corrupted shared library", "ELIBBAD"),
    ("Symbolic link loop", "ELOOP"),
    ("Too many levels of symbolic links", "ELOOP"),
    ("No file descriptors available", "EMFILE"),
    ("Too many open files", "EMFILE"),
    ("Filename too long", "ENAMETOOLONG"),
    ("File name too long", "ENAMETOOLONG"),
    ("Too many open files in system", "ENFILE"),
    ("No such file or directory", "ENOENT"),
    ("Exec format error", "ENOEXEC"),
    ("Out of memory", "ENOMEM"),
    ("Cannot allocate memory", "ENOMEM"),
    ("Not a directory", "ENOTDIR"),
    ("Operation not permitted", "EPERM"),
    ("Stale file handle", "ESTALE"),
    ("Stale NFS file handle", "ESTALE"),
    ("Text file busy", "ETXTBSY"),
];

/// Which start failure a guest ERROR message is, and its errno name where the text is a known one.
pub(crate) fn start_failure(text: &str, truncated: bool) -> Option<(Stage, Option<&'static str>)> {
    if text.starts_with("no user ") {
        return Some((Stage::User, None));
    }
    for (prefix, stage) in [
        ("exec ", Stage::Exec),
        ("chdir ", Stage::Chdir),
        ("cannot become ", Stage::User),
    ] {
        if !text.starts_with(prefix) {
            continue;
        }
        let at = match text.rfind(": ") {
            Some(at) if at >= prefix.len() => at,
            _ => return truncated.then_some((stage, None)),
        };
        let code = if truncated {
            None
        } else {
            let msg = text.get(at + 2..).unwrap_or("");
            STRERROR.iter().find(|(t, _)| *t == msg).map(|(_, c)| *c)
        };
        return Some((stage, code));
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Opened {
    pub version: u16,
    pub features: u32,
    pub pid: u32,
    pub pts: u32,
}

pub(crate) fn decode_opened(payload: &[u8]) -> Result<Opened, String> {
    let Some(b) = payload.get(..14) else {
        return Err(format!("an OPENED frame of {} bytes", payload.len()));
    };
    let u32_at = |i: usize| u32::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]]);
    let version = u16::from_le_bytes([b[0], b[1]]);
    if !(1..=VERSION).contains(&version) {
        return Err(format!(
            "the guest chose version {version} (this client speaks 1 to {VERSION})"
        ));
    }
    Ok(Opened {
        version,
        features: u32_at(2),
        pid: u32_at(6),
        pts: u32_at(10),
    })
}

/// How a session ended (Node's PtyEnd).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    Exited(u8),
    Signaled {
        signal: u8,
        core_dumped: bool,
    },
    /// The host closed it.
    Closed,
    /// Its connection ended without EXIT.
    Lost,
}

/// Node's PtyError codes; `Range` is Node's RangeError.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SessionCode {
    Etimedout,
    Eproto,
    Eremote,
    Econnrefused,
    Aborted,
    Econnreset,
    Econnaborted,
    Epipe,
    Enodev,
    Enoent,
    Enobufs,
    Range,
    /// A mount that the call waited for failed.
    Mount(MountCode),
    /// The host commands that the call waited for failed to link.
    Command(CommandCode),
}

impl SessionCode {
    pub fn name(&self) -> &'static str {
        match self {
            SessionCode::Etimedout => "ETIMEDOUT",
            SessionCode::Eproto => "EPROTO",
            SessionCode::Eremote => "EREMOTE",
            SessionCode::Econnrefused => "ECONNREFUSED",
            SessionCode::Aborted => "ABORTED",
            SessionCode::Econnreset => "ECONNRESET",
            SessionCode::Econnaborted => "ECONNABORTED",
            SessionCode::Epipe => "EPIPE",
            SessionCode::Enodev => "ENODEV",
            SessionCode::Enoent => "ENOENT",
            SessionCode::Enobufs => "ENOBUFS",
            SessionCode::Range => "RangeError",
            SessionCode::Mount(c) => c.name(),
            SessionCode::Command(c) => c.name(),
        }
    }
}

/// A session's failure (Node's PtyError); `stage` and `guest_code` tell why a program did not start.
#[derive(Clone, Debug, PartialEq)]
pub struct SessionError {
    pub code: SessionCode,
    pub message: String,
    pub stage: Option<Stage>,
    pub guest_code: Option<String>,
}

impl SessionError {
    pub(crate) fn new(code: SessionCode, message: impl Into<String>) -> SessionError {
        SessionError {
            code,
            message: message.into(),
            stage: None,
            guest_code: None,
        }
    }
}

impl fmt::Display for SessionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for SessionError {}

/// What an exec gives.
#[derive(Clone, Debug, PartialEq)]
pub struct Output {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub status: End,
}

/// How long a kill that cannot reach the guest waits for EXIT before the hangup.
pub(crate) const KILL_WAIT: Duration = Duration::from_secs(2);
/// RESIZE and SIGNAL frames that wait for their place.
pub(crate) const MAX_CONTROL: usize = 64;

/// Where a stream of the guest's output goes.
pub(crate) enum Sink {
    Pipe(PipeTx),
    Discard,
    Collect {
        buf: Vec<u8>,
        cap: usize,
        over: bool,
    },
}

/// What the session sends as DATA.
pub(crate) enum Input {
    None,
    Pipe(PipeRx),
    Bytes { data: Vec<u8>, sent: usize },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Mode {
    Pty,
    Pipes,
    /// A raw byte stream to this TCP port of the guest after OPENED.
    Connect(u16),
    Attach,
}

#[cfg(test)]
pub(crate) const FUZZ_MODES: &[Mode] = &[Mode::Pty, Mode::Pipes, Mode::Connect(80), Mode::Attach];

/// A live session that has a session id, with the size last set: what a snapshot lists.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Detachable {
    pub id: String,
    pub pid: u32,
    pub pts: u32,
    pub size: Size,
}

#[derive(Clone, Copy)]
pub(crate) struct Exec {
    pub cap: usize,
    pub run_timeout: Option<Duration>,
}

pub(crate) struct OpenSpec {
    pub mode: Mode,
    /// OPEN's payload.
    pub payload: Vec<u8>,
    pub port: u32,
    pub timeout: Duration,
    /// The size last set: OPEN's, then each RESIZE's.
    pub size: Size,
    /// DETACH's id, or the id ATTACH takes over.
    pub detach_id: Option<String>,
    pub exec: Option<Exec>,
}

impl OpenSpec {
    /// A session with OPEN's options `o` (pipes, CONNECT or a pty, DETACH's id kept) through
    /// kwtty on `tty_port`. Err: the text of a value kwtty would refuse.
    pub(crate) fn open(
        o: &OpenOpts,
        tty_port: u32,
        timeout: Duration,
        exec: Option<Exec>,
    ) -> Result<OpenSpec, String> {
        let mode = match o.connect {
            Some(port) => Mode::Connect(port),
            None if o.pipes => Mode::Pipes,
            None => Mode::Pty,
        };
        Ok(OpenSpec {
            mode,
            payload: encode_open(o)?,
            port: tty_port,
            timeout,
            size: o.size,
            detach_id: o.detach.map(|(id, _)| id.to_string()),
            exec,
        })
    }

    /// CONNECT to TCP `port` on the guest's 127.0.0.1 through kwtty on `tty_port`, with Node's
    /// OPEN (size 0x0, no TERM or USER). Err: the text of a port kwtty would refuse.
    pub(crate) fn connect(port: u16, tty_port: u32, timeout: Duration) -> Result<OpenSpec, String> {
        let o = OpenOpts {
            size: PIPES_SIZE,
            term: None,
            env: &[],
            file: None,
            args: &[],
            cwd: None,
            pipes: false,
            connect: Some(port),
            user: None,
            detach: None,
            as_default: false,
        };
        OpenSpec::open(&o, tty_port, timeout, None)
    }

    /// ATTACH to the detachable session `id` with the window `size`, REPLAY when `replay`,
    /// through kwtty on `tty_port`. Err: the text of an id kwtty would refuse.
    pub(crate) fn attach(
        id: &str,
        size: Size,
        replay: bool,
        tty_port: u32,
        timeout: Duration,
    ) -> Result<OpenSpec, String> {
        Ok(OpenSpec {
            mode: Mode::Attach,
            payload: encode_attach(size, id, replay)?,
            port: tty_port,
            timeout,
            size,
            detach_id: Some(id.to_string()),
            exec: None,
        })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Opening {
    pub pid: u32,
    pub pts: u32,
    pub features: u32,
    pub session_id: Option<String>,
}

/// An exec's result.
pub(crate) type ExecResult = Result<Output, SessionError>;
/// A session's end.
pub(crate) type EndResult = Result<End, SessionError>;

/// The caller's side of a session whose input is a pipe: its two results and the input's writer.
pub(crate) struct Streams {
    pub opened: Waiter<Result<Opening, SessionError>>,
    pub ended: Waiter<EndResult>,
    pub input: PipeTx,
}

/// A session's ends: its two results and its streams.
pub(crate) struct Ends {
    pub opened: Completer<Result<Opening, SessionError>>,
    pub ended: Completer<Result<End, SessionError>>,
    /// stdin, the pty's input, or the stream's writing side.
    pub input: Input,
    /// DATA: stdout, the pty's output, or the stream's reading side.
    pub out: Sink,
    /// STDERR; Discard off pipes.
    pub err: Sink,
    pub collected: Option<Completer<Result<Output, SessionError>>>,
}

impl Ends {
    /// An exec's ends: `data`, then end of file; both streams collected up to `cap` each. Also
    /// the waiters of its result and of its end.
    pub(crate) fn exec(data: Vec<u8>, cap: usize) -> (Ends, Waiter<ExecResult>, Waiter<EndResult>) {
        let (opened, _) = oneshot();
        let (ended, ended_w) = oneshot();
        let (collected, collected_w) = oneshot();
        let collect = || Sink::Collect {
            buf: Vec::new(),
            cap,
            over: false,
        };
        let ends = Ends {
            opened,
            ended,
            input: Input::Bytes { data, sent: 0 },
            out: collect(),
            err: collect(),
            collected: Some(collected),
        };
        (ends, collected_w, ended_w)
    }

    /// Ends whose input is a pipe of `cap` bytes and whose output goes to `out` and `err`; also
    /// the caller's side.
    pub(crate) fn streams(cap: usize, out: Sink, err: Sink) -> (Ends, Streams) {
        let (opened, opened_w) = oneshot();
        let (ended, ended_w) = oneshot();
        let (input, input_rx) = pipe(cap);
        let ends = Ends {
            opened,
            ended,
            input: Input::Pipe(input_rx),
            out,
            err,
            collected: None,
        };
        let side = Streams {
            opened: opened_w,
            ended: ended_w,
            input,
        };
        (ends, side)
    }

    /// Ends the session before it starts: its two results and the exec's get `e`.
    pub(crate) fn fail(self, e: SessionError) {
        self.opened.complete(Err(e.clone()));
        self.ended.complete(Err(e.clone()));
        if let Some(c) = self.collected {
            c.complete(Err(e));
        }
    }

    /// `hook` runs when the input has bytes or an output pipe has room again.
    pub(crate) fn on_move(&self, hook: &WakeFn) {
        if let Input::Pipe(rx) = &self.input {
            rx.on_data(hook.clone());
        }
        for sink in [&self.out, &self.err] {
            if let Sink::Pipe(tx) = sink {
                tx.on_room(hook.clone());
            }
        }
    }
}

pub(crate) enum Cmd {
    Resize {
        at: u64,
        size: Size,
    },
    Signal {
        at: u64,
        name: &'static str,
    },
    /// SIGNAL KILL after the input up to `at`; without EXIT within KILL_WAIT, the hangup.
    Kill {
        at: u64,
    },
    Close,
    Reset,
    Cancel,
    /// CONNECT: the host reads no more (SHUTDOWN RCV); what comes is dropped.
    ShutRead,
}

impl Sink {
    /// Takes what fits of `bytes`; a pipe whose reader is gone becomes `Discard`.
    fn put(&mut self, bytes: &[u8]) -> usize {
        match self {
            Sink::Pipe(tx) => match tx.try_write(bytes) {
                Ok(n) => n,
                Err(_) => {
                    *self = Sink::Discard;
                    bytes.len()
                }
            },
            Sink::Discard => bytes.len(),
            Sink::Collect { buf, cap, over } => {
                let keep = cap.saturating_sub(buf.len()).min(bytes.len());
                buf.extend_from_slice(&bytes[..keep]);
                *over |= keep < bytes.len();
                bytes.len()
            }
        }
    }

    /// A collecting sink that went over its cap.
    fn over(&self) -> bool {
        matches!(self, Sink::Collect { over: true, .. })
    }

    /// What a collecting sink holds; it collects no more.
    fn take_collected(&mut self) -> Vec<u8> {
        match std::mem::replace(self, Sink::Discard) {
            Sink::Collect { buf, .. } => buf,
            other => {
                *self = other;
                Vec::new()
            }
        }
    }

    /// What it takes now: a pipe's room; the others take any amount.
    fn room(&self) -> usize {
        match self {
            Sink::Pipe(tx) => tx.room(),
            _ => usize::MAX,
        }
    }

    /// The pipe, when it has no room.
    fn full(&self) -> Option<&PipeTx> {
        match self {
            Sink::Pipe(tx) if tx.room() == 0 => Some(tx),
            _ => None,
        }
    }

    fn end(self, how: PipeEnd) {
        if let Sink::Pipe(tx) = self {
            tx.end(how);
        }
    }
}

/// One largest frame: the most the parser holds.
const ONE_FRAME: usize = FRAME_HEADER + MAX_FRAME;

#[derive(Clone, Copy, Debug, PartialEq)]
enum State {
    Connecting,
    /// Refused; the next connect waits for `retry_at`.
    Retrying,
    /// OPEN goes out, OPENED is awaited.
    Handshake,
    Open,
    Ended,
}

#[derive(Clone, Copy)]
enum Stream {
    Out,
    Err,
}

/// A RESIZE or SIGNAL frame that leaves once the input is framed up to `at`.
struct Control {
    at: u64,
    frame: Vec<u8>,
    resize: bool,
}

fn eproto(what: &str) -> SessionError {
    SessionError::new(SessionCode::Eproto, format!("kwtty: {what}"))
}

pub(crate) fn kernel_gone() -> SessionError {
    SessionError::new(SessionCode::Econnaborted, "kwtty: the kernel exited")
}

/// A cancel before OPENED.
pub(crate) fn aborted() -> SessionError {
    SessionError::new(
        SessionCode::Aborted,
        "kwtty: aborted while opening the session",
    )
}

/// The output stream `name` went over `cap` bytes.
pub(crate) fn over_cap(name: &str, cap: usize) -> SessionError {
    let text =
        format!("kwtty: {name} went over the output cap ({cap} bytes); the program got SIGKILL");
    SessionError::new(SessionCode::Enobufs, text)
}

/// ERROR before OPENED: the guest's text, and the stage of a program that could not start.
fn remote_error(payload: &[u8]) -> SessionError {
    let text = String::from_utf8_lossy(payload);
    let start = start_failure(&text, payload.len() >= ERROR_MAX);
    SessionError {
        code: SessionCode::Eremote,
        message: format!("kwtty: {text}"),
        stage: start.map(|(stage, _)| stage),
        guest_code: start.and_then(|(_, code)| code).map(String::from),
    }
}

fn exit_end(p: &[u8]) -> Result<End, SessionError> {
    let &[how, code, core, ..] = p else {
        return Err(eproto(&format!("an EXIT frame of {} bytes", p.len())));
    };
    match how {
        0 => Ok(End::Exited(code)),
        1 => Ok(End::Signaled {
            signal: code,
            core_dumped: core == 1,
        }),
        _ => Err(eproto(&format!("EXIT with how {how}"))),
    }
}

/// One session: one vsock connection to kwtty, from the connect to its release.
pub(crate) struct Session {
    spec: OpenSpec,
    state: State,
    conn: Option<ConnId>,
    /// The open's deadline, until OPENED.
    deadline: Option<Instant>,
    retry_at: Option<Instant>,
    parser: FrameParser,
    /// A payload its sink had no room for yet, and how much of it went in.
    held: Option<(Stream, Vec<u8>, usize)>,
    /// One built frame (OPEN first) and how much of it went out.
    tx: Vec<u8>,
    tx_at: usize,
    controls: VecDeque<Control>,
    /// Input bytes framed so far.
    framed: u64,
    input_over: bool,
    send_failed: bool,
    opened: Option<Completer<Result<Opening, SessionError>>>,
    ended: Option<Completer<Result<End, SessionError>>>,
    input: Input,
    out: Sink,
    err: Sink,
    collected: Option<Completer<Result<Output, SessionError>>>,
    /// exec: the failure that ends it once EXIT comes (the first stays).
    failure: Option<SessionError>,
    /// exec: when the run timeout passes, from OPENED.
    run_at: Option<Instant>,
    /// The hangup: after a kill (KILL_WAIT), or a CONNECT close that still sends (CLOSE_WAIT).
    hang_up_at: Option<Instant>,
    /// CONNECT: the guest's bytes not in `out` yet, and how many of them went.
    raw: Vec<u8>,
    raw_at: usize,
    /// CONNECT: the reading side is done (the guest's EOF, or ShutRead).
    read_eof: bool,
    /// CONNECT: SHUTDOWN(SEND) went out after the input.
    write_shut: bool,
    /// CONNECT: Close came; the input written so far still goes.
    closing: bool,
    /// What OPENED said, with the session id kept.
    opened_as: Option<Opening>,
}

impl Session {
    pub(crate) fn start(
        mut spec: OpenSpec,
        ends: Ends,
        host: &mut VsockHost,
        now: Instant,
    ) -> Session {
        let tx = encode_frame(T_OPEN, 0, &std::mem::take(&mut spec.payload));
        let mut s = Session {
            deadline: now.checked_add(spec.timeout),
            spec,
            state: State::Connecting,
            conn: None,
            retry_at: None,
            parser: FrameParser::default(),
            held: None,
            tx,
            tx_at: 0,
            controls: VecDeque::new(),
            framed: 0,
            input_over: false,
            send_failed: false,
            opened: Some(ends.opened),
            ended: Some(ends.ended),
            input: ends.input,
            out: ends.out,
            err: ends.err,
            collected: ends.collected,
            failure: None,
            run_at: None,
            hang_up_at: None,
            raw: Vec::new(),
            raw_at: 0,
            read_eof: false,
            write_shut: false,
            closing: false,
            opened_as: None,
        };
        s.connect(host, now);
        s
    }

    /// Its connection until it is released.
    pub(crate) fn conn(&self) -> Option<ConnId> {
        self.conn
    }

    /// An event of its connection.
    pub(crate) fn on_event(&mut self, ev: &Event, host: &mut VsockHost, now: Instant) {
        match ev {
            Event::Established(id) if self.is(*id) && self.state == State::Connecting => {
                self.state = State::Handshake;
            }
            Event::ConnectFailed(id, e) if self.is(*id) && self.state == State::Connecting => {
                if e.code == VsockCode::Econnaborted {
                    return self.kernel_exited(host);
                }
                self.connect_failed(e, host, now);
            }
            Event::Readable(id) | Event::Writable(id) | Event::Closed(id) if self.is(*id) => {}
            _ => return,
        }
        self.pump(host, now);
    }

    /// Moves what can move, both ways.
    pub(crate) fn pump(&mut self, host: &mut VsockHost, now: Instant) {
        if self.talking() {
            self.pump_in(host, now);
        }
        if self.talking() {
            self.pump_out(host, now);
        }
        if self.raw() {
            self.raw_settle(host, now);
        }
        self.release_if_closed(host);
    }

    pub(crate) fn command(&mut self, cmd: Cmd, host: &mut VsockHost, now: Instant) {
        let opening = self.opening();
        match cmd {
            Cmd::Resize { at, size } => {
                self.spec.size = size;
                self.queue(Control {
                    at,
                    frame: encode_frame(T_RESIZE, 0, &encode_resize(size)),
                    resize: true,
                });
            }
            Cmd::Signal { at, name } => self.queue(Control {
                at,
                frame: encode_frame(T_SIGNAL, F_CRITICAL, name.as_bytes()),
                resize: false,
            }),
            Cmd::Kill { at } => self.send_kill(at, now),
            Cmd::Cancel if opening => self.fail_open(aborted(), host, now),
            Cmd::Close | Cmd::Reset if opening => {
                let e = SessionError::new(
                    SessionCode::Econnreset,
                    "kwtty: reset while opening the session",
                );
                self.fail_open(e, host, now);
            }
            Cmd::Close if self.raw() => self.raw_close(now),
            Cmd::Close if self.state == State::Open => self.end(Ok(End::Closed), host, now),
            Cmd::Reset if self.state == State::Open => {
                self.finish(Ok(End::Lost));
                if let Some(id) = self.conn {
                    host.reset(id, now);
                }
            }
            Cmd::Cancel if self.state == State::Open && self.spec.exec.is_some() => {
                let e = SessionError::new(
                    SessionCode::Aborted,
                    "kwtty: exec was cancelled; the program got SIGKILL",
                );
                self.kill(e, now);
            }
            Cmd::ShutRead if self.raw() && !self.read_eof && !self.closing => {
                self.read_eof = true;
                self.drop_raw();
                std::mem::replace(&mut self.out, Sink::Discard).end(PipeEnd::Eof);
                if let Some(id) = self.conn {
                    host.stop_reading(id, now);
                }
            }
            Cmd::Close | Cmd::Reset | Cmd::Cancel | Cmd::ShutRead => {}
        }
        self.pump(host, now);
    }

    pub(crate) fn on_timer(&mut self, host: &mut VsockHost, now: Instant) {
        let due = |t: Option<Instant>| t.is_some_and(|t| now >= t);
        if self.opening() && due(self.deadline) {
            self.fail_open(self.timed_out(), host, now);
        } else if self.state == State::Retrying && due(self.retry_at) {
            self.retry_at = None;
            self.connect(host, now);
        } else if self.state == State::Open && due(self.hang_up_at) {
            self.hang_up(host, now);
        } else if self.state == State::Open && due(self.run_at) {
            let ms = self.run_timeout_ms();
            let e = SessionError::new(
                SessionCode::Etimedout,
                format!("kwtty: the program ran over its run timeout ({ms} ms); it got SIGKILL"),
            );
            self.kill(e, now);
            self.pump(host, now);
        }
        self.release_if_closed(host);
    }

    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        match self.state {
            State::Connecting | State::Handshake => self.deadline,
            State::Retrying => self.deadline.into_iter().chain(self.retry_at).min(),
            State::Open => self.run_at.into_iter().chain(self.hang_up_at).min(),
            State::Ended => None,
        }
    }

    /// The kernel exited: an opening session fails, an open one is lost, and so is an exec whose
    /// OPEN went out; the connection goes.
    pub(crate) fn kernel_exited(&mut self, host: &mut VsockHost) {
        match self.state {
            State::Ended => {}
            State::Open => {
                self.fail_ends(io::ErrorKind::ConnectionAborted, "kwtty: the kernel exited");
                self.finish(Ok(End::Lost));
            }
            // kwtty sends OPENED after the program's exec, which may end the kernel first.
            State::Handshake if self.spec.exec.is_some() && self.open_sent() => {
                self.finish(Ok(End::Lost));
            }
            _ => self.finish(Err(kernel_gone())),
        }
        if let Some(id) = self.conn.take() {
            host.release(id);
        }
    }

    /// Ended, and its connection released.
    pub(crate) fn is_over(&self) -> bool {
        self.state == State::Ended && self.conn.is_none()
    }

    /// The session while it is open and has a session id.
    pub(crate) fn detachable(&self) -> Option<Detachable> {
        let o = self
            .opened_as
            .as_ref()
            .filter(|_| self.state == State::Open)?;
        Some(Detachable {
            id: o.session_id.clone()?,
            pid: o.pid,
            pts: o.pts,
            size: self.spec.size,
        })
    }

    #[cfg(test)]
    pub(crate) fn buffered(&self) -> usize {
        self.parser.buffered()
    }

    #[cfg(test)]
    pub(crate) fn held(&self) -> usize {
        self.held.as_ref().map_or(0, |(_, b, at)| b.len() - at) + self.raw.len() - self.raw_at
    }

    /// The held payload's length and how much of it went in.
    #[cfg(test)]
    pub(crate) fn held_parts(&self) -> Option<(usize, usize)> {
        self.held.as_ref().map(|(_, b, at)| (b.len(), *at))
    }

    #[cfg(test)]
    pub(crate) fn waiting_controls(&self) -> usize {
        self.controls.len()
    }

    fn is(&self, id: ConnId) -> bool {
        self.conn == Some(id)
    }

    fn opening(&self) -> bool {
        matches!(
            self.state,
            State::Connecting | State::Retrying | State::Handshake
        )
    }

    /// In the handshake: the whole OPEN went out (`tx` holds it until OPENED, unless a send failed).
    fn open_sent(&self) -> bool {
        !self.send_failed && self.tx_at == self.tx.len()
    }

    /// Connected: frames go both ways.
    fn talking(&self) -> bool {
        matches!(self.state, State::Handshake | State::Open)
    }

    fn is_connect(&self) -> bool {
        matches!(self.spec.mode, Mode::Connect(_))
    }

    /// CONNECT after OPENED: raw bytes both ways.
    fn raw(&self) -> bool {
        self.state == State::Open && self.is_connect()
    }

    fn timed_out(&self) -> SessionError {
        SessionError::new(
            SessionCode::Etimedout,
            format!(
                "kwtty: no terminal server on vsock port {} within {} ms (is \"kwbox tty serve\" running in the guest?)",
                self.spec.port,
                self.spec.timeout.as_millis()
            ),
        )
    }

    fn connect(&mut self, host: &mut VsockHost, now: Instant) {
        let left = self
            .deadline
            .map_or(self.spec.timeout, |d| d.saturating_duration_since(now));
        if left.is_zero() {
            return self.fail_open(self.timed_out(), host, now);
        }
        match host.connect(self.spec.port, left, now) {
            Ok(id) => {
                self.conn = Some(id);
                self.state = State::Connecting;
            }
            Err(e) => self.fail_open(self.connect_error(&e), host, now),
        }
    }

    /// A refusal waits `RETRY` (at most the time left) and connects again; any other failure ends.
    fn connect_failed(&mut self, e: &VsockError, host: &mut VsockHost, now: Instant) {
        // The host closed the connection before it told of the failure.
        if let Some(id) = self.conn.take() {
            host.release(id);
        }
        if e.code != VsockCode::Econnrefused {
            return self.fail_open(self.connect_error(e), host, now);
        }
        let left = self
            .deadline
            .map_or(RETRY, |d| d.saturating_duration_since(now));
        let wait = RETRY.min(left);
        if wait.is_zero() {
            return self.fail_open(self.timed_out(), host, now);
        }
        self.retry_at = Some(now + wait);
        self.state = State::Retrying;
    }

    fn connect_error(&self, e: &VsockError) -> SessionError {
        let code = match e.code {
            VsockCode::Etimedout => return self.timed_out(),
            VsockCode::Econnaborted => return kernel_gone(),
            VsockCode::Econnrefused => SessionCode::Econnrefused,
            VsockCode::Econnreset => SessionCode::Econnreset,
            VsockCode::Epipe => SessionCode::Epipe,
            VsockCode::Enobufs => SessionCode::Enobufs,
            VsockCode::Enodev => SessionCode::Enodev,
            VsockCode::Eaddrinuse | VsockCode::Einval => SessionCode::Range,
        };
        SessionError::new(code, format!("kwtty: {}", e.message))
    }

    /// Frames from the connection. A payload goes into its sink as far as it fits and the rest
    /// waits, so the session reads only while no payload waits and no pipe is full.
    fn pump_in(&mut self, host: &mut VsockHost, now: Instant) {
        let Some(id) = self.conn else {
            return;
        };
        while self.talking() {
            if self.raw() {
                return self.raw_in(id, host, now);
            }
            if !self.flush_held() {
                // The short write armed the room hook.
                return;
            }
            if let Some(f) = self.parser.next() {
                self.frame(f, host, now);
                continue;
            }
            let mut full = false;
            for tx in [self.out.full(), self.err.full()].into_iter().flatten() {
                tx.want_room();
                full = true;
            }
            if full {
                return;
            }
            match host.read(id, ONE_FRAME - self.parser.buffered(), now) {
                Got::Bytes(b) => self.parser.push(&b),
                Got::Wait => return,
                Got::Eof => return self.conn_ended("the guest closed the connection", host, now),
                Got::Reset(e) if e.code == VsockCode::Econnaborted => {
                    return self.kernel_exited(host);
                }
                Got::Reset(_) => return self.conn_ended("the connection was reset", host, now),
            }
        }
    }

    /// The connection's end of file or reset, which `how` names: before OPENED a failure, else lost.
    fn conn_ended(&mut self, how: &str, host: &mut VsockHost, now: Instant) {
        if self.state == State::Handshake {
            let e = SessionError::new(
                SessionCode::Econnreset,
                format!("kwtty: {how} before OPENED"),
            );
            self.fail_open(e, host, now);
        } else {
            self.end(Ok(End::Lost), host, now);
        }
    }

    /// Writes what fits of the held payload; true when nothing is held any more.
    fn flush_held(&mut self) -> bool {
        let Some((which, bytes, at)) = &mut self.held else {
            return true;
        };
        let sink = match which {
            Stream::Out => &mut self.out,
            Stream::Err => &mut self.err,
        };
        *at += sink.put(&bytes[*at..]);
        if *at >= bytes.len() {
            self.held = None;
        }
        self.held.is_none()
    }

    fn frame(&mut self, f: Frame, host: &mut VsockHost, now: Instant) {
        if self.state == State::Handshake {
            return self.handshake_frame(f, host, now);
        }
        match f.kind {
            T_DATA => self.deliver(Stream::Out, f.payload, now),
            T_STDERR if self.spec.mode == Mode::Pipes => {
                self.deliver(Stream::Err, f.payload, now);
            }
            T_EXIT => self.end(exit_end(&f.payload), host, now),
            T_ERROR => {
                let text = String::from_utf8_lossy(&f.payload);
                let e = SessionError::new(SessionCode::Eremote, format!("kwtty: {text}"));
                self.end(Err(e), host, now);
            }
            T_OPENED => self.end(Err(eproto("a second OPENED")), host, now),
            kind if f.flags & F_CRITICAL != 0 => {
                let e = eproto(&format!("an unknown critical frame (type {kind})"));
                self.end(Err(e), host, now);
            }
            _ => {}
        }
    }

    /// A frame before OPENED (tty.ts readOpened).
    fn handshake_frame(&mut self, f: Frame, host: &mut VsockHost, now: Instant) {
        match f.kind {
            T_OPENED => match decode_opened(&f.payload) {
                Ok(o) if self.is_connect() && o.features & FEAT_CONNECT == 0 => {
                    let e = eproto("the guest opened a session without the CONNECT feature");
                    self.fail_open(e, host, now);
                }
                Ok(o) => self.on_opened(o, now),
                Err(text) => self.fail_open(eproto(&text), host, now),
            },
            T_ERROR => {
                let e = self.open_error(remote_error(&f.payload));
                self.fail_open(e, host, now);
            }
            kind if matches!(kind, T_DATA | T_EXIT) || f.flags & F_CRITICAL != 0 => {
                self.fail_open(
                    eproto(&format!("frame type {kind} before OPENED")),
                    host,
                    now,
                );
            }
            _ => {}
        }
    }

    /// ERROR before OPENED as Node reads it on CONNECT (a refused port) and ATTACH (no session).
    fn open_error(&self, e: SessionError) -> SessionError {
        let older = "kwtty: the guest's kwtty cannot reattach sessions (it is older than ATTACH)";
        let text = e.message.as_str();
        match self.spec.mode {
            Mode::Connect(_) if text.starts_with("kwtty: ECONNREFUSED:") => {
                SessionError::new(SessionCode::Econnrefused, e.message)
            }
            Mode::Attach if text.starts_with("kwtty: ENOENT:") => {
                SessionError::new(SessionCode::Enoent, e.message)
            }
            Mode::Attach if text == "kwtty: unknown critical OPEN option" => {
                SessionError::new(SessionCode::Enoent, older)
            }
            _ => e,
        }
    }

    fn on_opened(&mut self, o: Opened, now: Instant) {
        // A guest without DETACH ignored the option: an ordinary session. ATTACH names its own.
        let session_id = self
            .spec
            .detach_id
            .clone()
            .filter(|_| self.spec.mode == Mode::Attach || o.features & FEAT_DETACH != 0);
        self.state = State::Open;
        self.deadline = None;
        if self.is_connect() {
            // The bytes that came with OPENED are the stream's first.
            self.raw = self.parser.rest();
        }
        if let Some(Exec {
            run_timeout: Some(t),
            ..
        }) = self.spec.exec
        {
            self.run_at = now.checked_add(t);
        }
        let opening = Opening {
            pid: o.pid,
            pts: o.pts,
            features: o.features,
            session_id,
        };
        self.opened_as = Some(opening.clone());
        if let Some(c) = self.opened.take() {
            c.complete(Ok(opening));
        }
    }

    fn deliver(&mut self, which: Stream, payload: Vec<u8>, now: Instant) {
        if !payload.is_empty() {
            self.held = Some((which, payload, 0));
            self.flush_held();
        }
        let (sink, name) = match which {
            Stream::Out => (&self.out, "stdout"),
            Stream::Err => (&self.err, "stderr"),
        };
        if sink.over()
            && let Some(Exec { cap, .. }) = self.spec.exec
        {
            self.kill(over_cap(name, cap), now);
        }
    }

    /// The frame being written, then the next ones, while the guest's credit lasts.
    fn pump_out(&mut self, host: &mut VsockHost, now: Instant) {
        let Some(id) = self.conn else {
            return;
        };
        loop {
            if self.tx_at < self.tx.len() {
                match host.write(id, &self.tx[self.tx_at..], now) {
                    Ok(n) => self.tx_at += n,
                    Err(e) if e.code == VsockCode::Econnaborted => {
                        return self.kernel_exited(host);
                    }
                    Err(e) if self.raw() && e.code == VsockCode::Econnreset => {
                        return self.raw_reset(&e, host, now);
                    }
                    Err(_) => return self.stop_sending(),
                }
                if self.tx_at < self.tx.len() {
                    // Writable comes with the credit.
                    return;
                }
            }
            if self.state != State::Open || self.send_failed {
                return;
            }
            let Some(f) = self.next_frame() else {
                return;
            };
            self.tx = f;
            self.tx_at = 0;
        }
    }

    /// A control frame whose place came, else DATA up to the next control's place, else EOF; on
    /// CONNECT the input's raw bytes.
    fn next_frame(&mut self) -> Option<Vec<u8>> {
        loop {
            if let Some(c) = self.controls.front()
                && (c.at <= self.framed || self.input_over)
            {
                return self.controls.pop_front().map(|c| c.frame);
            }
            if self.input_over {
                return None;
            }
            let raw = self.is_connect();
            let max = match self.controls.front() {
                _ if raw => MAX_FRAME,
                None => MAX_WRITE,
                Some(c) => {
                    usize::try_from(c.at - self.framed).map_or(MAX_WRITE, |n| n.min(MAX_WRITE))
                }
            };
            match self.take_input(max) {
                Read::Bytes(b) => {
                    self.framed += b.len() as u64;
                    return Some(if raw { b } else { encode_frame(T_DATA, 0, &b) });
                }
                Read::Empty => return None,
                Read::End(_) => {
                    self.input_over = true;
                    if self.spec.mode == Mode::Pipes {
                        return Some(encode_frame(T_EOF, 0, &[]));
                    }
                }
            }
        }
    }

    /// Up to `max` input bytes; a failed end counts as the end, as Node's abort sends EOF.
    fn take_input(&mut self, max: usize) -> Read {
        match &mut self.input {
            Input::None => Read::End(PipeEnd::Eof),
            Input::Pipe(rx) => rx.try_read(max),
            Input::Bytes { data, sent } => {
                let n = data.len().saturating_sub(*sent).min(max);
                if n == 0 {
                    return Read::End(PipeEnd::Eof);
                }
                *sent += n;
                Read::Bytes(data[*sent - n..*sent].to_vec())
            }
        }
    }

    /// The connection takes no more: the input's writer hears of it.
    fn stop_sending(&mut self) {
        self.send_failed = true;
        if let Input::Pipe(rx) = &self.input {
            rx.fail(io::ErrorKind::BrokenPipe, "kwtty: the connection failed");
        }
        self.controls.clear();
        self.tx = Vec::new();
        self.tx_at = 0;
    }

    /// A RESIZE replaces a waiting RESIZE that is last in the line; past the bound a frame is dropped.
    fn queue(&mut self, c: Control) {
        // A raw stream has no frames to put them between.
        if self.state == State::Ended || self.send_failed || self.is_connect() {
            return;
        }
        let n = self.controls.len();
        match self.controls.back_mut() {
            Some(last) if c.resize && last.resize => *last = c,
            _ if n < MAX_CONTROL => self.controls.push_back(c),
            _ => {}
        }
    }

    /// exec failed with `e` (the first failure stays): what was collected and the input not sent
    /// yet are dropped, SIGNAL KILL goes next, and EXIT, or the hangup at KILL_WAIT, ends it.
    fn kill(&mut self, e: SessionError, now: Instant) {
        if self.failure.is_some() || self.state != State::Open {
            return;
        }
        self.failure = Some(e);
        self.out = Sink::Discard;
        self.err = Sink::Discard;
        self.held = None;
        self.input = Input::None;
        self.input_over = true;
        self.run_at = None;
        self.send_kill(self.framed, now);
    }

    /// SIGNAL KILL once the input is framed up to `at`; an open session without EXIT by
    /// KILL_WAIT is hung up (`on_timer`).
    fn send_kill(&mut self, at: u64, now: Instant) {
        self.queue(Control {
            at,
            frame: encode_frame(T_SIGNAL, F_CRITICAL, b"KILL"),
            resize: false,
        });
        if self.state == State::Open && self.hang_up_at.is_none() {
            self.hang_up_at = now.checked_add(KILL_WAIT);
        }
    }

    /// A kill without EXIT by KILL_WAIT (kwtty does not read behind a full stdin), or a CONNECT
    /// close still sending at CLOSE_WAIT: the session is hung up (SIGHUP), then reset.
    fn hang_up(&mut self, host: &mut VsockHost, now: Instant) {
        self.end(Ok(End::Closed), host, now);
        if let Some(id) = self.conn {
            host.reset(id, now);
        }
    }

    /// The input's writer, and on CONNECT the reader of `out`, get `kind`.
    fn fail_ends(&mut self, kind: io::ErrorKind, msg: &str) {
        if let Input::Pipe(rx) = &self.input {
            rx.fail(kind, msg);
        }
        if self.raw() {
            let end = PipeEnd::Failed(kind, msg.to_string());
            std::mem::replace(&mut self.out, Sink::Discard).end(end);
        }
    }

    /// CONNECT: the guest's bytes go to `out` while it has room; its end of file ends `out`.
    fn raw_in(&mut self, id: ConnId, host: &mut VsockHost, now: Instant) {
        while self.raw() && !self.read_eof {
            if !self.flush_raw() {
                // The short write armed the room hook.
                return;
            }
            if let Some(tx) = self.out.full() {
                tx.want_room();
                return;
            }
            match host.read(id, self.out.room().min(MAX_FRAME), now) {
                Got::Bytes(b) => {
                    self.raw = b;
                    self.raw_at = 0;
                }
                Got::Wait => return,
                Got::Eof => {
                    self.read_eof = true;
                    std::mem::replace(&mut self.out, Sink::Discard).end(PipeEnd::Eof);
                }
                Got::Reset(e) if e.code == VsockCode::Econnaborted => {
                    return self.kernel_exited(host);
                }
                Got::Reset(e) => return self.raw_reset(&e, host, now),
            }
        }
    }

    /// CONNECT: writes what fits of the guest's bytes held; true when none is left.
    fn flush_raw(&mut self) -> bool {
        if self.raw_at < self.raw.len() {
            self.raw_at += self.out.put(&self.raw[self.raw_at..]);
        }
        self.raw_at >= self.raw.len()
    }

    fn drop_raw(&mut self) {
        self.raw = Vec::new();
        self.raw_at = 0;
    }

    /// CONNECT: a reset fails both ways and the session is lost.
    fn raw_reset(&mut self, e: &VsockError, host: &mut VsockHost, now: Instant) {
        self.fail_ends(
            io::ErrorKind::ConnectionReset,
            &format!("kwtty: {}", e.message),
        );
        self.end(Ok(End::Lost), host, now);
    }

    /// CONNECT's close: what was not read goes; the input written so far still goes, until
    /// CLOSE_WAIT at most (then the hangup).
    fn raw_close(&mut self, now: Instant) {
        if self.closing {
            return;
        }
        self.closing = true;
        self.drop_raw();
        std::mem::replace(&mut self.out, Sink::Discard).end(PipeEnd::Eof);
        if let Input::Pipe(rx) = &self.input {
            rx.fail(io::ErrorKind::BrokenPipe, "kwtty: the stream was closed");
        }
        if self.hang_up_at.is_none() {
            self.hang_up_at = now.checked_add(CLOSE_WAIT);
        }
    }

    /// CONNECT: the input's end goes as SHUTDOWN(SEND) after its bytes; both ways done (on a
    /// close: the input sent) ends the session.
    fn raw_settle(&mut self, host: &mut VsockHost, now: Instant) {
        let Some(id) = self.conn else {
            return;
        };
        // After the guest's EOF or ShutRead no read is left to meet a reset or the kernel's exit.
        match host.reset_error(id).filter(|_| self.read_eof) {
            Some(e) if e.code == VsockCode::Econnaborted => return self.kernel_exited(host),
            Some(e) => return self.raw_reset(&e, host, now),
            None => {}
        }
        // next_frame reads the input's end only once the bytes before it are out.
        let sent = self.input_over;
        if sent && !self.closing && !self.write_shut {
            host.shutdown_write(id, now);
            self.write_shut = true;
        }
        let writing = !(sent || self.send_failed) && host.state(id) == ConnState::Established;
        if (self.read_eof || self.closing) && !writing {
            self.end(Ok(End::Closed), host, now);
        }
    }

    fn run_timeout_ms(&self) -> u128 {
        self.spec
            .exec
            .as_ref()
            .and_then(|e| e.run_timeout)
            .map_or(0, |t| t.as_millis())
    }

    /// An exec's result for the end `end`: its output, or the failure, or ECONNRESET when the
    /// session ended without EXIT.
    fn exec_result(&mut self, end: &Result<End, SessionError>) -> Result<Output, SessionError> {
        let (stdout, stderr) = (self.out.take_collected(), self.err.take_collected());
        match end {
            Ok(End::Closed | End::Lost) => Err(SessionError::new(
                SessionCode::Econnreset,
                "kwtty: the session was lost before the program exited (did the kernel exit?)",
            )),
            Ok(status) => Ok(Output {
                stdout,
                stderr,
                status: status.clone(),
            }),
            Err(e) => Err(e.clone()),
        }
    }

    /// The open failed: both results get `e` and a connection that exists is reset.
    fn fail_open(&mut self, e: SessionError, host: &mut VsockHost, now: Instant) {
        self.finish(Err(e));
        if let Some(id) = self.conn {
            host.reset(id, now);
        }
        self.release_if_closed(host);
    }

    /// The open session ends and hangs up.
    fn end(&mut self, end: Result<End, SessionError>, host: &mut VsockHost, now: Instant) {
        self.finish(end);
        if let Some(id) = self.conn {
            host.close(id, now);
        }
    }

    /// Sets the end once: the sinks end, the input goes, then the results are set.
    fn finish(&mut self, end: Result<End, SessionError>) {
        if self.state == State::Ended {
            return;
        }
        self.state = State::Ended;
        let end = match self.failure.take() {
            Some(e) => Err(e),
            None => end,
        };
        let collected = self.collected.take().map(|c| (c, self.exec_result(&end)));
        let how = match &end {
            Ok(_) => PipeEnd::Eof,
            Err(e) => PipeEnd::Failed(io::ErrorKind::Other, e.message.clone()),
        };
        for sink in [&mut self.out, &mut self.err] {
            std::mem::replace(sink, Sink::Discard).end(how.clone());
        }
        self.input = Input::None;
        self.held = None;
        self.controls.clear();
        self.tx = Vec::new();
        self.tx_at = 0;
        self.parser = FrameParser::default();
        self.deadline = None;
        self.retry_at = None;
        self.run_at = None;
        self.hang_up_at = None;
        self.drop_raw();
        // Only an error ends a session before OPENED.
        if let (Some(c), Err(e)) = (self.opened.take(), &end) {
            c.complete(Err(e.clone()));
        }
        if let Some((c, r)) = collected {
            c.complete(r);
        }
        if let Some(c) = self.ended.take() {
            c.complete(end);
        }
    }

    /// An ended session lets its connection go once the connection is closed.
    fn release_if_closed(&mut self, host: &mut VsockHost) {
        if self.state == State::Ended
            && let Some(id) = self.conn
            && host.state(id) == ConnState::Closed
        {
            host.release(id);
            self.conn = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn size(cols: u16, rows: u16) -> Size {
        Size {
            cols,
            rows,
            xpixel: 0,
            ypixel: 0,
        }
    }

    fn opts(size: Size) -> OpenOpts<'static> {
        OpenOpts {
            size,
            term: None,
            env: &[],
            file: None,
            args: &[],
            cwd: None,
            pipes: false,
            connect: None,
            user: None,
            detach: None,
            as_default: false,
        }
    }

    /// An option: tag, little-endian length, value.
    fn opt(tag: u8, v: &[u8]) -> Vec<u8> {
        let mut o = vec![tag];
        o.extend_from_slice(&(v.len() as u16).to_le_bytes());
        o.extend_from_slice(v);
        o
    }

    fn cat(parts: &[&[u8]]) -> Vec<u8> {
        parts.concat()
    }

    const HEAD_80X24: [u8; 10] = [1, 0, 0x18, 0, 0x50, 0, 0, 0, 0, 0];
    const HEAD_ZERO: [u8; 10] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0];

    #[test]
    fn a_frame_is_type_flags_and_a_little_endian_length() {
        assert_eq!(encode_frame(T_DATA, 0, b"hi"), [2, 0, 2, 0, b'h', b'i']);
        assert_eq!(
            encode_frame(T_SIGNAL, F_CRITICAL, b"TERM"),
            [6, 1, 4, 0, b'T', b'E', b'R', b'M']
        );
        let big = encode_frame(T_DATA, 0, &vec![0u8; MAX_FRAME]);
        assert_eq!(&big[..4], [2, 0, 0xff, 0xff]);
        assert_eq!(big.len(), FRAME_HEADER + MAX_FRAME);
    }

    fn three_frames() -> (Vec<u8>, Vec<Frame>) {
        let big = vec![7u8; MAX_FRAME];
        let mut wire = encode_frame(T_DATA, 0, b"ab");
        wire.extend(encode_frame(9, 0, b""));
        wire.extend(encode_frame(T_DATA, 0, &big));
        let frame = |kind, payload: &[u8]| Frame {
            kind,
            flags: 0,
            payload: payload.to_vec(),
        };
        let frames = vec![frame(T_DATA, b"ab"), frame(9, b""), frame(T_DATA, &big)];
        (wire, frames)
    }

    fn drain(p: &mut FrameParser) -> Vec<Frame> {
        std::iter::from_fn(|| p.next()).collect()
    }

    #[test]
    fn the_parser_takes_frames_however_they_are_split() {
        let (wire, want) = three_frames();
        let mut bytewise = FrameParser::default();
        let mut got = vec![];
        for b in &wire {
            bytewise.push(std::slice::from_ref(b));
            got.extend(drain(&mut bytewise));
        }
        assert_eq!(got, want);
        assert_eq!(bytewise.buffered(), 0);

        let mut halves = FrameParser::default();
        let mid = wire.len() / 2;
        halves.push(&wire[..mid]);
        let mut got = drain(&mut halves);
        halves.push(&wire[mid..]);
        got.extend(drain(&mut halves));
        assert_eq!(got, want);
        assert_eq!(halves.buffered(), 0);

        let mut once = FrameParser::default();
        once.push(&wire);
        assert_eq!(drain(&mut once), want);
        assert_eq!(once.buffered(), 0);

        let mut partial = FrameParser::default();
        partial.push(&[2, 0, 5]);
        assert_eq!(partial.next(), None);
        assert_eq!(partial.buffered(), 3);
    }

    #[test]
    fn the_parser_takes_a_buffer_of_empty_frames_in_linear_time() {
        const FRAMES: usize = 1 << 20;
        let mut p = FrameParser::default();
        p.push(&[9, 0, 0, 0].repeat(FRAMES));
        // Copying the rest at every frame would move about 2 TiB here.
        let t = std::time::Instant::now();
        let mut n = 0;
        while let Some(f) = p.next() {
            assert_eq!((f.kind, f.payload.len()), (9, 0));
            n += 1;
            if n % 4096 == 0 {
                let took = t.elapsed();
                assert!(took.as_secs() < 2, "{n} of {FRAMES} frames in {took:?}");
            }
        }
        assert_eq!((n, p.buffered()), (FRAMES, 0));
        assert!(t.elapsed().as_secs() < 2, "{:?}", t.elapsed());
        // A push after the frames were taken keeps the order.
        p.push(&encode_frame(T_DATA, 0, b"ab"));
        p.push(&[T_DATA, 0, 1]);
        assert_eq!(p.next().map(|f| f.payload), Some(b"ab".to_vec()));
        assert_eq!((p.next(), p.buffered()), (None, 3));
        p.push(b"\0c");
        assert_eq!(p.next().map(|f| f.payload), Some(b"c".to_vec()));
    }

    #[test]
    fn rest_hands_out_what_follows_the_frames() {
        let mut p = FrameParser::default();
        let mut wire = encode_frame(T_OPENED, 0, &[0; 14]);
        wire.extend_from_slice(b"raw");
        p.push(&wire);
        assert_eq!(p.next().map(|f| f.kind), Some(T_OPENED));
        assert_eq!(p.rest(), b"raw");
        assert_eq!(p.buffered(), 0);
    }

    #[test]
    fn open_for_a_pty_carries_the_version_the_size_term_env_and_user() {
        let env = [("A".to_string(), "1".to_string())];
        let o = OpenOpts {
            env: &env,
            ..opts(size(100, 30))
        };
        assert_eq!(
            encode_open(&o).unwrap(),
            cat(&[
                &[1, 0, 0x1e, 0, 0x64, 0, 0, 0, 0, 0],
                &opt(O_TERM, DEFAULT_TERM.as_bytes()),
                &opt(O_ENV, b"A=1"),
                &opt(O_USER, b""),
            ])
        );
    }

    #[test]
    fn open_with_a_program_has_critical_arg_and_cwd_after_term_and_env() {
        let args = ["-c".to_string(), "x".to_string()];
        let o = OpenOpts {
            file: Some("sh"),
            args: &args,
            cwd: Some("/tmp"),
            ..opts(Size::default())
        };
        assert_eq!(
            encode_open(&o).unwrap(),
            cat(&[
                &HEAD_80X24,
                &opt(O_TERM, DEFAULT_TERM.as_bytes()),
                &[0x83, 2, 0, b's', b'h'],
                &[0x83, 2, 0, b'-', b'c'],
                &[0x83, 1, 0, b'x'],
                &[0x84, 4, 0, b'/', b't', b'm', b'p'],
                &opt(O_USER, b""),
            ])
        );
    }

    #[test]
    fn open_on_pipes_has_a_critical_pipes_option_and_no_term() {
        let o = OpenOpts {
            file: Some("ls"),
            pipes: true,
            ..opts(size(0, 0))
        };
        let want = cat(&[
            &HEAD_ZERO,
            &[0x83, 2, 0, b'l', b's'],
            &[0x85, 0, 0],
            &[7, 0, 0],
        ]);
        assert_eq!(encode_open(&o).unwrap(), want);

        let o = OpenOpts {
            term: Some("vt100"),
            ..o
        };
        let want = cat(&[
            &HEAD_ZERO,
            &opt(O_TERM, b"vt100"),
            &[0x83, 2, 0, b'l', b's'],
            &[0x85, 0, 0],
            &[7, 0, 0],
        ]);
        assert_eq!(encode_open(&o).unwrap(), want);
    }

    #[test]
    fn open_for_connect_has_a_critical_port_and_no_user() {
        let o = OpenOpts {
            connect: Some(7000),
            ..opts(size(0, 0))
        };
        assert_eq!(
            encode_open(&o).unwrap(),
            cat(&[&HEAD_ZERO, &[0x86, 2, 0, 0x58, 0x1b]])
        );
    }

    #[test]
    fn user_is_critical_unless_it_is_the_default_or_root() {
        let user_option = |u: Option<&User>| {
            let o = OpenOpts {
                user: u,
                ..opts(size(0, 0))
            };
            let all = encode_open(&o).unwrap();
            // After the head and the TERM option.
            all[10 + 3 + DEFAULT_TERM.len()..].to_vec()
        };
        let name = |s: &str| User::Name(s.to_string());
        assert_eq!(user_option(Some(&name("kw"))), [0x87, 2, 0, b'k', b'w']);
        assert_eq!(user_option(Some(&name("root"))), opt(7, b"root"));
        assert_eq!(user_option(Some(&User::Uid(0))), [7, 1, 0, b'0']);
        assert_eq!(user_option(Some(&User::Uid(1000))), opt(0x87, b"1000"));
        assert_eq!(user_option(None), [7, 0, 0]);
    }

    #[test]
    fn detach_is_not_critical_and_carries_the_timeout_and_the_id() {
        let id = "0123456789abcdef0123456789abcdef";
        let o = OpenOpts {
            detach: Some((id, 5000)),
            as_default: false,
            ..opts(size(0, 0))
        };
        let all = encode_open(&o).unwrap();
        let tail = &all[10 + 3 + DEFAULT_TERM.len() + 3..];
        let mut want = vec![8, 0x24, 0, 0x88, 0x13, 0, 0];
        want.extend_from_slice(id.as_bytes());
        assert_eq!(tail, want);
    }

    #[test]
    fn attach_is_critical_and_replay_is_optional() {
        let with = encode_attach(size(90, 20), "abc", true).unwrap();
        let head = [1, 0, 0x14, 0, 0x5a, 0, 0, 0, 0, 0];
        assert_eq!(
            with,
            cat(&[&head, &[0x89, 3, 0, b'a', b'b', b'c'], &[0x0a, 0, 0]])
        );
        let without = encode_attach(size(90, 20), "abc", false).unwrap();
        assert_eq!(without, cat(&[&head, &[0x89, 3, 0, b'a', b'b', b'c']]));
    }

    fn refused(o: &OpenOpts, field: &str) {
        let e = encode_open(o).expect_err(field);
        assert!(e.contains(field), "{e:?} should name {field:?}");
    }

    #[test]
    fn values_the_guest_would_refuse_are_refused_first() {
        let s = Size::default();
        for term in ["", "a\tb", "caf\u{e9}", &"x".repeat(65)] {
            let o = OpenOpts {
                term: Some(term),
                ..opts(s)
            };
            refused(&o, "TERM");
        }
        for term in ["a\x7fb", "\x1f"] {
            let o = OpenOpts {
                term: Some(term),
                ..opts(s)
            };
            refused(&o, "TERM");
        }
        for (k, v) in [("", "v"), ("a=b", "v"), ("a\0", "v"), ("a", "v\0")] {
            let env = [(k.to_string(), v.to_string())];
            refused(
                &OpenOpts {
                    env: &env,
                    ..opts(s)
                },
                "environment variable",
            );
        }
        let env = [("K".to_string(), "v".repeat(MAX_FRAME))];
        refused(
            &OpenOpts {
                env: &env,
                ..opts(s)
            },
            "too long",
        );
        let args = ["a\0".to_string()];
        let o = OpenOpts {
            file: Some("sh"),
            args: &args,
            ..opts(s)
        };
        refused(&o, "NUL");
        refused(
            &OpenOpts {
                file: Some("a\0"),
                ..opts(s)
            },
            "NUL",
        );
        refused(
            &OpenOpts {
                file: Some(""),
                ..opts(s)
            },
            "program name",
        );
        let args = ["x".to_string()];
        refused(
            &OpenOpts {
                args: &args,
                ..opts(s)
            },
            "without a program",
        );
        for cwd in ["", "a\0"] {
            refused(
                &OpenOpts {
                    cwd: Some(cwd),
                    ..opts(s)
                },
                "cwd",
            );
        }
        refused(
            &OpenOpts {
                connect: Some(0),
                ..opts(s)
            },
            "port",
        );
        for bad in ["", "a:b", "a\nb", "a\0", &"u".repeat(65)] {
            let u = User::Name(bad.to_string());
            refused(
                &OpenOpts {
                    user: Some(&u),
                    ..opts(s)
                },
                "user",
            );
        }
        let detach = "kwtty: only a session on a pty can be detachable";
        let o = OpenOpts {
            pipes: true,
            detach: Some(("abc", 0)),
            as_default: false,
            ..opts(s)
        };
        assert_eq!(encode_open(&o).unwrap_err(), detach);
        let o = OpenOpts {
            connect: Some(80),
            detach: Some(("abc", 0)),
            as_default: false,
            ..opts(s)
        };
        assert_eq!(encode_open(&o).unwrap_err(), detach);
        for id in ["", "a b", "a/b", &"a".repeat(65)] {
            refused(
                &OpenOpts {
                    detach: Some((id, 0)),
                    as_default: false,
                    ..opts(s)
                },
                "session id",
            );
            assert!(
                encode_attach(s, id, false)
                    .unwrap_err()
                    .contains("session id")
            );
        }
        // Too much environment for one OPEN frame.
        let env: Vec<(String, String)> = (0..3)
            .map(|i| (format!("K{i}"), "v".repeat(30_000)))
            .collect();
        refused(
            &OpenOpts {
                env: &env,
                ..opts(s)
            },
            "the OPEN frame",
        );
    }

    #[test]
    fn start_failures_give_the_stage_and_the_guests_errno_name() {
        use Stage::*;
        let f = |t| start_failure(t, false);
        let cut = |t| start_failure(t, true);
        assert_eq!(
            f("exec /no/such: No such file or directory"),
            Some((Exec, Some("ENOENT")))
        );
        assert_eq!(
            f("exec /x: Permission denied"),
            Some((Exec, Some("EACCES")))
        );
        assert_eq!(
            f("chdir /d: Not a directory"),
            Some((Chdir, Some("ENOTDIR")))
        );
        assert_eq!(f("no user bob"), Some((User, None)));
        assert_eq!(
            f("cannot become bob: Operation not permitted"),
            Some((User, Some("EPERM")))
        );
        assert_eq!(
            f("exec /x: Symbolic link loop"),
            Some((Exec, Some("ELOOP")))
        );
        assert_eq!(
            f("exec /x: Too many levels of symbolic links"),
            Some((Exec, Some("ELOOP")))
        );
        assert_eq!(f("exec /x: Something new"), Some((Exec, None)));
        assert_eq!(
            f("exec a: b: Text file busy"),
            Some((Exec, Some("ETXTBSY")))
        );
        assert_eq!(
            f("exec : No such file or directory"),
            Some((Exec, Some("ENOENT")))
        );
        assert_eq!(f("forkpty: Out of memory"), None);
        assert_eq!(f("kwtty: exec /x: No such file or directory"), None);
        assert_eq!(f("ENOENT: no detachable session 00"), None);
        assert_eq!(f("unknown critical OPEN option"), None);
        let long = format!("exec /{}: Permission denied", "a".repeat(220));
        assert_eq!(cut(&long), Some((Exec, None)));
        let no_colon = format!("exec /{}", "a".repeat(250));
        assert_eq!(cut(&no_colon), Some((Exec, None)));
        assert_eq!(cut("exec /x: Permission denied"), Some((Exec, None)));
        assert_eq!(cut("chdir /d: Not a directory"), Some((Chdir, None)));
        assert_eq!(cut("no user bob"), Some((User, None)));
        assert_eq!(f("exec foo"), None);
        assert_eq!(cut("exec foo"), Some((Exec, None)));
        assert_eq!(f("boom"), None);
        assert_eq!(cut("boom"), None);
    }

    #[test]
    fn every_strerror_text_maps_to_its_errno_name() {
        assert_eq!(STRERROR.len(), 25);
        for (text, code) in STRERROR {
            let got = start_failure(&format!("exec x: {text}"), false);
            assert_eq!(got, Some((Stage::Exec, Some(code))), "{text}");
        }
    }

    #[test]
    fn opened_is_14_bytes_with_version_features_pid_and_pts() {
        let b = [1, 0, 0x0f, 0, 0, 0, 0x4d, 0, 0, 0, 3, 0, 0, 0];
        assert_eq!(
            decode_opened(&b),
            Ok(Opened {
                version: 1,
                features: 15,
                pid: 77,
                pts: 3
            })
        );
        assert_eq!(
            decode_opened(&b[..13]).unwrap_err(),
            "an OPENED frame of 13 bytes"
        );
        let mut v = b;
        v[0] = 0;
        assert_eq!(
            decode_opened(&v).unwrap_err(),
            "the guest chose version 0 (this client speaks 1 to 1)"
        );
        v[0] = 2;
        assert_eq!(
            decode_opened(&v).unwrap_err(),
            "the guest chose version 2 (this client speaks 1 to 1)"
        );
    }

    #[test]
    fn signal_names_take_or_leave_the_sig_prefix() {
        assert_eq!(signal_name("TERM"), Some("TERM"));
        assert_eq!(signal_name("SIGTERM"), Some("TERM"));
        assert_eq!(signal_name("TERMX"), None);
        assert_eq!(signal_name("SIGTERMX"), None);
        assert_eq!(SIGNALS.len(), 30);
        for n in SIGNALS {
            assert_eq!(signal_name(n), Some(n));
            assert_eq!(signal_name(&format!("SIG{n}")), Some(n));
        }
        for bad in ["term", "SIGNOPE", "", "SIG"] {
            assert_eq!(signal_name(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn a_session_id_is_32_hex_digits_and_differs_each_time() {
        let (a, b) = (new_session_id().unwrap(), new_session_id().unwrap());
        for id in [&a, &b] {
            assert_eq!(id.len(), 32);
            assert!(id.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')));
        }
        assert_ne!(a, b);
    }

    #[test]
    fn resize_is_rows_cols_and_the_pixels() {
        assert_eq!(encode_resize(size(132, 50)), [0x32, 0, 0x84, 0, 0, 0, 0, 0]);
        let all = Size {
            cols: 1,
            rows: 2,
            xpixel: 3,
            ypixel: 4,
        };
        assert_eq!(encode_resize(all), [2, 0, 1, 0, 3, 0, 4, 0]);
    }

    #[test]
    fn the_accepted_lower_and_charset_edges_are_ok() {
        let s = Size::default();
        // Space (0x20) and tilde (0x7e) are printable.
        let o = OpenOpts {
            term: Some(" ~"),
            ..opts(s)
        };
        assert!(encode_open(&o).is_ok());
        let id = "Az09._-";
        assert!(encode_attach(s, id, false).is_ok());
        let o = OpenOpts {
            detach: Some((id, 0)),
            as_default: false,
            ..opts(s)
        };
        assert!(encode_open(&o).is_ok());
    }

    #[test]
    fn the_accepted_upper_limits_are_ok() {
        let s = Size::default();
        let ok = |o: &OpenOpts| encode_open(o).unwrap();
        let term = "t".repeat(64);
        ok(&OpenOpts {
            term: Some(&term),
            ..opts(s)
        });
        let name = User::Name("u".repeat(64));
        ok(&OpenOpts {
            user: Some(&name),
            ..opts(s)
        });
        let id = "a".repeat(64);
        ok(&OpenOpts {
            detach: Some((&id, 0)),
            as_default: false,
            ..opts(s)
        });
        encode_attach(s, &id, false).unwrap();
        // KEY=VALUE of exactly 65,535 bytes, alone in an OPEN that is larger: refused only by the total.
        let env = [("K".to_string(), "v".repeat(MAX_FRAME - 2))];
        let e = encode_open(&OpenOpts {
            env: &env,
            term: Some("x"),
            ..opts(s)
        })
        .unwrap_err();
        assert!(e.contains("the OPEN frame"), "{e}");
        // An OPEN payload of exactly 65,535 bytes: head 10, CONNECT 5, CWD 3 + n.
        let cwd = "d".repeat(MAX_FRAME - 10 - 5 - 3);
        let o = OpenOpts {
            cwd: Some(&cwd),
            connect: Some(1),
            ..opts(s)
        };
        assert_eq!(ok(&o).len(), MAX_FRAME);
        let cwd = "d".repeat(MAX_FRAME - 10 - 5 - 3 + 1);
        let o = OpenOpts {
            cwd: Some(&cwd),
            ..o
        };
        assert!(encode_open(&o).is_err());
    }

    #[test]
    fn a_user_names_length_counts_utf16_units() {
        let s = Size::default();
        let try_name = |n: usize| {
            let u = User::Name("\u{1F600}".repeat(n));
            encode_open(&OpenOpts {
                user: Some(&u),
                ..opts(s)
            })
        };
        assert!(try_name(32).is_ok());
        assert!(try_name(33).unwrap_err().contains("user"));
    }
}

#[cfg(test)]
mod session_tests {
    use super::*;
    use crate::limits::ChannelLimits;
    use crate::stream::{PipeEnd, PipeRx, Read, Waiter};
    use crate::ttytest::{
        ExecHandles, Handles, OpenSeen, Rig, Sent, ends, exec_spec, exit, frame, open_payload,
        opened, spec,
    };
    use crate::vsockhost::{
        CLOSE_WAIT, FIRST_HOST_PORT, HEADER, OP_RST, OP_RW, OP_SHUTDOWN, SHUT_RCV, SHUT_SEND,
    };
    use crate::vsocktest::Rng;
    use std::fmt::Debug;
    use std::io::ErrorKind;
    use std::time::Duration;

    const PIPE: usize = 262_144;
    const MS: Duration = Duration::from_millis(1);
    /// kwtty's largest output frame.
    const KWTTY_FRAME: usize = 16_384;

    /// A rig and a session started on it against kwtty, with the caller's handles.
    fn started(spec: OpenSpec, limits: ChannelLimits) -> (Rig, Session, Handles) {
        let mut rig = Rig::new(limits);
        let (e, h) = ends(PIPE);
        let s = rig.start(spec, e);
        (rig, s, h)
    }

    /// A session on `mode` that kwtty opened.
    fn open(mode: Mode) -> (Rig, Session, Handles) {
        opened_spec(spec(mode))
    }

    /// A session of `sp` that kwtty opened; a pty's OPENED has DETACH.
    fn opened_spec(sp: OpenSpec) -> (Rig, Session, Handles) {
        let mode = sp.mode;
        let (mut rig, mut s, h) = started(sp, ChannelLimits::open());
        let features = match mode {
            Mode::Pipes => FEAT_PIPES,
            Mode::Connect(_) => FEAT_CONNECT,
            _ => FEAT_DETACH,
        };
        rig.guest_sends(&mut s, &opened(features, 42, 1));
        assert!(matches!(result(&h.opened), Some(Ok(_))), "not opened");
        (rig, s, h)
    }

    /// A result once set; a dropped completer fails the test.
    fn result<T: Clone + Debug>(
        w: &Waiter<Result<T, SessionError>>,
    ) -> Option<Result<T, SessionError>> {
        w.peek()
            .map(|r| r.expect("a result, not a dropped completer"))
    }

    fn error<T: Clone + Debug>(w: &Waiter<Result<T, SessionError>>) -> SessionError {
        result(w).expect("a result").expect_err("an error")
    }

    fn err(code: SessionCode, message: &str) -> SessionError {
        SessionError {
            code,
            message: message.to_string(),
            stage: None,
            guest_code: None,
        }
    }

    /// What the pipe holds, and its end if that came.
    fn drained(rx: &PipeRx) -> (Vec<u8>, Option<PipeEnd>) {
        let mut got = Vec::new();
        loop {
            match rx.try_read(1 << 20) {
                Read::Bytes(b) => got.extend(b),
                Read::Empty => return (got, None),
                Read::End(end) => return (got, Some(end)),
            }
        }
    }

    fn data(text: &[u8]) -> Vec<u8> {
        frame(T_DATA, 0, text)
    }

    /// `text` as kwtty sends it on `mode`: raw after CONNECT's OPENED, else DATA.
    fn sent_as(mode: Mode, text: &[u8]) -> Vec<u8> {
        match mode {
            Mode::Connect(_) => text.to_vec(),
            _ => data(text),
        }
    }

    /// The end of `out` at the kernel's exit: CONNECT's reader hears of it, others read EOF.
    fn out_end(mode: Mode) -> PipeEnd {
        match mode {
            Mode::Connect(_) => PipeEnd::Failed(
                ErrorKind::ConnectionAborted,
                "kwtty: the kernel exited".into(),
            ),
            _ => PipeEnd::Eof,
        }
    }

    /// `n` bytes of output in kwtty's largest frames.
    fn output(kind: u8, n: usize) -> Vec<u8> {
        output_in(kind, n, KWTTY_FRAME)
    }

    /// `n` bytes of output in frames of `size`.
    fn output_in(kind: u8, n: usize, size: usize) -> Vec<u8> {
        let bytes: Vec<u8> = (0..n).map(|i| (i % 251) as u8).collect();
        bytes.chunks(size).flat_map(|c| frame(kind, 0, c)).collect()
    }

    /// The frames the host sent after OPEN.
    fn after_open(rig: &Rig) -> Vec<Sent> {
        rig.seen[1..]
            .iter()
            .map(|f| (f.kind, f.flags, f.payload.clone()))
            .collect()
    }

    fn kwtty(rig: &Rig) -> &crate::vsocktest::GuestSock {
        rig.sock.as_ref().expect("kwtty's socket")
    }

    #[test]
    fn the_session_connects_sends_open_at_once_and_reports_opened() {
        let sp = spec(Mode::Pty);
        let payload = sp.payload.clone();
        let (mut rig, mut s, h) = started(sp, ChannelLimits::open());
        assert_eq!(rig.requests, [(rig.wire.now, FIRST_HOST_PORT)]);
        assert_eq!(
            (kwtty(&rig).local, kwtty(&rig).peer),
            (TTY_PORT, FIRST_HOST_PORT)
        );
        assert_eq!(rig.seen.len(), 1);
        assert_eq!((rig.seen[0].kind, rig.seen[0].flags), (T_OPEN, 0));
        assert_eq!(rig.seen[0].payload, payload);
        let want = OpenSeen {
            size: Size::default(),
            options: vec![(O_TERM, b"xterm".to_vec())],
        };
        assert_eq!(rig.open_seen(), Some(want));
        assert_eq!(h.opened.peek(), None);
        rig.guest_sends(&mut s, &opened(15, 77, 3));
        let want = Opening {
            pid: 77,
            pts: 3,
            features: 15,
            session_id: None,
        };
        assert_eq!(result(&h.opened), Some(Ok(want)));
        assert_eq!(h.ended.peek(), None);
        assert_eq!(s.conn().is_some(), !s.is_over());
    }

    /// `mode`'s spec with the session id "id" (DETACH's, or ATTACH's).
    fn detach_spec(mode: Mode) -> OpenSpec {
        OpenSpec {
            detach_id: Some("id".into()),
            ..spec(mode)
        }
    }

    #[test]
    fn a_session_id_is_kept_only_when_the_guest_has_detach() {
        let big = Size {
            cols: 132,
            rows: 50,
            xpixel: 0,
            ypixel: 0,
        };
        // ATTACH names the session itself: its id stays without the feature, as Node's.
        let cases = [
            (Mode::Pty, FEAT_DETACH | FEAT_PIPES, true),
            (Mode::Pty, FEAT_PIPES, false),
            (Mode::Attach, 0, true),
        ];
        for (mode, features, kept) in cases {
            let (mut rig, mut s, h) = started(detach_spec(mode), ChannelLimits::open());
            assert_eq!(s.detachable(), None, "{mode:?}: before OPENED");
            rig.guest_sends(&mut s, &opened(features, 42, 3));
            let id = kept.then(|| "id".to_string());
            let got = result(&h.opened).and_then(|r| r.ok()).map(|o| o.session_id);
            assert_eq!(got, Some(id.clone()), "{mode:?} {features}");
            let listed = id.map(|id| Detachable {
                id,
                pid: 42,
                pts: 3,
                size: Size::default(),
            });
            assert_eq!(s.detachable(), listed, "{mode:?} {features}");
            if !kept {
                continue;
            }
            // The size last set, and none once it ended.
            rig.command(&mut s, Cmd::Resize { at: 0, size: big });
            assert_eq!(s.detachable().map(|d| d.size), Some(big), "{mode:?}");
            rig.command(&mut s, Cmd::Close);
            assert_eq!(s.detachable(), None, "{mode:?}");
        }
    }

    #[test]
    fn attach_errors_are_enoent() {
        let older = "kwtty: the guest's kwtty cannot reattach sessions (it is older than ATTACH)";
        let gone = "ENOENT: no such session";
        let critical = "unknown critical OPEN option";
        let cases = [
            (
                Mode::Attach,
                gone,
                SessionCode::Enoent,
                "kwtty: ENOENT: no such session",
            ),
            (Mode::Attach, critical, SessionCode::Enoent, older),
            (Mode::Attach, "boom", SessionCode::Eremote, "kwtty: boom"),
            // Off ATTACH the guest's text stays EREMOTE.
            (
                Mode::Pty,
                gone,
                SessionCode::Eremote,
                "kwtty: ENOENT: no such session",
            ),
            (
                Mode::Pty,
                critical,
                SessionCode::Eremote,
                "kwtty: unknown critical OPEN option",
            ),
        ];
        for (mode, text, code, message) in cases {
            let (mut rig, mut s, h) = started(detach_spec(mode), ChannelLimits::open());
            rig.guest_sends(&mut s, &frame(T_ERROR, 0, text.as_bytes()));
            assert_eq!(error(&h.opened), err(code, message), "{mode:?} {text}");
            assert_eq!(error(&h.ended), err(code, message), "{mode:?} {text}");
            assert!(
                kwtty(&rig).was_reset,
                "{mode:?} {text}: the connection is reset"
            );
            assert!(s.is_over());
        }
    }

    #[test]
    fn a_taken_over_session_ends_lost() {
        for mode in [Mode::Pty, Mode::Attach] {
            let (mut rig, mut s, h) = opened_spec(detach_spec(mode));
            assert!(s.detachable().is_some(), "{mode:?}");
            rig.guest_sends(&mut s, &data(b"before"));
            // kwtty closes the connection that had the session when an ATTACH takes it over.
            rig.guest_op(&mut s, OP_SHUTDOWN, SHUT_RCV | SHUT_SEND);
            assert_eq!(result(&h.ended), Some(Ok(End::Lost)), "{mode:?}");
            let want = (b"before".to_vec(), Some(PipeEnd::Eof));
            assert_eq!(drained(&h.out), want, "{mode:?}");
            assert_eq!(s.detachable(), None, "{mode:?}");
            assert!(s.is_over(), "{mode:?}");
        }
    }

    #[test]
    fn a_refused_connect_is_tried_again_every_100_ms() {
        let mut rig = Rig::new(ChannelLimits::open());
        rig.refuse_next(3);
        let t0 = rig.wire.now;
        let (e, h) = ends(PIPE);
        let mut s = rig.start(spec(Mode::Pty), e);
        rig.advance(&mut s, 50 * MS);
        assert_eq!(rig.requests.len(), 1);
        rig.advance(&mut s, 250 * MS);
        let want: Vec<_> = (0..4u32)
            .map(|i| (t0 + i * 100 * MS, FIRST_HOST_PORT + i))
            .collect();
        assert_eq!(rig.requests, want);
        rig.guest_sends(&mut s, &opened(0, 9, 3));
        assert_eq!(result(&h.opened).map(|r| r.map(|o| o.pts)), Some(Ok(3)));
    }

    /// A session with a 500 ms open timeout after `setup`; it has not ended at 499 ms and has
    /// ended with ETIMEDOUT at 500.
    fn times_out(setup: fn(&mut Rig)) -> Rig {
        let mut rig = Rig::new(ChannelLimits::open());
        setup(&mut rig);
        let (e, h) = ends(PIPE);
        let sp = OpenSpec {
            timeout: 500 * MS,
            ..spec(Mode::Pty)
        };
        let mut s = rig.start(sp, e);
        rig.advance(&mut s, 499 * MS);
        assert_eq!(h.opened.peek(), None);
        rig.advance(&mut s, MS);
        let text = "kwtty: no terminal server on vsock port 1022 within 500 ms \
                    (is \"kwbox tty serve\" running in the guest?)";
        assert_eq!(error(&h.opened), err(SessionCode::Etimedout, text));
        assert_eq!(error(&h.ended), err(SessionCode::Etimedout, text));
        assert!(s.is_over());
        rig
    }

    #[test]
    fn the_open_timeout_ends_every_stage_with_etimedout() {
        let refused = times_out(|r| r.refuse_next(usize::MAX));
        let ms: Vec<u128> = refused
            .requests
            .iter()
            .map(|(t, _)| (*t - refused.requests[0].0).as_millis())
            .collect();
        assert_eq!(ms, [0, 100, 200, 300, 400]);
        let hung = times_out(Rig::hang);
        assert_eq!(hung.requests.len(), 1);
        assert!(kwtty(&hung).was_reset, "the connect in flight is reset");
        let silent = times_out(|_| {});
        assert_eq!(silent.seen.len(), 1);
        assert!(kwtty(&silent).was_reset, "the connection is reset");
    }

    /// `cmd` while the open is retrying and while it waits for OPENED: `want`, nothing after.
    fn ends_the_opening(cmd: fn() -> Cmd, want: SessionError) {
        let mut rig = Rig::new(ChannelLimits::open());
        rig.refuse_next(usize::MAX);
        let (e, h) = ends(PIPE);
        let mut s = rig.start(spec(Mode::Pty), e);
        rig.advance(&mut s, 150 * MS);
        assert_eq!(rig.requests.len(), 2);
        rig.command(&mut s, cmd());
        assert_eq!(error(&h.opened), want);
        assert_eq!(error(&h.ended), want);
        assert!(s.is_over());
        rig.advance(&mut s, 1_000 * MS);
        assert_eq!(rig.requests.len(), 2, "no REQUEST after the end");

        let (mut rig, mut s, h) = started(spec(Mode::Pty), ChannelLimits::open());
        assert_eq!(rig.seen.len(), 1);
        rig.command(&mut s, cmd());
        assert_eq!(error(&h.opened), want);
        assert!(kwtty(&rig).was_reset);
        assert!(s.is_over());
        rig.advance(&mut s, 1_000 * MS);
        assert_eq!(rig.requests.len(), 1);
    }

    #[test]
    fn a_cancel_while_opening_is_aborted() {
        let want = err(
            SessionCode::Aborted,
            "kwtty: aborted while opening the session",
        );
        ends_the_opening(|| Cmd::Cancel, want);
    }

    #[test]
    fn a_reset_while_opening_is_econnreset() {
        let want = err(
            SessionCode::Econnreset,
            "kwtty: reset while opening the session",
        );
        ends_the_opening(|| Cmd::Reset, want.clone());
        ends_the_opening(|| Cmd::Close, want);
    }

    #[test]
    fn an_error_before_opened_is_eremote_with_the_guests_text() {
        let cut = format!("chdir /{}", "d".repeat(260))[..ERROR_MAX].to_string();
        let cases = [
            (
                "exec /no/such/program: No such file or directory".to_string(),
                Some(Stage::Exec),
                Some("ENOENT"),
            ),
            ("boom".to_string(), None, None),
            (cut, Some(Stage::Chdir), None),
        ];
        for (text, stage, code) in cases {
            let (mut rig, mut s, h) = started(spec(Mode::Pipes), ChannelLimits::open());
            rig.guest_sends(&mut s, &frame(T_ERROR, 0, text.as_bytes()));
            let want = SessionError {
                code: SessionCode::Eremote,
                message: format!("kwtty: {text}"),
                stage,
                guest_code: code.map(String::from),
            };
            assert_eq!(error(&h.opened), want);
            assert_eq!(error(&h.ended), want);
            assert!(kwtty(&rig).was_reset, "{text}: the connection is reset");
            assert!(s.is_over());
        }
    }

    #[test]
    fn a_handshake_that_cannot_be_is_eproto_or_econnreset() {
        let short = frame(T_OPENED, 0, &opened(0, 1, 1)[4..17]);
        let mut v2 = opened(0, 1, 1);
        v2[4] = 2;
        let cases: [(Vec<u8>, &str); 6] = [
            (data(b"early"), "kwtty: frame type 2 before OPENED"),
            (exit(0, 0, 0), "kwtty: frame type 4 before OPENED"),
            (
                frame(9, F_CRITICAL, b""),
                "kwtty: frame type 9 before OPENED",
            ),
            (short, "kwtty: an OPENED frame of 13 bytes"),
            (
                v2,
                "kwtty: the guest chose version 2 (this client speaks 1 to 1)",
            ),
            (
                [frame(9, 0, b"skipped"), data(b"x")].concat(),
                "kwtty: frame type 2 before OPENED",
            ),
        ];
        for (bytes, text) in cases {
            let (mut rig, mut s, h) = started(spec(Mode::Pty), ChannelLimits::open());
            rig.guest_sends(&mut s, &bytes);
            assert_eq!(error(&h.opened), err(SessionCode::Eproto, text));
            assert!(kwtty(&rig).was_reset, "{text}");
            assert!(s.is_over());
        }
        let ends: [(u16, u32, &str); 2] = [
            (
                OP_SHUTDOWN,
                SHUT_SEND,
                "kwtty: the guest closed the connection before OPENED",
            ),
            (OP_RST, 0, "kwtty: the connection was reset before OPENED"),
        ];
        for (op, flags, text) in ends {
            let (mut rig, mut s, h) = started(spec(Mode::Pty), ChannelLimits::open());
            rig.guest_op(&mut s, op, flags);
            assert_eq!(error(&h.opened), err(SessionCode::Econnreset, text));
            assert_eq!(error(&h.ended), err(SessionCode::Econnreset, text));
            assert!(s.is_over(), "{text}");
        }
    }

    #[test]
    fn input_goes_out_as_data_frames_of_at_most_4096_bytes() {
        let (mut rig, mut s, h) = open(Mode::Pty);
        let bytes: Vec<u8> = (0..10_000u32).map(|i| (i * 7) as u8).collect();
        assert_eq!(h.input.try_write(&bytes), Ok(10_000));
        assert_eq!(h.input.try_write(b""), Ok(0));
        rig.step(&mut s);
        let got = after_open(&rig);
        let shape: Vec<_> = got.iter().map(|(k, f, p)| (*k, *f, p.len())).collect();
        assert_eq!(
            shape,
            [(T_DATA, 0, 4_096), (T_DATA, 0, 4_096), (T_DATA, 0, 1_808)]
        );
        assert_eq!(places(&rig), (bytes, vec![]));
    }

    #[test]
    fn resize_and_signal_keep_their_place_in_the_input() {
        let size = Size {
            cols: 132,
            rows: 50,
            xpixel: 10,
            ypixel: 20,
        };
        let want = vec![
            (T_DATA, 0, b"a".to_vec()),
            (T_RESIZE, 0, vec![50, 0, 132, 0, 10, 0, 20, 0]),
            (T_DATA, 0, b"b".to_vec()),
            (T_SIGNAL, F_CRITICAL, b"INT".to_vec()),
        ];
        let four = |rig: &mut Rig, s: &mut Session, h: &Handles, settle: bool| {
            let count = h.input.written_count();
            assert_eq!(h.input.try_write(b"a"), Ok(1));
            if settle {
                rig.step(s);
            }
            let cmd = Cmd::Resize {
                at: count.get(),
                size,
            };
            s.command(cmd, &mut rig.wire.host, rig.wire.now);
            if settle {
                rig.step(s);
            }
            assert_eq!(h.input.try_write(b"b"), Ok(1));
            if settle {
                rig.step(s);
            }
            let cmd = Cmd::Signal {
                at: count.get(),
                name: "INT",
            };
            s.command(cmd, &mut rig.wire.host, rig.wire.now);
            rig.step(s);
        };
        let (mut rig, mut s, h) = open(Mode::Pty);
        four(&mut rig, &mut s, &h, true);
        assert_eq!(after_open(&rig), want);

        // kwtty takes nothing until all four wait in the session behind earlier input.
        let (mut rig, mut s, h) = credit_spent(Mode::Pty);
        let before = h.input.written();
        four(&mut rig, &mut s, &h, false);
        guest_reads_everything(&mut rig, &mut s);
        let (input, controls) = places(&rig);
        assert_eq!(input.len() as u64, before + 2);
        assert_eq!(&input[before as usize..], b"ab");
        let want = vec![(before + 1, want[1].clone()), (before + 2, want[3].clone())];
        assert_eq!(controls, want);
    }

    /// `ttytest::places` of the frames the host sent after OPEN.
    fn places(rig: &Rig) -> (Vec<u8>, Vec<(u64, Sent)>) {
        crate::ttytest::places(&rig.seen[1..])
    }

    /// An open session whose input filled kwtty's buffer: what comes now waits in the session.
    fn credit_spent(mode: Mode) -> (Rig, Session, Handles) {
        let (mut rig, mut s, h) = open(mode);
        let block = vec![b'i'; 65_536];
        while kwtty(&rig).rx.len() < kwtty(&rig).buf_alloc as usize {
            assert!(h.input.try_write(&block).is_ok());
            rig.step(&mut s);
        }
        (rig, s, h)
    }

    /// kwtty reads all the host sends, until the host sends no more.
    fn guest_reads_everything(rig: &mut Rig, s: &mut Session) {
        loop {
            let before = rig.seen.len();
            rig.guest_reads(usize::MAX);
            rig.step(s);
            if rig.seen.len() == before {
                return;
            }
        }
    }

    #[test]
    fn at_most_64_control_frames_wait() {
        let (mut rig, mut s, h) = credit_spent(Mode::Pty);
        let count = h.input.written_count();
        for i in 0..100 {
            let size = Size {
                cols: i,
                rows: i,
                xpixel: 0,
                ypixel: 0,
            };
            rig.command(
                &mut s,
                Cmd::Resize {
                    at: count.get(),
                    size,
                },
            );
        }
        assert_eq!(s.waiting_controls(), 1);
        guest_reads_everything(&mut rig, &mut s);
        let resizes: Vec<_> = rig.seen.iter().filter(|f| f.kind == T_RESIZE).collect();
        assert_eq!(resizes.len(), 1);
        assert_eq!(resizes[0].payload, [99, 0, 99, 0, 0, 0, 0, 0]);

        let (mut rig, mut s, h) = credit_spent(Mode::Pty);
        let count = h.input.written_count();
        for _ in 0..100 {
            let cmd = Cmd::Signal {
                at: count.get(),
                name: "TERM",
            };
            rig.command(&mut s, cmd);
        }
        assert_eq!(s.waiting_controls(), MAX_CONTROL);
        guest_reads_everything(&mut rig, &mut s);
        let signals = rig.seen.iter().filter(|f| f.kind == T_SIGNAL).count();
        assert_eq!(signals, 64);
        assert_eq!(s.waiting_controls(), 0);
    }

    #[test]
    fn exit_ends_the_session_and_keeps_the_output_before_it() {
        let (mut rig, mut s, h) = open(Mode::Pty);
        rig.guest_sends(
            &mut s,
            &[data(b"bye"), exit(0, 3, 0), data(b"after")].concat(),
        );
        assert_eq!(result(&h.ended), Some(Ok(End::Exited(3))));
        assert_eq!(drained(&h.out), (b"bye".to_vec(), Some(PipeEnd::Eof)));
        assert_eq!(kwtty(&rig).peer_shut, SHUT_RCV | SHUT_SEND);
        assert!(!kwtty(&rig).was_reset, "an orderly hangup");
        assert!(s.is_over());
    }

    #[test]
    fn exit_by_a_signal_reports_the_signal_and_the_core_flag() {
        for (core, dumped) in [(1, true), (0, false)] {
            let (mut rig, mut s, h) = open(Mode::Pty);
            rig.guest_sends(&mut s, &exit(1, 9, core));
            let want = End::Signaled {
                signal: 9,
                core_dumped: dumped,
            };
            assert_eq!(result(&h.ended), Some(Ok(want)));
        }
    }

    #[test]
    fn an_error_after_opened_fails_the_session() {
        // After OPENED not even a start failure's text has a stage.
        for text in ["boom", "exec /x: No such file or directory"] {
            let (mut rig, mut s, h) = open(Mode::Pty);
            let bytes = [data(b"x"), frame(T_ERROR, 0, text.as_bytes())].concat();
            rig.guest_sends(&mut s, &bytes);
            let message = format!("kwtty: {text}");
            assert_eq!(error(&h.ended), err(SessionCode::Eremote, &message));
            let failed = PipeEnd::Failed(ErrorKind::Other, message);
            assert_eq!(drained(&h.out), (b"x".to_vec(), Some(failed)));
            assert_eq!(kwtty(&rig).peer_shut, SHUT_RCV | SHUT_SEND);
        }
    }

    #[test]
    fn eof_or_a_reset_without_exit_is_lost() {
        let cases: [(u16, u32, &[u8]); 2] =
            [(OP_SHUTDOWN, SHUT_SEND, b"partial"), (OP_RST, 0, b"y")];
        for (op, flags, text) in cases {
            let (mut rig, mut s, h) = open(Mode::Pty);
            let half = &data(b"frame")[..3];
            rig.guest_sends(&mut s, &[&data(text)[..], half].concat());
            rig.guest_op(&mut s, op, flags);
            assert_eq!(result(&h.ended), Some(Ok(End::Lost)));
            assert_eq!(drained(&h.out), (text.to_vec(), Some(PipeEnd::Eof)));
            assert!(s.is_over());
        }
    }

    #[test]
    fn close_ends_closed_and_hangs_up() {
        let (mut rig, mut s, h) = open(Mode::Pty);
        rig.guest_sends(&mut s, &data(b"some"));
        s.command(Cmd::Close, &mut rig.wire.host, rig.wire.now);
        assert_eq!(result(&h.ended), Some(Ok(End::Closed)));
        // The connection is held until kwtty answers the hangup.
        assert!(!s.is_over() && s.conn().is_some());
        rig.step(&mut s);
        assert_eq!(drained(&h.out), (b"some".to_vec(), Some(PipeEnd::Eof)));
        assert_eq!(kwtty(&rig).peer_shut, SHUT_RCV | SHUT_SEND);
        assert!(matches!(
            h.input.try_write(b"x"),
            Err(PipeEnd::Failed(ErrorKind::BrokenPipe, _))
        ));
        assert!(s.is_over());
        rig.command(&mut s, Cmd::Close);
        assert_eq!(result(&h.ended), Some(Ok(End::Closed)));
    }

    #[test]
    fn unknown_frames_are_skipped_unless_critical() {
        let (mut rig, mut s, h) = started(spec(Mode::Pty), ChannelLimits::open());
        let wire = [
            frame(9, 0, b"before OPENED"),
            opened(0, 1, 2),
            frame(9, 0xfe, b"ignored"),
            data(b"a"),
            frame(200, 0, b""),
            data(b"b"),
            exit(0, 0, 0),
        ];
        rig.guest_sends(&mut s, &wire.concat());
        assert_eq!(result(&h.ended), Some(Ok(End::Exited(0))));
        assert_eq!(drained(&h.out), (b"ab".to_vec(), Some(PipeEnd::Eof)));

        let bad: [(Vec<u8>, &str); 4] = [
            (
                frame(99, F_CRITICAL, b"x"),
                "kwtty: an unknown critical frame (type 99)",
            ),
            (opened(0, 1, 1), "kwtty: a second OPENED"),
            (frame(T_EXIT, 0, &[0, 0]), "kwtty: an EXIT frame of 2 bytes"),
            (exit(2, 0, 0), "kwtty: EXIT with how 2"),
        ];
        for (bytes, text) in bad {
            let (mut rig, mut s, h) = open(Mode::Pty);
            rig.guest_sends(&mut s, &[data(b"a"), bytes, data(b"b")].concat());
            assert_eq!(error(&h.ended), err(SessionCode::Eproto, text));
            let failed = PipeEnd::Failed(ErrorKind::Other, text.into());
            assert_eq!(drained(&h.out), (b"a".to_vec(), Some(failed)));
            assert_eq!(kwtty(&rig).peer_shut, SHUT_RCV | SHUT_SEND, "{text}");
        }
    }

    #[test]
    fn on_pipes_stderr_is_apart_and_the_inputs_end_sends_eof() {
        let (mut rig, mut s, h) = open(Mode::Pipes);
        rig.guest_sends(&mut s, &[frame(T_STDERR, 0, b"e"), data(b"o")].concat());
        assert_eq!(drained(&h.err), (b"e".to_vec(), None));
        assert_eq!(drained(&h.out), (b"o".to_vec(), None));
        let Handles { input, .. } = h;
        assert_eq!(input.try_write(b"x"), Ok(1));
        input.end(PipeEnd::Eof);
        rig.step(&mut s);
        let want = vec![(T_DATA, 0, b"x".to_vec()), (T_EOF, 0, vec![])];
        assert_eq!(after_open(&rig), want);

        // On a pty the input's end sends nothing and STDERR is an unknown frame.
        let (mut rig, mut s, h) = open(Mode::Pty);
        let Handles {
            input, out, err, ..
        } = h;
        assert_eq!(input.try_write(b"x"), Ok(1));
        input.end(PipeEnd::Eof);
        rig.step(&mut s);
        assert_eq!(after_open(&rig), [(T_DATA, 0, b"x".to_vec())]);
        rig.guest_sends(&mut s, &[frame(T_STDERR, 0, b"e"), data(b"o")].concat());
        assert_eq!(drained(&err), (vec![], None));
        assert_eq!(drained(&out), (b"o".to_vec(), None));
    }

    #[test]
    fn reading_only_stderr_works_while_stdout_fits_its_pipe() {
        let (mut rig, mut s, h) = open(Mode::Pipes);
        let bytes = [output(T_DATA, 100 * 1024), frame(T_STDERR, 0, b"late")].concat();
        rig.guest_sends(&mut s, &bytes);
        assert_eq!(drained(&h.err), (b"late".to_vec(), None));
        assert_eq!(h.out.len(), 100 * 1024);
    }

    #[test]
    fn an_unread_stream_stalls_within_its_pipe() {
        // Frames that fill the pipe exactly, frames that end past its room, and small ones.
        for size in [KWTTY_FRAME, 10_000, 1_000] {
            let (mut rig, mut s, h) = open(Mode::Pty);
            rig.guest_sends(&mut s, &output_in(T_DATA, 4 << 20, size));
            let conn = s.conn().expect("a connection");
            assert!(h.out.len() <= PIPE, "{}", h.out.len());
            assert!(h.out.len() > PIPE - size, "{}", h.out.len());
            assert!(rig.wire.host.readable(conn) <= 262_144);
            assert!(s.buffered() <= FRAME_HEADER + MAX_FRAME);
            assert!(s.held() <= MAX_FRAME, "{}", s.held());
            assert_eq!(kwtty(&rig).credit(), 0);
            let unsent = rig.unsent();
            assert!(unsent > 0);
            // Nothing moves while nobody reads.
            rig.advance(&mut s, 2_000 * MS);
            assert_eq!(rig.unsent(), unsent);

            assert!(matches!(h.out.try_read(100_000), Read::Bytes(b) if b.len() == 100_000));
            rig.step(&mut s);
            assert!(
                rig.unsent() < unsent,
                "frames of {size}: the session moved on"
            );
            assert!(h.out.len() > PIPE - size, "{}", h.out.len());
            assert!(s.buffered() <= FRAME_HEADER + MAX_FRAME);
            assert!(s.held() <= MAX_FRAME, "{}", s.held());
            // Not a byte lost or repeated around the stalls.
            let (got, _) = drained(&h.out);
            let want: Vec<u8> = (100_000..100_000 + got.len())
                .map(|i| (i % 251) as u8)
                .collect();
            assert!(got == want, "frames of {size}: the stream differs");
            rig.step(&mut s);
            assert!(h.out.len() > PIPE - size, "{}", h.out.len());

            rig.command(&mut s, Cmd::Close);
            assert_eq!(result(&h.ended), Some(Ok(End::Closed)));
            assert_eq!(kwtty(&rig).peer_shut, SHUT_RCV | SHUT_SEND);
        }
    }

    #[test]
    fn a_short_write_of_a_held_payload_moves_no_bytes() {
        let (mut rig, mut s, h) = open(Mode::Pty);
        rig.guest_sends(&mut s, &output(T_DATA, PIPE - 500));
        rig.guest_sends(&mut s, &data(&[7; 1_000]));
        assert_eq!(s.held_parts(), Some((1_000, 500)));
        for went in 501..504 {
            assert!(matches!(h.out.try_read(1), Read::Bytes(b) if b.len() == 1));
            rig.step(&mut s);
            // Only the offset moves: the payload's bytes stay where they are.
            assert_eq!(s.held_parts(), Some((1_000, went)));
        }
    }

    #[test]
    fn a_full_pipe_stops_the_reading_until_its_reader_reads() {
        let (mut rig, mut s, h) = open(Mode::Pty);
        rig.guest_sends(&mut s, &output(T_DATA, PIPE));
        assert_eq!((h.out.len(), s.held()), (PIPE, 0));
        let tail = [data(b"x"), exit(0, 7, 0)].concat();
        rig.guest_sends(&mut s, &tail);
        let conn = s.conn().expect("a connection");
        assert_eq!(rig.wire.host.readable(conn), tail.len(), "nothing taken");
        assert_eq!(h.ended.peek(), None);
        assert!(matches!(h.out.try_read(1), Read::Bytes(b) if b.len() == 1));
        rig.step(&mut s);
        assert_eq!(result(&h.ended), Some(Ok(End::Exited(7))));
        let (got, end) = drained(&h.out);
        assert_eq!(
            (got.len(), got.last(), end),
            (PIPE, Some(&b'x'), Some(PipeEnd::Eof))
        );
    }

    #[test]
    fn reset_ends_an_open_session_lost_and_cancel_leaves_it_open() {
        let (mut rig, mut s, h) = open(Mode::Pty);
        rig.command(&mut s, Cmd::Cancel);
        assert_eq!(h.ended.peek(), None);
        rig.guest_sends(&mut s, &data(b"still"));
        rig.command(&mut s, Cmd::Reset);
        assert_eq!(result(&h.ended), Some(Ok(End::Lost)));
        assert_eq!(drained(&h.out), (b"still".to_vec(), Some(PipeEnd::Eof)));
        assert!(kwtty(&rig).was_reset);
        assert!(s.is_over());
    }

    #[test]
    fn a_discarded_stream_does_not_stall_the_other() {
        // A reader that was discarded, and one that was dropped.
        let lets_go: [fn(PipeRx); 2] = [PipeRx::discard, drop];
        for let_go in lets_go {
            let (mut rig, mut s, h) = open(Mode::Pipes);
            let Handles {
                out, err, ended, ..
            } = h;
            let_go(out);
            let bytes = [
                output(T_DATA, 1 << 20),
                frame(T_STDERR, 0, b"e"),
                exit(0, 0, 0),
            ]
            .concat();
            rig.guest_sends(&mut s, &bytes);
            assert_eq!(rig.unsent(), 0, "the credit kept returning");
            assert_eq!(result(&ended), Some(Ok(End::Exited(0))));
            assert_eq!(drained(&err), (b"e".to_vec(), Some(PipeEnd::Eof)));
        }
    }

    #[test]
    fn the_kernels_exit_ends_an_opening_session_econnaborted_and_an_open_one_lost() {
        let exited = err(SessionCode::Econnaborted, "kwtty: the kernel exited");
        let (mut rig, mut s, h) = started(spec(Mode::Pty), ChannelLimits::open());
        s.kernel_exited(&mut rig.wire.host);
        rig.wire.host.shutdown("the kernel exited");
        rig.step(&mut s);
        assert_eq!(error(&h.opened), exited);
        assert_eq!(error(&h.ended), exited);
        assert!(s.is_over());

        // The host's end first: the connect in flight fails with it.
        let mut rig = Rig::new(ChannelLimits::open());
        rig.hang();
        let (e, h) = ends(PIPE);
        let mut s = rig.start(spec(Mode::Pty), e);
        rig.wire.host.shutdown("the kernel exited");
        rig.step(&mut s);
        assert_eq!(error(&h.opened), exited);
        s.kernel_exited(&mut rig.wire.host);
        assert!(s.is_over());

        for &mode in FUZZ_MODES {
            let (mut rig, mut s, h) = open(mode);
            rig.guest_sends(&mut s, &sent_as(mode, b"z"));
            s.kernel_exited(&mut rig.wire.host);
            rig.wire.host.shutdown("the kernel exited");
            rig.step(&mut s);
            assert_eq!(result(&h.ended), Some(Ok(End::Lost)));
            assert_eq!(drained(&h.out), (b"z".to_vec(), Some(out_end(mode))));
            assert!(matches!(
                h.input.try_write(b"x"),
                Err(PipeEnd::Failed(ErrorKind::ConnectionAborted, _))
            ));
            assert!(s.is_over());
        }
    }

    #[test]
    fn past_the_connection_cap_the_open_is_enobufs_at_once() {
        let limits = ChannelLimits {
            conns: 0,
            ..ChannelLimits::open()
        };
        let (rig, s, h) = started(spec(Mode::Pty), limits);
        let e = error(&h.opened);
        assert_eq!(e.code, SessionCode::Enobufs);
        assert_eq!(e.code.name(), "ENOBUFS");
        assert!(e.message.starts_with("kwtty: "), "{e}");
        assert_eq!(error(&h.ended), e);
        assert!(rig.requests.is_empty() && rig.sock.is_none());
        assert!(s.is_over());
    }

    #[test]
    fn the_exec_parts_have_their_plain_meaning() {
        let mut sink = Sink::Collect {
            buf: Vec::new(),
            cap: 4,
            over: false,
        };
        assert_eq!(sink.put(b"ab"), 2);
        assert!(matches!(&sink, Sink::Collect { over: false, .. }));
        assert_eq!(sink.put(b"cdef"), 4);
        assert!(matches!(&sink, Sink::Collect { buf, over: true, .. } if buf == b"abcd"));

        let mut rig = Rig::new(ChannelLimits::open());
        let (mut e, h) = ends(PIPE);
        e.input = Input::Bytes {
            data: b"in".to_vec(),
            sent: 0,
        };
        let mut s = rig.start(spec(Mode::Pipes), e);
        rig.guest_sends(&mut s, &opened(FEAT_PIPES, 5, u32::MAX));
        assert!(matches!(result(&h.opened), Some(Ok(_))));
        let want = vec![(T_DATA, 0, b"in".to_vec()), (T_EOF, 0, vec![])];
        assert_eq!(after_open(&rig), want);
    }

    /// An exec of `input` with the output cap `cap` that kwtty opened.
    fn exec_open(
        input: &[u8],
        cap: usize,
        run_timeout: Option<Duration>,
    ) -> (Rig, Session, ExecHandles) {
        let rig = Rig::new(ChannelLimits::open());
        let (mut rig, mut s, h) = exec_on(rig, exec_spec(cap, run_timeout), input);
        rig.guest_sends(&mut s, &opened(FEAT_PIPES, 5, u32::MAX));
        (rig, s, h)
    }

    /// An exec of `sp` and `input` started on `rig`, before OPENED.
    fn exec_on(mut rig: Rig, sp: OpenSpec, input: &[u8]) -> (Rig, Session, ExecHandles) {
        let cap = sp.exec.as_ref().map_or(0, |e| e.cap);
        let (e, collected, ended) = Ends::exec(input.to_vec(), cap);
        let s = rig.start(sp, e);
        (rig, s, ExecHandles { collected, ended })
    }

    /// The kernel exits: the session hears of it first (as `shut` does), or the vsock end does.
    fn kernel_exits(rig: &mut Rig, s: &mut Session, session_first: bool) {
        if session_first {
            s.kernel_exited(&mut rig.wire.host);
            assert!(s.is_over(), "kernel_exited lets the connection go at once");
        }
        rig.wire.host.shutdown("the kernel exited");
        rig.step(s);
    }

    /// The SIGNAL frames the host sent after OPEN.
    fn signals(rig: &Rig) -> Vec<Sent> {
        let all = after_open(rig).into_iter();
        all.filter(|(kind, ..)| *kind == T_SIGNAL).collect()
    }

    fn kill_frame() -> Sent {
        (T_SIGNAL, F_CRITICAL, b"KILL".to_vec())
    }

    #[test]
    fn exec_collects_both_streams_and_sends_the_input_then_eof() {
        let (mut rig, mut s, h) = exec_open(b"in", 1_000, None);
        let want = vec![(T_DATA, 0, b"in".to_vec()), (T_EOF, 0, vec![])];
        assert_eq!(after_open(&rig), want);
        let bytes = [data(b"out"), frame(T_STDERR, 0, b"err"), exit(0, 4, 0)].concat();
        rig.guest_sends(&mut s, &bytes);
        let want = Output {
            stdout: b"out".to_vec(),
            stderr: b"err".to_vec(),
            status: End::Exited(4),
        };
        assert_eq!(result(&h.collected), Some(Ok(want)));
        assert_eq!(result(&h.ended), Some(Ok(End::Exited(4))));
        assert!(s.is_over());

        // No input: EOF at once; a signal's exit is an Ok status too.
        let (mut rig, mut s, h) = exec_open(b"", 1_000, None);
        assert_eq!(after_open(&rig), [(T_EOF, 0, vec![])]);
        rig.guest_sends(&mut s, &[data(&[0, 0xff]), exit(1, 9, 1)].concat());
        let want = Output {
            stdout: vec![0, 0xff],
            stderr: vec![],
            status: End::Signaled {
                signal: 9,
                core_dumped: true,
            },
        };
        assert_eq!(result(&h.collected), Some(Ok(want)));
    }

    #[test]
    fn exec_over_the_cap_kills_and_fails_enobufs_after_the_exit() {
        for (kind, name) in [(T_DATA, "stdout"), (T_STDERR, "stderr")] {
            let (mut rig, mut s, h) = exec_open(b"", 1_000, None);
            rig.guest_sends(&mut s, &output(kind, 5_000));
            assert_eq!(signals(&rig), [kill_frame()], "{name}");
            assert_eq!(h.collected.peek(), None);
            assert_eq!(h.ended.peek(), None);
            rig.guest_sends(&mut s, &[data(b"more"), exit(1, 9, 0)].concat());
            let text = format!(
                "kwtty: {name} went over the output cap (1000 bytes); the program got SIGKILL"
            );
            let want = err(SessionCode::Enobufs, &text);
            assert_eq!(error(&h.collected), want);
            assert_eq!(error(&h.ended), want);
            assert_eq!(signals(&rig).len(), 1);
            assert!(s.is_over());
        }

        // Exactly the cap is not over it.
        let (mut rig, mut s, h) = exec_open(b"", 1_000, None);
        rig.guest_sends(&mut s, &[output(T_DATA, 1_000), exit(0, 0, 0)].concat());
        let got = result(&h.collected).expect("a result").expect("Ok");
        assert_eq!(got.stdout.len(), 1_000);
        assert!(signals(&rig).is_empty());
    }

    #[test]
    fn a_cancel_and_the_run_timeout_kill_too() {
        let (mut rig, mut s, h) = exec_open(b"", 1_000, Some(200 * MS));
        rig.guest_sends(&mut s, &data(b"dropped"));
        rig.command(&mut s, Cmd::Cancel);
        assert_eq!(signals(&rig), [kill_frame()]);
        assert_eq!(h.collected.peek(), None);
        // The first failure stays: neither the run timeout nor a second cancel adds a kill.
        rig.advance(&mut s, 300 * MS);
        rig.command(&mut s, Cmd::Cancel);
        assert_eq!(signals(&rig), [kill_frame()]);
        rig.guest_sends(&mut s, &exit(1, 9, 0));
        let text = "kwtty: exec was cancelled; the program got SIGKILL";
        assert_eq!(error(&h.collected), err(SessionCode::Aborted, text));

        let (mut rig, mut s, h) = exec_open(b"", 1_000, Some(200 * MS));
        rig.advance(&mut s, 199 * MS);
        assert!(signals(&rig).is_empty());
        rig.advance(&mut s, MS);
        assert_eq!(signals(&rig), [kill_frame()]);
        assert_eq!(h.collected.peek(), None);
        rig.guest_sends(&mut s, &exit(1, 9, 0));
        let text = "kwtty: the program ran over its run timeout (200 ms); it got SIGKILL";
        assert_eq!(error(&h.collected), err(SessionCode::Etimedout, text));
    }

    #[test]
    fn a_kill_that_cannot_reach_the_guest_ends_in_a_hangup() {
        let input = vec![b'i'; 1 << 20];
        let over = |rig: &mut Rig, s: &mut Session| rig.guest_sends(s, &output(T_DATA, 5_000));
        let cancel = |rig: &mut Rig, s: &mut Session| rig.command(s, Cmd::Cancel);
        let run_out = |rig: &mut Rig, s: &mut Session| rig.advance(s, 500 * MS);
        type Kill = fn(&mut Rig, &mut Session);
        let cases: [(&str, Kill, SessionCode); 3] = [
            ("the output cap", over, SessionCode::Enobufs),
            ("a cancel", cancel, SessionCode::Aborted),
            ("the run timeout", run_out, SessionCode::Etimedout),
        ];
        for (what, kill, code) in cases {
            let (mut rig, mut s, h) = exec_open(&input, 1_000, Some(500 * MS));
            // kwtty takes nothing after OPEN: the input fills its credit and waits.
            assert_eq!(
                kwtty(&rig).rx.len(),
                kwtty(&rig).buf_alloc as usize,
                "{what}"
            );
            kill(&mut rig, &mut s);
            rig.advance(&mut s, KILL_WAIT - MS);
            assert_eq!(h.collected.peek(), None, "{what}");
            assert_eq!(h.ended.peek(), None, "{what}");
            assert!(!rig.ops.iter().any(|(op, _)| *op == OP_SHUTDOWN), "{what}");
            rig.advance(&mut s, MS);
            assert_eq!(error(&h.collected).code, code, "{what}");
            assert_eq!(error(&h.ended).code, code, "{what}");
            // SHUTDOWN(3), then the reset; the host refuses whatever the guest sent across them.
            let shut = rig
                .ops
                .iter()
                .position(|o| *o == (OP_SHUTDOWN, SHUT_RCV | SHUT_SEND));
            let after = &rig.ops[shut.expect("a hangup") + 1..];
            assert!(after.first() == Some(&(OP_RST, 0)), "{what}: {:?}", rig.ops);
            assert!(
                after.iter().all(|(op, _)| *op == OP_RST),
                "{what}: {:?}",
                rig.ops
            );
            assert!(
                signals(&rig).is_empty(),
                "{what}: the guest never got the kill"
            );
            assert!(s.is_over(), "{what}");
            assert_eq!(rig.wire.host.conn_count(), 0, "{what}");
        }
    }

    #[test]
    fn a_lost_exec_is_econnreset() {
        let text = "kwtty: the session was lost before the program exited (did the kernel exit?)";
        for (op, flags) in [(OP_RST, 0), (OP_SHUTDOWN, SHUT_SEND)] {
            let (mut rig, mut s, h) = exec_open(b"", 1_000, None);
            rig.guest_sends(&mut s, &data(b"partial"));
            rig.guest_op(&mut s, op, flags);
            assert_eq!(error(&h.collected), err(SessionCode::Econnreset, text));
            assert!(s.is_over());
        }
    }

    #[test]
    fn at_the_kernels_exit_an_exec_whose_open_went_out_is_lost() {
        let lost = "kwtty: the session was lost before the program exited (did the kernel exit?)";
        let lost = err(SessionCode::Econnreset, lost);
        let exited = err(SessionCode::Econnaborted, "kwtty: the kernel exited");
        for session_first in [true, false] {
            // kwtty sends OPENED after the program's exec, which may end the kernel first.
            let rig = Rig::new(ChannelLimits::open());
            let (mut rig, mut s, h) = exec_on(rig, exec_spec(1_000, None), b"");
            assert!(rig.open_seen().is_some());
            kernel_exits(&mut rig, &mut s, session_first);
            assert_eq!(error(&h.collected), lost, "session first {session_first}");
            assert_eq!(result(&h.ended), Some(Ok(End::Lost)));
            assert!(s.is_over());

            // Connected, but the whole OPEN never went out: the budget ran out after its first
            // packet, and in the second case its send failed next.
            for send_fails in [false, true] {
                let mut rig = Rig::new(ChannelLimits::open());
                rig.wire.host.device_ready(3, (HEADER + 4_096) as u32);
                rig.wire.host.set_budget(2 * HEADER + 4_096, rig.wire.now);
                let mut sp = exec_spec(1_000, None);
                sp.payload = open_payload(Size::default(), &[(O_TERM, &[b'x'; 8_192])]);
                let (mut rig, mut s, h) = exec_on(rig, sp, b"");
                assert_eq!((rig.bytes.len(), rig.seen.len()), (4_096, 0));
                if send_fails {
                    rig.guest_op(&mut s, OP_SHUTDOWN, SHUT_RCV);
                    rig.wire.host.set_budget(1 << 30, rig.wire.now);
                    rig.step(&mut s);
                }
                assert!(kwtty(&rig).established && rig.seen.is_empty());
                assert_eq!(s.send_failed, send_fails);
                kernel_exits(&mut rig, &mut s, session_first);
                let what = format!("session first {session_first}, send fails {send_fails}");
                assert_eq!(error(&h.collected), exited, "{what}");
                assert!(s.is_over());
            }
        }
    }

    #[test]
    fn a_kernel_exit_the_host_tells_first_still_aborts_the_session() {
        let exited = err(SessionCode::Econnaborted, "kwtty: the kernel exited");
        let (mut rig, mut s, h) = started(spec(Mode::Pty), ChannelLimits::open());
        rig.wire.host.shutdown("the kernel exited");
        rig.step(&mut s);
        assert_eq!(error(&h.opened), exited, "the handshake");
        assert!(s.is_over());

        for &mode in FUZZ_MODES {
            let (mut rig, mut s, h) = open(mode);
            rig.guest_sends(&mut s, &sent_as(mode, b"z"));
            rig.wire.host.shutdown("the kernel exited");
            rig.step(&mut s);
            assert_eq!(result(&h.ended), Some(Ok(End::Lost)), "{mode:?}");
            let want = (b"z".to_vec(), Some(out_end(mode)));
            assert_eq!(drained(&h.out), want, "{mode:?}");
            assert!(
                matches!(
                    h.input.try_write(b"x"),
                    Err(PipeEnd::Failed(ErrorKind::ConnectionAborted, _))
                ),
                "{mode:?}"
            );
            assert!(s.is_over());
        }

        // A full output pipe: the reset is met by the next write, not by a read.
        let (mut rig, mut s, h) = credit_spent(Mode::Pty);
        rig.guest_sends(&mut s, &output(T_DATA, PIPE + 20_000));
        assert_eq!(h.out.len(), PIPE);
        rig.wire.host.shutdown("the kernel exited");
        rig.step(&mut s);
        assert_eq!(result(&h.ended), Some(Ok(End::Lost)));
        assert!(matches!(
            h.input.try_write(b"x"),
            Err(PipeEnd::Failed(ErrorKind::ConnectionAborted, _))
        ));

        // CONNECT after the guest's EOF: no read is left to meet the exit.
        let (mut rig, mut s, h) = open(Mode::Connect(80));
        rig.guest_op(&mut s, OP_SHUTDOWN, SHUT_SEND);
        assert_eq!(drained(&h.out), (vec![], Some(PipeEnd::Eof)));
        rig.wire.host.shutdown("the kernel exited");
        rig.step(&mut s);
        assert_eq!(result(&h.ended), Some(Ok(End::Lost)));
        assert!(matches!(
            h.input.try_write(b"x"),
            Err(PipeEnd::Failed(ErrorKind::ConnectionAborted, _))
        ));
        assert!(s.is_over());
    }

    /// The raw bytes the host sent after OPEN.
    fn streamed(rig: &Rig) -> Vec<u8> {
        let open = FRAME_HEADER + rig.seen.first().map_or(0, |f| f.payload.len());
        rig.bytes[open..].to_vec()
    }

    /// A CONNECT session that kwtty opened with `first` in OPENED's packet; its out pipe holds
    /// `pipe` bytes.
    fn connected(first: &[u8], pipe: usize) -> (Rig, Session, Handles) {
        let mut rig = Rig::new(ChannelLimits::open());
        let (e, h) = ends(pipe);
        let mut s = rig.start(spec(Mode::Connect(80)), e);
        let packet = [&opened(FEAT_CONNECT, 0, u32::MAX)[..], first].concat();
        rig.guest_sends(&mut s, &packet);
        (rig, s, h)
    }

    #[test]
    fn bytes_that_came_with_opened_are_the_streams_first_bytes() {
        let (_rig, _s, h) = connected(b"hello", PIPE);
        let want = Opening {
            pid: 0,
            pts: u32::MAX,
            features: FEAT_CONNECT,
            session_id: None,
        };
        assert_eq!(result(&h.opened), Some(Ok(want)));
        assert_eq!(drained(&h.out), (b"hello".to_vec(), None));

        // Bytes that look like frames (a whole one and part of one), split across packets.
        let early = [data(b"looks like a frame"), vec![2, 0, 9]].concat();
        let (mut rig, mut s, h) = connected(&early[..5], PIPE);
        rig.guest_sends(&mut s, &early[5..]);
        rig.guest_sends(&mut s, &[5, 0, 0xff, 0xff]);
        let want = [&early[..], &[5, 0, 0xff, 0xff]].concat();
        assert_eq!(drained(&h.out), (want, None));

        // More than the pipe holds came with OPENED: it goes out in order as the reader reads.
        let first: Vec<u8> = (0..5_000u32).map(|i| (i % 251) as u8).collect();
        let (mut rig, mut s, h) = connected(&first, 1_000);
        assert_eq!((h.out.len(), s.held()), (1_000, 4_000));
        let mut got = Vec::new();
        while got.len() < first.len() {
            let (bytes, end) = drained(&h.out);
            assert!(!bytes.is_empty() && end.is_none(), "{} read", got.len());
            got.extend(bytes);
            rig.step(&mut s);
        }
        assert!(got == first, "the stream differs");
    }

    #[test]
    fn raw_bytes_cross_both_ways_and_a_half_close_passes_through() {
        let (mut rig, mut s, h) = open(Mode::Connect(80));
        let Handles {
            input, out, ended, ..
        } = h;
        assert_eq!(input.try_write(b"ping"), Ok(4));
        // A frame's header goes raw too.
        assert_eq!(input.try_write(&[1, 0x80, 0xff, 0]), Ok(4));
        input.end(PipeEnd::Eof);
        rig.step(&mut s);
        assert_eq!(streamed(&rig), b"ping\x01\x80\xff\x00");
        let shut = (OP_SHUTDOWN, SHUT_SEND);
        assert_eq!(rig.ops.last(), Some(&shut), "a half-close after the bytes");
        assert_eq!(ended.peek(), None);
        rig.guest_sends(&mut s, b"pong");
        assert_eq!(out.try_read(100), Read::Bytes(b"pong".to_vec()));
        rig.guest_op(&mut s, OP_SHUTDOWN, SHUT_SEND);
        assert_eq!(out.try_read(100), Read::End(PipeEnd::Eof));
        assert_eq!(result(&ended), Some(Ok(End::Closed)));
        assert!(s.is_over());

        // The guest's half-close first: the host still writes, then ends its side.
        let (mut rig, mut s, h) = open(Mode::Connect(80));
        let Handles {
            input, out, ended, ..
        } = h;
        rig.guest_sends(&mut s, b"reply");
        rig.guest_op(&mut s, OP_SHUTDOWN, SHUT_SEND);
        assert_eq!(drained(&out), (b"reply".to_vec(), Some(PipeEnd::Eof)));
        assert_eq!(input.try_write(b"after EOF"), Ok(9));
        rig.step(&mut s);
        assert_eq!(streamed(&rig), b"after EOF");
        assert_eq!(ended.peek(), None, "the host's side is open");
        input.end(PipeEnd::Eof);
        rig.step(&mut s);
        assert_eq!(result(&ended), Some(Ok(End::Closed)));
        assert!(s.is_over());

        // Input that waits for credit: the half-close waits for it.
        let (mut rig, mut s, h) = credit_spent(Mode::Connect(80));
        let Handles { input, .. } = h;
        assert_eq!(input.try_write(b"tail"), Ok(4));
        let total = input.written();
        input.end(PipeEnd::Eof);
        rig.step(&mut s);
        assert!(!rig.ops.iter().any(|(op, _)| *op == OP_SHUTDOWN));
        guest_reads_everything(&mut rig, &mut s);
        let got = streamed(&rig);
        assert!(got.len() as u64 == total && got.ends_with(b"tail"));
        let last = rig
            .ops
            .iter()
            .rposition(|(op, _)| *op == OP_RW)
            .expect("RW");
        let shut = rig.ops.iter().position(|o| *o == (OP_SHUTDOWN, SHUT_SEND));
        assert!(shut.is_some_and(|at| at > last), "{:?}", rig.ops);
    }

    #[test]
    fn connect_errors_map_to_nodes_codes() {
        let no_feature = "kwtty: the guest opened a session without the CONNECT feature";
        let cases = [
            (
                frame(T_ERROR, 0, b"ECONNREFUSED: 127.0.0.1:7999"),
                err(
                    SessionCode::Econnrefused,
                    "kwtty: ECONNREFUSED: 127.0.0.1:7999",
                ),
            ),
            (
                frame(T_ERROR, 0, b"ETIMEDOUT: x"),
                err(SessionCode::Eremote, "kwtty: ETIMEDOUT: x"),
            ),
            (
                frame(T_ERROR, 0, b"unknown critical OPEN option"),
                err(SessionCode::Eremote, "kwtty: unknown critical OPEN option"),
            ),
            (
                opened(FEAT_PIPES, 0, u32::MAX),
                err(SessionCode::Eproto, no_feature),
            ),
        ];
        for (bytes, want) in cases {
            let (mut rig, mut s, h) = started(spec(Mode::Connect(80)), ChannelLimits::open());
            rig.guest_sends(&mut s, &bytes);
            assert_eq!(error(&h.opened), want);
            assert_eq!(error(&h.ended), want);
            assert!(kwtty(&rig).was_reset, "{want:?}: the connection is reset");
            assert!(s.is_over());
        }
        // Off CONNECT the text is the guest's like any other.
        let (mut rig, mut s, h) = started(spec(Mode::Pipes), ChannelLimits::open());
        rig.guest_sends(&mut s, &frame(T_ERROR, 0, b"ECONNREFUSED: x"));
        assert_eq!(error(&h.opened).code, SessionCode::Eremote);
    }

    #[test]
    fn a_guest_reset_fails_both_directions() {
        let reset = |end: &Option<PipeEnd>| {
            matches!(end, Some(PipeEnd::Failed(ErrorKind::ConnectionReset, _)))
        };
        let (mut rig, mut s, h) = open(Mode::Connect(80));
        rig.guest_sends(&mut s, b"before");
        rig.guest_op(&mut s, OP_RST, 0);
        let (got, end) = drained(&h.out);
        assert_eq!(got, b"before");
        assert!(reset(&end), "{end:?}");
        assert!(reset(&h.input.try_write(b"x").err()));
        assert_eq!(result(&h.ended), Some(Ok(End::Lost)));
        assert!(s.is_over());

        // A full output pipe: the reset is met by the next write, not by a read.
        let (mut rig, mut s, h) = open(Mode::Connect(80));
        rig.guest_sends(&mut s, &vec![b'o'; PIPE + 20_000]);
        assert_eq!(h.out.len(), PIPE);
        rig.guest_op(&mut s, OP_RST, 0);
        assert_eq!(h.ended.peek(), None);
        assert_eq!(h.input.try_write(b"x"), Ok(1));
        rig.step(&mut s);
        assert!(reset(&h.input.try_write(b"y").err()));
        let (got, end) = drained(&h.out);
        assert_eq!(got.len(), PIPE);
        assert!(reset(&end), "{end:?}");
        assert_eq!(result(&h.ended), Some(Ok(End::Lost)));

        // After the guest's EOF: the reader has its end, the writer gets the reset.
        let (mut rig, mut s, h) = open(Mode::Connect(80));
        rig.guest_op(&mut s, OP_SHUTDOWN, SHUT_SEND);
        assert_eq!(drained(&h.out), (vec![], Some(PipeEnd::Eof)));
        rig.guest_op(&mut s, OP_RST, 0);
        assert!(reset(&h.input.try_write(b"x").err()));
        assert_eq!(result(&h.ended), Some(Ok(End::Lost)));
        assert!(s.is_over());
    }

    #[test]
    fn shut_read_tells_the_guest_and_drops_what_comes() {
        let (mut rig, mut s, h) = open(Mode::Connect(80));
        rig.guest_sends(&mut s, b"kept");
        rig.command(&mut s, Cmd::ShutRead);
        assert_eq!(rig.ops.last(), Some(&(OP_SHUTDOWN, SHUT_RCV)));
        assert_eq!(drained(&h.out), (b"kept".to_vec(), Some(PipeEnd::Eof)));
        // Past the window: what comes is counted as read, so the guest's credit keeps returning.
        rig.guest_sends(&mut s, &vec![b'd'; 1 << 20]);
        assert_eq!(rig.unsent(), 0, "the credit kept returning");
        assert_eq!(h.out.len(), 0);
        assert_eq!(h.input.try_write(b"still"), Ok(5));
        rig.step(&mut s);
        assert_eq!(streamed(&rig), b"still");
        assert_eq!(h.ended.peek(), None);
    }

    #[test]
    fn close_still_sends_what_was_written_for_8_s_at_most() {
        let tail: Vec<u8> = (0..100_000u32).map(|i| (i % 253) as u8).collect();
        let shut_both = (OP_SHUTDOWN, SHUT_RCV | SHUT_SEND);
        let (mut rig, mut s, h) = credit_spent(Mode::Connect(80));
        assert_eq!(h.input.try_write(&tail), Ok(100_000));
        rig.step(&mut s);
        rig.command(&mut s, Cmd::Close);
        // What was not read is dropped; nothing more is written.
        assert_eq!(drained(&h.out), (vec![], Some(PipeEnd::Eof)));
        let late = h.input.try_write(b"late");
        assert!(matches!(
            late,
            Err(PipeEnd::Failed(ErrorKind::BrokenPipe, _))
        ));
        assert_eq!(h.ended.peek(), None);
        assert!(!rig.ops.iter().any(|(op, _)| *op == OP_SHUTDOWN));
        guest_reads_everything(&mut rig, &mut s);
        let got = streamed(&rig);
        assert_eq!(got.len() as u64, h.input.written());
        assert!(got.ends_with(&tail), "the last 100_000 bytes differ");
        let last = rig
            .ops
            .iter()
            .rposition(|(op, _)| *op == OP_RW)
            .expect("RW");
        let shuts: Vec<_> = rig
            .ops
            .iter()
            .filter(|(op, _)| *op == OP_SHUTDOWN)
            .collect();
        assert_eq!(shuts, [&shut_both]);
        assert!(
            rig.ops[last..].contains(&shut_both),
            "SHUTDOWN(3) after the bytes"
        );
        assert_eq!(result(&h.ended), Some(Ok(End::Closed)));
        assert!(s.is_over());

        // No credit: the close gives up at 8 s with a reset.
        let (mut rig, mut s, h) = credit_spent(Mode::Connect(80));
        assert_eq!(h.input.try_write(&tail), Ok(100_000));
        rig.command(&mut s, Cmd::Close);
        rig.advance(&mut s, CLOSE_WAIT - MS);
        assert!(!rig.ops.contains(&(OP_RST, 0)));
        assert_eq!(h.ended.peek(), None);
        rig.advance(&mut s, MS);
        assert_eq!(rig.ops.last(), Some(&(OP_RST, 0)));
        assert_eq!(result(&h.ended), Some(Ok(End::Closed)));
        assert!(s.is_over());
        assert_eq!(rig.wire.host.conn_count(), 0);
    }

    #[test]
    fn session_codes_have_nodes_names() {
        use SessionCode::*;
        let names = [
            (Etimedout, "ETIMEDOUT"),
            (Eproto, "EPROTO"),
            (Eremote, "EREMOTE"),
            (Econnrefused, "ECONNREFUSED"),
            (Aborted, "ABORTED"),
            (Econnreset, "ECONNRESET"),
            (Econnaborted, "ECONNABORTED"),
            (Epipe, "EPIPE"),
            (Enodev, "ENODEV"),
            (Enoent, "ENOENT"),
            (Enobufs, "ENOBUFS"),
            (Range, "RangeError"),
        ];
        for (code, name) in names {
            assert_eq!(code.name(), name);
        }
        let e = err(Eproto, "kwtty: x");
        assert_eq!(e.to_string(), "kwtty: x");
        let _: &dyn std::error::Error = &e;
    }

    /// A seed for the fuzz to replay (from a failure's `[test] seed N` line); None draws one.
    const FUZZ_SEED: Option<u64> = None;

    #[test]
    fn random_frames_never_panic_and_stay_within_the_caps() {
        let seed = FUZZ_SEED.unwrap_or_else(Rng::seed);
        // First, so that a panic still shows the seed (the harness prints stdout).
        println!("[test] seed {seed}");
        for (i, &mode) in FUZZ_MODES.iter().enumerate() {
            fuzz(mode, seed.wrapping_add(i as u64), 100_000);
        }
    }

    /// One fuzzed session and the caller's ends of it, some of them taken on the way.
    struct Fuzzed {
        rig: Rig,
        s: Session,
        opened: Waiter<Result<Opening, SessionError>>,
        ended: Waiter<Result<End, SessionError>>,
        input: Option<crate::stream::PipeTx>,
        count: crate::stream::WrittenCount,
        out: Option<PipeRx>,
        err: Option<PipeRx>,
        /// One in `reads` steps reads an output (0: never), one in `takes` lets kwtty read.
        reads: u64,
        takes: u64,
    }

    impl Fuzzed {
        fn new(mode: Mode, rng: &mut Rng) -> Fuzzed {
            let mut rig = Rig::new(ChannelLimits::open());
            match rng.below(8) {
                0 => rig.refuse_next(rng.below(5) as usize),
                1 => rig.hang(),
                _ => {}
            }
            let (e, h) = ends(PIPE);
            let sp = OpenSpec {
                timeout: Duration::from_millis(50 + rng.below(3_000)),
                detach_id: matches!(mode, Mode::Pty | Mode::Attach).then(|| "fuzz".into()),
                ..spec(mode)
            };
            let s = rig.start(sp, e);
            Fuzzed {
                rig,
                s,
                opened: h.opened,
                ended: h.ended,
                count: h.input.written_count(),
                input: Some(h.input),
                out: Some(h.out),
                err: Some(h.err),
                reads: [0, 2, 8, 64][rng.below(4) as usize],
                takes: [0, 2, 16][rng.below(3) as usize],
            }
        }

        fn chance(rng: &mut Rng, one_in: u64) -> bool {
            one_in != 0 && rng.below(one_in) == 0
        }
    }

    /// A frame of kwtty's kinds or others; some are valid but for one field. Before OPENED most
    /// are OPENED; after it most are output, so sessions live long enough to fill their pipes.
    fn random_frame(rng: &mut Rng, handshake: bool) -> Vec<u8> {
        let kind = match rng.below(64) {
            _ if handshake && rng.below(4) != 0 => T_OPENED,
            0 => T_EXIT,
            1 => T_ERROR,
            2 => T_OPENED,
            3..=5 => [T_EOF, 9, 200][rng.below(3) as usize],
            6..=24 => T_STDERR,
            _ => T_DATA,
        };
        let mut f = match kind {
            T_OPENED => opened(rng.next() as u32 & 15, rng.next() as u32, rng.next() as u32),
            T_EXIT => exit(rng.below(3) as u8, rng.next() as u8, rng.below(2) as u8),
            T_DATA | T_STDERR => {
                let n = match rng.below(16) {
                    0 => rng.below(MAX_FRAME as u64 + 1),
                    _ => rng.below(20_000),
                } as usize;
                let bytes: Vec<u8> = (0..n).map(|i| i as u8).collect();
                frame(kind, 0, &bytes)
            }
            _ => {
                let n = rng.below(300) as usize;
                let bytes: Vec<u8> = (0..n).map(|_| rng.next() as u8).collect();
                frame(kind, (rng.below(8) == 0) as u8, &bytes)
            }
        };
        if rng.below(if handshake { 4 } else { 32 }) == 0 {
            // Valid but for one field: type, flags, length or a payload byte.
            let at = rng.below(f.len() as u64) as usize;
            f[at] = rng.next() as u8;
        }
        f
    }

    /// The largest values the checks saw, to show the fuzz reached the caps.
    #[derive(Default)]
    struct Peaks {
        pipe: usize,
        parser: usize,
        held: usize,
        controls: usize,
    }

    fn fuzz(mode: Mode, seed: u64, steps: usize) {
        let mut rng = Rng::new(seed);
        let mut z = Fuzzed::new(mode, &mut rng);
        let (mut sessions, mut opens, mut ends_ok, mut listed) = (0, 0, 0, 0);
        let mut most = Peaks::default();
        for step in 0..steps {
            let now = z.rig.wire.now;
            match rng.below(64) {
                0..=19 if z.rig.unsent() < 1 << 20 => {
                    let handshake = z.opened.peek().is_none();
                    let f = random_frame(&mut rng, handshake);
                    z.rig.guest_sends(&mut z.s, &f);
                }
                20 if rng.below(4) == 0 => {
                    let n = rng.below(200) as usize;
                    let bytes: Vec<u8> = (0..n).map(|_| rng.next() as u8).collect();
                    z.rig.guest_sends(&mut z.s, &bytes);
                }
                21 if rng.below(8) == 0 => {
                    let ops = [OP_SHUTDOWN, OP_RST, 6, 7];
                    let op = ops[rng.below(4) as usize];
                    z.rig.guest_op(&mut z.s, op, rng.below(4) as u32);
                }
                22..=29 => {
                    if let Some(tx) = &z.input {
                        let n = rng.below(70_000) as usize;
                        let _ = tx.try_write(&vec![b'w'; n]);
                    }
                }
                30 if rng.below(4) == 0 => match (z.input.take(), rng.below(2)) {
                    (Some(tx), 0) => tx.end(PipeEnd::Eof),
                    (tx, _) => drop(tx),
                },
                31..=41 => {
                    let rx = if rng.below(2) == 0 {
                        &mut z.out
                    } else {
                        &mut z.err
                    };
                    if rng.below(256) == 0 {
                        if let Some(rx) = rx.take() {
                            rx.discard();
                        }
                    } else if let Some(rx) = rx
                        && Fuzzed::chance(&mut rng, z.reads)
                    {
                        let _ = rx.try_read(rng.below(300_000) as usize);
                    }
                }
                42..=47 => {
                    for _ in 0..=rng.below(16) {
                        let at = match rng.below(8) {
                            0 => rng.below(1 << 20),
                            _ => z.count.get(),
                        };
                        let cmd = match rng.below(512) {
                            0 => Cmd::Close,
                            1 => Cmd::Reset,
                            2..=9 => Cmd::Cancel,
                            10 => Cmd::ShutRead,
                            11..=299 => Cmd::Signal {
                                at,
                                name: signal_name("TERM").expect("a name"),
                            },
                            _ => Cmd::Resize {
                                at,
                                size: Size {
                                    cols: rng.next() as u16,
                                    rows: rng.next() as u16,
                                    xpixel: 0,
                                    ypixel: 0,
                                },
                            },
                        };
                        z.s.command(cmd, &mut z.rig.wire.host, now);
                    }
                }
                48..=51 if Fuzzed::chance(&mut rng, z.takes) => {
                    z.rig.guest_reads(rng.below(300_000) as usize);
                }
                52..=55 => {
                    let ms = match rng.below(16) {
                        0 => 1_000 + rng.below(10_000),
                        _ => rng.below(300),
                    };
                    z.rig.advance(&mut z.s, Duration::from_millis(ms));
                }
                56 if rng.below(64) == 0 => {
                    z.s.kernel_exited(&mut z.rig.wire.host);
                    z.rig.wire.host.shutdown("the kernel exited");
                }
                _ => {}
            }
            z.rig.step(&mut z.s);
            let ctx = || format!("seed {seed} {mode:?} step {step}");
            for rx in [&z.out, &z.err].into_iter().flatten() {
                assert!(rx.len() <= PIPE, "{}: a pipe holds {}", ctx(), rx.len());
                most.pipe = most.pipe.max(rx.len());
            }
            let parser = z.s.buffered();
            assert!(
                parser <= FRAME_HEADER + MAX_FRAME,
                "{}: the parser holds {parser}",
                ctx()
            );
            assert!(
                z.s.held() <= MAX_FRAME,
                "{}: {} bytes held",
                ctx(),
                z.s.held()
            );
            let controls = z.s.waiting_controls();
            assert!(
                controls <= MAX_CONTROL,
                "{}: {controls} control frames wait",
                ctx()
            );
            if z.s.detachable().is_some() {
                let live = matches!(result(&z.opened), Some(Ok(_))) && z.ended.peek().is_none();
                assert!(live, "{}: listed but not live", ctx());
                listed += 1;
            }
            most.parser = most.parser.max(parser);
            most.held = most.held.max(z.s.held());
            most.controls = most.controls.max(controls);
            if z.s.is_over() {
                let left = z.rig.wire.host.conn_count();
                assert_eq!(left, 0, "{}: over, {left} connections left", ctx());
                let ended =
                    result(&z.ended).unwrap_or_else(|| panic!("{}: over, not ended", ctx()));
                assert!(result(&z.opened).is_some(), "{}: over, opened unset", ctx());
                opens += matches!(result(&z.opened), Some(Ok(_))) as usize;
                ends_ok += ended.is_ok() as usize;
                sessions += 1;
                z = Fuzzed::new(mode, &mut rng);
            }
        }
        println!(
            "[test] seed {seed} {mode:?}: {sessions} sessions over, {opens} opened, {ends_ok} ended \
             Ok, {listed} steps listed; at most {} in a pipe, {} in the parser, {} held, {} control \
             frames waiting",
            most.pipe, most.parser, most.held, most.controls
        );
        // The fuzz did what it names: sessions ran, opened and ended, and reached the caps.
        let ctx = format!("seed {seed} {mode:?}");
        assert!(
            sessions > 0 && opens > 0 && ends_ok > 0,
            "{ctx}: too little ran"
        );
        assert_eq!(most.pipe, PIPE, "{ctx}: no pipe filled");
        let detachable = matches!(mode, Mode::Pty | Mode::Attach);
        assert_eq!(listed > 0, detachable, "{ctx}: {listed} steps listed");
        if mode != Mode::Connect(80) {
            assert_eq!(
                most.controls, MAX_CONTROL,
                "{ctx}: the controls cap not reached"
            );
        }
    }
}
