// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! kwtty's wire format: frames, OPEN's options, start failures. A port of `js/core/tty.ts`; no I/O.

use std::time::Duration;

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
pub(crate) const FEAT_PIPES: u32 = 1;
pub(crate) const FEAT_CONNECT: u32 = 2;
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
        let critical = if matches!(u.as_str(), "" | "root" | "0") {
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
    // SAFETY: `b` is valid for writes of its 16 bytes, under getentropy's 256.
    if unsafe { libc::getentropy(b.as_mut_ptr().cast(), b.len()) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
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
}

impl FrameParser {
    pub(crate) fn push(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    /// One whole frame, else None.
    pub(crate) fn next(&mut self) -> Option<Frame> {
        let head = self.buf.get(..FRAME_HEADER)?;
        let (kind, flags) = (head[0], head[1]);
        let n = usize::from(u16::from_le_bytes([head[2], head[3]]));
        let payload = self.buf.get(FRAME_HEADER..FRAME_HEADER + n)?.to_vec();
        self.buf.drain(..FRAME_HEADER + n);
        Some(Frame {
            kind,
            flags,
            payload,
        })
    }

    /// Bytes held that next() has not handed out.
    pub(crate) fn buffered(&self) -> usize {
        self.buf.len()
    }

    /// Takes the bytes held (after CONNECT's OPENED they belong to the stream).
    pub(crate) fn rest(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.buf)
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
            ..opts(s)
        };
        assert_eq!(encode_open(&o).unwrap_err(), detach);
        let o = OpenOpts {
            connect: Some(80),
            detach: Some(("abc", 0)),
            ..opts(s)
        };
        assert_eq!(encode_open(&o).unwrap_err(), detach);
        for id in ["", "a b", "a/b", &"a".repeat(65)] {
            refused(
                &OpenOpts {
                    detach: Some((id, 0)),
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
