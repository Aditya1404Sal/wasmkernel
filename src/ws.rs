// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A WebSocket (RFC 6455) client to a server in the guest (Node's `websocketOver`,
//! js/core/ws.ts) over `Machine::connect`: one masked write per frame, messages read only as
//! the caller pulls them (so vsock credit follows the reader), pings answered while reading.
//! No extensions, no TLS. A protocol error from the server fails the connection: a close frame
//! with the reason, then 1006 to the caller, as browsers report it.

use std::collections::HashSet;
use std::fmt;
use std::io;
use std::net::Shutdown;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use tungstenite::handshake::client::generate_key;
use tungstenite::handshake::derive_accept_key;

use crate::api::{CancelToken, ConnectOptions, GuestStream};
use crate::fetch::{
    FetchCode, FetchError, LineSource, Target, is_token, parse_url, quoted, read_head,
};
use crate::tty::{SessionCode, SessionError};

/// Request headers `websocket_over` sets itself, or that would break the handshake.
const SKIP_REQUEST: [&str; 12] = [
    "host",
    "connection",
    "upgrade",
    "content-length",
    "transfer-encoding",
    "keep-alive",
    "te",
    "sec-websocket-key",
    "sec-websocket-version",
    "sec-websocket-protocol",
    "sec-websocket-extensions",
    "sec-websocket-accept",
];
const OP_CONT: u8 = 0;
const OP_TEXT: u8 = 1;
const OP_BINARY: u8 = 2;
const OP_CLOSE: u8 = 8;
const OP_PING: u8 = 9;
const OP_PONG: u8 = 10;
const READ_CHUNK: usize = 16_384;
/// The most one payload read asks for, so a large frame's buffer grows as its bytes come.
const BIG_READ: usize = 1 << 20;

/// What `Machine::websocket` takes besides the URL (Node's `WebSocketOverOptions`).
#[derive(Clone, Debug)]
pub struct WebSocketOptions {
    /// Subprotocols to offer (`Sec-WebSocket-Protocol`).
    pub protocols: Vec<String>,
    /// More request headers (Origin, User-Agent, Cookie); the handshake's own are set here.
    pub headers: Vec<(String, String)>,
    /// The largest message accepted, in bytes; a larger one fails the connection (1009).
    pub max_message: usize,
    /// How long `close` waits for the server's close frame before it drops the connection.
    pub close_timeout: Duration,
    pub connect: ConnectOptions,
    /// Ends the connect and the handshake with Aborted, not an open connection (close it); the
    /// connect's cancel unless `connect.cancel` is set.
    pub cancel: Option<CancelToken>,
}

impl Default for WebSocketOptions {
    fn default() -> WebSocketOptions {
        WebSocketOptions {
            protocols: Vec::new(),
            headers: Vec::new(),
            max_message: 64 << 20,
            close_timeout: Duration::from_secs(5),
            connect: ConnectOptions::default(),
            cancel: None,
        }
    }
}

/// One message.
#[derive(Clone, Debug, PartialEq)]
pub enum WsMessage {
    Text(String),
    Binary(Vec<u8>),
}

/// How a connection ended, as a browser's CloseEvent says it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WebSocketClose {
    /// The server's close code; 1005 if its close frame had none, 1006 if it ended without one.
    pub code: u16,
    pub reason: String,
    /// Both close frames went through.
    pub was_clean: bool,
}

/// Why a WebSocket could not open, or `close` refused its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WebSocketCode {
    /// Node's TypeError, SyntaxError and RangeError: a bad argument.
    Type,
    /// The server refused the handshake or got it wrong; `status` 0 when it sent no head.
    Handshake {
        status: u16,
    },
    /// `connect` failed with this code.
    Session(SessionCode),
    Aborted,
    /// Writing the request failed with this kind.
    Io(io::ErrorKind),
}

/// A WebSocket failure; `Display` is the message.
#[derive(Clone, Debug, PartialEq)]
pub struct WebSocketError {
    pub code: WebSocketCode,
    pub message: String,
}

impl WebSocketError {
    fn new(code: WebSocketCode, message: impl Into<String>) -> WebSocketError {
        WebSocketError {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for WebSocketError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for WebSocketError {}

fn type_error(message: impl Into<String>) -> WebSocketError {
    WebSocketError::new(WebSocketCode::Type, message)
}

fn refused(status: u16, message: impl Into<String>) -> WebSocketError {
    WebSocketError::new(WebSocketCode::Handshake { status }, message)
}

fn aborted() -> WebSocketError {
    WebSocketError::new(
        WebSocketCode::Aborted,
        "websocketOver: the request was aborted",
    )
}

/// A `fetchOver: ` text as Node's ws.ts words it.
fn renamed(message: &str) -> String {
    let m = message.strip_prefix("fetchOver: ").unwrap_or(message);
    format!("websocketOver: {m}")
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The byte stream under a WebSocket: a guest connection, or a socket in the tests.
pub(crate) trait Transport: Send + Sync + 'static {
    fn read(&self, buf: &mut [u8]) -> io::Result<usize>;
    fn write_all(&self, buf: &[u8]) -> io::Result<()>;
    /// A read that waits longer than `d` fails; None waits without end.
    fn set_read_timeout(&self, d: Option<Duration>) -> io::Result<()>;
    /// A write that waits longer than `d` fails; None waits without end.
    fn set_write_timeout(&self, d: Option<Duration>) -> io::Result<()>;
    /// Ends both ways after what was written (Node's `writer.close()` and `reader.cancel()`).
    fn close(&self);
    /// Ends both ways at once (Node's `writer.abort()`).
    fn reset(&self);
}

impl Transport for GuestStream {
    fn read(&self, buf: &mut [u8]) -> io::Result<usize> {
        io::Read::read(&mut &*self, buf)
    }

    fn write_all(&self, buf: &[u8]) -> io::Result<()> {
        io::Write::write_all(&mut &*self, buf)
    }

    fn set_read_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        GuestStream::set_read_timeout(self, d)
    }

    fn set_write_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        GuestStream::set_write_timeout(self, d)
    }

    fn close(&self) {
        // A close that cannot fail.
        let _ = self.shutdown(Shutdown::Both);
    }

    fn reset(&self) {
        GuestStream::reset(self);
    }
}

#[cfg(test)]
impl Transport for std::os::unix::net::UnixStream {
    fn read(&self, buf: &mut [u8]) -> io::Result<usize> {
        io::Read::read(&mut &*self, buf)
    }

    fn write_all(&self, buf: &[u8]) -> io::Result<()> {
        io::Write::write_all(&mut &*self, buf)
    }

    fn set_read_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        std::os::unix::net::UnixStream::set_read_timeout(self, d)
    }

    fn set_write_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        std::os::unix::net::UnixStream::set_write_timeout(self, d)
    }

    fn close(&self) {
        let _ = self.shutdown(Shutdown::Both);
    }

    fn reset(&self) {
        let _ = self.shutdown(Shutdown::Both);
    }
}

/// Fills `b` (at most 256 bytes) with random bytes: the frames' masks.
fn random(b: &mut [u8]) -> io::Result<()> {
    // SAFETY: `b` is valid for writes of its length, which callers keep under getentropy's 256.
    if unsafe { libc::getentropy(b.as_mut_ptr().cast(), b.len()) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

/// One frame from the client: masked, its payload length in the smallest form.
fn frame(op: u8, payload: &[u8]) -> io::Result<Vec<u8>> {
    let n = payload.len();
    let mut out = Vec::with_capacity(14 + n);
    out.push(0x80 | op);
    match n {
        0..=125 => out.push(0x80 | n as u8),
        126..=0xffff => {
            out.push(0x80 | 126);
            out.extend_from_slice(&(n as u16).to_be_bytes());
        }
        _ => {
            out.push(0x80 | 127);
            out.extend_from_slice(&(n as u64).to_be_bytes());
        }
    }
    let mut key = [0u8; 4];
    random(&mut key)?;
    out.extend_from_slice(&key);
    out.extend(payload.iter().enumerate().map(|(i, b)| b ^ key[i & 3]));
    Ok(out)
}

fn close_payload(code: Option<u16>, reason: &str) -> Vec<u8> {
    let Some(code) = code else {
        return Vec::new();
    };
    let mut out = code.to_be_bytes().to_vec();
    out.extend_from_slice(reason.as_bytes());
    out
}

/// A close code an application may send (RFC 6455 7.4).
fn sendable(code: u16) -> bool {
    code == 1000 || (3000..=4999).contains(&code)
}

/// A close code a peer may put in a close frame.
fn receivable(code: u16) -> bool {
    let known = (1000..=1014).contains(&code) && !matches!(code, 1004..=1006);
    known || (3000..=4999).contains(&code)
}

/// UTF-8 as Node's TextDecoder decodes it: a leading BOM dropped.
fn utf8(b: Vec<u8>) -> Option<String> {
    let s = String::from_utf8(b).ok()?;
    Some(match s.strip_prefix('\u{feff}') {
        Some(rest) => rest.to_string(),
        None => s,
    })
}

/// The URL's port, Host and request target, by `fetch_over`'s rules (ws: as http:).
fn target(url: &str) -> Result<Target, WebSocketError> {
    let invalid = || {
        let text = format!("websocketOver: invalid URL {}", quoted(url.as_bytes()));
        type_error(text)
    };
    let (scheme, rest) = url.split_once(':').ok_or_else(invalid)?;
    let scheme_ok = scheme.starts_with(|c: char| c.is_ascii_alphabetic())
        && scheme
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "+-.".contains(c));
    if !scheme_ok {
        return Err(invalid());
    }
    let scheme = scheme.to_ascii_lowercase();
    if scheme != "ws" && scheme != "http" {
        let e = format!("websocketOver: only ws: and http: URLs are supported, not {scheme}:");
        return Err(type_error(e));
    }
    parse_url(&format!("http:{rest}")).map_err(|e| {
        if e.message.starts_with("fetchOver: invalid URL") {
            invalid()
        } else {
            type_error(renamed(&e.message))
        }
    })
}

fn check_protocols(protocols: &[String]) -> Result<(), WebSocketError> {
    for p in protocols {
        if !is_token(p.as_bytes()) {
            let shown = serde_json::to_string(p).unwrap_or_default();
            let e = format!("websocketOver: invalid subprotocol {shown}");
            return Err(type_error(e));
        }
    }
    let mut seen = HashSet::new();
    if !protocols.iter().all(|p| seen.insert(p)) {
        return Err(type_error("websocketOver: a subprotocol is offered twice"));
    }
    Ok(())
}

/// The caller's headers as Node's `Headers` lists them: names in lowercase and sorted, a
/// repeated name's values joined with ", ".
fn extra_headers(headers: &[(String, String)]) -> Result<Vec<(String, String)>, WebSocketError> {
    let plain = |s: &str| {
        s.chars()
            .all(|c| c as u32 <= 0xff && c != '\r' && c != '\n')
    };
    let mut all = Vec::with_capacity(headers.len());
    for (name, value) in headers {
        if !plain(name) || !plain(value) {
            let e = "websocketOver: a request header is not Latin-1 text";
            return Err(type_error(e));
        }
        if !is_token(name.as_bytes()) {
            let e = "websocketOver: a request header name is not a token";
            return Err(type_error(e));
        }
        let value = value.trim_matches([' ', '\t']).to_string();
        all.push((name.to_ascii_lowercase(), value));
    }
    all.sort_by(|a, b| a.0.cmp(&b.0));
    let mut out: Vec<(String, String)> = Vec::with_capacity(all.len());
    for (name, value) in all {
        match out.last_mut() {
            Some((last, joined)) if *last == name && name != "set-cookie" => {
                joined.push_str(", ");
                joined.push_str(&value);
            }
            _ => out.push((name, value)),
        }
    }
    Ok(out)
}

/// The handshake request's bytes (header texts are Latin-1).
fn request_head(t: &Target, key: &str, opts: &WebSocketOptions) -> Result<Vec<u8>, WebSocketError> {
    let mut head = format!(
        "GET {} HTTP/1.1\r\nHost: {}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n\
         Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n",
        t.path, t.host
    );
    if !opts.protocols.is_empty() {
        let offered = opts.protocols.join(", ");
        head.push_str(&format!("Sec-WebSocket-Protocol: {offered}\r\n"));
    }
    for (name, value) in extra_headers(&opts.headers)? {
        if !SKIP_REQUEST.contains(&name.as_str()) {
            head.push_str(&format!("{name}: {value}\r\n"));
        }
    }
    head.push_str("\r\n");
    Ok(head.chars().map(|c| c as u8).collect())
}

/// Opens a WebSocket over the stream `connect` opens to the URL's port (default 80); only ws:
/// and http: URLs. The host goes only into the Host header.
pub(crate) fn websocket_over<C: Transport>(
    connect: impl FnOnce(u16, &ConnectOptions) -> Result<C, SessionError>,
    url: &str,
    opts: &WebSocketOptions,
) -> Result<GuestWebSocket, WebSocketError> {
    let t = target(url)?;
    check_protocols(&opts.protocols)?;
    if opts.cancel.as_ref().is_some_and(CancelToken::is_cancelled) {
        return Err(aborted());
    }
    let key = generate_key();
    let head = request_head(&t, &key, opts)?;
    let mut how = opts.connect.clone();
    if how.cancel.is_none() {
        how.cancel = opts.cancel.clone();
    }
    let conn = connect(t.port, &how)
        .map_err(|e| WebSocketError::new(WebSocketCode::Session(e.code), e.message))?;
    open_over(Arc::new(conn), &head, &key, opts)
}

/// The handshake on a connected stream; then the open WebSocket.
pub(crate) fn open_over(
    conn: Arc<dyn Transport>,
    head: &[u8],
    key: &str,
    opts: &WebSocketOptions,
) -> Result<GuestWebSocket, WebSocketError> {
    let cancelled = Arc::new(AtomicBool::new(false));
    let hook = opts.cancel.as_ref().map(|token| {
        let (c, flag) = (conn.clone(), cancelled.clone());
        token.on_cancel(Box::new(move || {
            flag.store(true, SeqCst);
            c.reset();
        }))
    });
    let mut input = Input {
        src: Source {
            conn: conn.clone(),
            deadline: None,
            timed: false,
        },
        buf: Vec::new(),
        pos: 0,
        line_bytes: 0,
    };
    let shaken = handshake(&*conn, &mut input, head, key, &opts.protocols);
    drop(hook);
    let protocol = match shaken {
        _ if cancelled.load(SeqCst) => Err(aborted()),
        other => other,
    }
    .inspect_err(|_| conn.reset())?;
    let state = State {
        phase: Phase::Open,
        end: None,
        close_sent: false,
        reading: false,
        writing: false,
    };
    let sh = Shared {
        conn,
        protocol,
        max_message: opts.max_message,
        close_timeout: opts.close_timeout,
        input: Mutex::new(input),
        state: Mutex::new(state),
        changed: Condvar::new(),
    };
    Ok(GuestWebSocket(Arc::new(Handle(Arc::new(sh)))))
}

/// Writes the request and checks the answer; the subprotocol the server picked, or "".
fn handshake(
    conn: &dyn Transport,
    input: &mut Input,
    head: &[u8],
    key: &str,
    offered: &[String],
) -> Result<String, WebSocketError> {
    conn.write_all(head)
        .map_err(|e| WebSocketError::new(WebSocketCode::Io(e.kind()), e.to_string()))?;
    let res = read_head(input).map_err(|e| refused(0, renamed(&e.message)))?;
    let get = |n: &str| {
        let named = res.headers.iter().filter(|(k, _)| k == n);
        named.map(|(_, v)| v.as_str()).collect::<Vec<_>>()
    };
    let tokens = |n: &str| {
        let parts = get(n).into_iter().flat_map(|v| v.split(','));
        let parts = parts.map(|t| t.trim().to_ascii_lowercase());
        parts.filter(|t| !t.is_empty()).collect::<Vec<_>>()
    };
    if res.status != 101 {
        let said = format!(
            "websocketOver: the server answered {} {}",
            res.status, res.status_text
        );
        let e = format!("{} instead of switching to WebSocket", said.trim_end());
        return Err(refused(res.status, e));
    }
    if !tokens("upgrade").iter().any(|t| t == "websocket") {
        let e = "websocketOver: the 101 response has no Upgrade: websocket";
        return Err(refused(101, e));
    }
    if !tokens("connection").iter().any(|t| t == "upgrade") {
        let e = "websocketOver: the 101 response has no Connection: upgrade";
        return Err(refused(101, e));
    }
    if get("sec-websocket-accept").join(",") != derive_accept_key(key.as_bytes()) {
        return Err(refused(101, "websocketOver: wrong Sec-WebSocket-Accept"));
    }
    if !tokens("sec-websocket-extensions").is_empty() {
        let e = "websocketOver: the server picked an extension that was not offered";
        return Err(refused(101, e));
    }
    let picked: Vec<&str> = get("sec-websocket-protocol")
        .into_iter()
        .map(str::trim)
        .collect();
    let known = |p: &&str| offered.iter().any(|o| o == p);
    if picked.len() > 1 || picked.first().is_some_and(|p| !known(p)) {
        let e = format!(
            "websocketOver: the server picked a subprotocol that was not offered ({})",
            picked.join(", ")
        );
        return Err(refused(101, e));
    }
    Ok(picked.first().map_or(String::new(), |p| p.to_string()))
}

/// The stream's reads, bounded by `deadline` while a close drains it.
struct Source {
    conn: Arc<dyn Transport>,
    deadline: Option<Instant>,
    /// The stream has a read timeout set.
    timed: bool,
}

impl Source {
    /// One read; Ok(0) at the end.
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        match self.deadline {
            Some(d) => {
                let left = d.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    return Err(io::ErrorKind::TimedOut.into());
                }
                self.conn.set_read_timeout(Some(left))?;
                self.timed = true;
            }
            None if self.timed => {
                self.conn.set_read_timeout(None)?;
                self.timed = false;
            }
            None => {}
        }
        loop {
            match self.conn.read(out) {
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                r => return r,
            }
        }
    }
}

/// A buffer over the stream (Node's `Input`): the handshake's head, then frames.
struct Input {
    src: Source,
    buf: Vec<u8>,
    pos: usize,
    line_bytes: usize,
}

impl Input {
    fn buffered(&self) -> usize {
        self.buf.len() - self.pos
    }

    /// Reads one more piece into the buffer; false at the end.
    fn more(&mut self) -> io::Result<bool> {
        self.buf.drain(..self.pos);
        self.pos = 0;
        let at = self.buf.len();
        self.buf.resize(at + READ_CHUNK, 0);
        let got = self.src.read(&mut self.buf[at..]);
        self.buf.truncate(at + got.as_ref().map_or(0, |n| *n));
        Ok(got? > 0)
    }

    fn exact<const N: usize>(&mut self) -> Result<[u8; N], Fail> {
        while self.buffered() < N {
            if !self.more().map_err(|_| Fail::Abnormal)? {
                return Err(Fail::Abnormal);
            }
        }
        let mut out = [0u8; N];
        out.copy_from_slice(&self.buf[self.pos..self.pos + N]);
        self.pos += N;
        Ok(out)
    }

    /// Appends the next `n` bytes to `out`; a large payload is read straight into it.
    fn read_into(&mut self, out: &mut Vec<u8>, n: usize) -> Result<(), Fail> {
        let end = out.len() + n;
        loop {
            let take = self.buffered().min(end - out.len());
            out.extend_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            let want = end - out.len();
            if want == 0 {
                return Ok(());
            }
            if want >= READ_CHUNK {
                let at = out.len();
                out.resize(at + want.min(BIG_READ), 0);
                let got = self.src.read(&mut out[at..]);
                out.truncate(at + got.as_ref().map_or(0, |n| *n));
                if !matches!(got, Ok(1..)) {
                    return Err(Fail::Abnormal);
                }
            } else if !self.more().map_err(|_| Fail::Abnormal)? {
                return Err(Fail::Abnormal);
            }
        }
    }
}

impl LineSource for Input {
    fn unread(&self) -> &[u8] {
        &self.buf[self.pos..]
    }

    fn take_line(&mut self, n: usize) {
        self.pos += n;
        self.line_bytes += n;
    }

    fn line_bytes(&self) -> usize {
        self.line_bytes
    }

    fn fill(&mut self) -> Result<bool, FetchError> {
        self.more().map_err(|e| FetchError {
            code: FetchCode::Io(e.kind()),
            message: e.to_string(),
        })
    }
}

/// Why reading stopped: the stream broke (1006), or the server broke the protocol.
enum Fail {
    Abnormal,
    Protocol(u16, String),
}

fn broke(code: u16, why: &str) -> Fail {
    Fail::Protocol(code, why.into())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Open,
    Closing,
    Closed,
}

#[derive(Clone, Copy)]
enum Lane {
    Read,
    Write,
}

struct State {
    phase: Phase,
    /// How it ended, once closed.
    end: Option<WebSocketClose>,
    /// Our close frame went out (or its write was tried): no second one.
    close_sent: bool,
    /// One reader at a time: a `recv`, or the drain of `close` (N4).
    reading: bool,
    /// One whole frame at a time.
    writing: bool,
}

impl State {
    fn lane(&mut self, lane: Lane) -> &mut bool {
        match lane {
            Lane::Read => &mut self.reading,
            Lane::Write => &mut self.writing,
        }
    }
}

/// A turn at reading or writing, handed on at its drop.
struct Turn<'a> {
    sh: &'a Shared,
    lane: Lane,
}

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        *self.sh.state().lane(self.lane) = false;
        self.sh.changed.notify_all();
    }
}

/// What the clones and the `ws-close` thread share.
struct Shared {
    conn: Arc<dyn Transport>,
    protocol: String,
    max_message: usize,
    close_timeout: Duration,
    /// Taken only by the holder of the reading turn.
    input: Mutex<Input>,
    state: Mutex<State>,
    changed: Condvar,
}

impl Shared {
    fn state(&self) -> MutexGuard<'_, State> {
        lock(&self.state)
    }

    fn phase(&self) -> Phase {
        self.state().phase
    }

    /// Waits for the lane; None once closed, or at `deadline`.
    fn turn(&self, lane: Lane, deadline: Option<Instant>) -> Option<Turn<'_>> {
        let mut st = self.state();
        loop {
            if st.phase == Phase::Closed {
                return None;
            }
            let busy = st.lane(lane);
            if !*busy {
                *busy = true;
                return Some(Turn { sh: self, lane });
            }
            st = match deadline {
                None => self
                    .changed
                    .wait(st)
                    .unwrap_or_else(PoisonError::into_inner),
                Some(d) => {
                    let left = d.saturating_duration_since(Instant::now());
                    if left.is_zero() {
                        return None;
                    }
                    let waited = self.changed.wait_timeout(st, left);
                    waited.unwrap_or_else(PoisonError::into_inner).0
                }
            };
        }
    }

    /// One whole frame while open; Ok(false) when not open.
    fn write_frame(&self, op: u8, payload: &[u8]) -> io::Result<bool> {
        let f = frame(op, payload)?;
        let Some(_turn) = self.turn(Lane::Write, None) else {
            return Ok(false);
        };
        if self.phase() != Phase::Open {
            return Ok(false);
        }
        self.conn.write_all(&f)?;
        Ok(true)
    }

    /// Our one close frame, unless it went: waits for the writer and writes until `deadline`.
    fn write_close(&self, payload: &[u8], deadline: Option<Instant>) {
        let Ok(f) = frame(OP_CLOSE, payload) else {
            return;
        };
        let Some(_turn) = self.turn(Lane::Write, deadline) else {
            return;
        };
        if std::mem::replace(&mut self.state().close_sent, true) {
            return;
        }
        let limit = deadline.map(|d| d.saturating_duration_since(Instant::now()));
        if limit.is_some_and(|l| l.is_zero()) || self.conn.set_write_timeout(limit).is_err() {
            return;
        }
        // A failed write shows in the read that follows, or at the drain's deadline.
        let _ = self.conn.write_all(&f);
        let _ = self.conn.set_write_timeout(None);
    }

    /// The connection is over: reported once, both ways released.
    fn finish(&self, end: WebSocketClose, clean: bool) {
        {
            let mut st = self.state();
            if st.phase == Phase::Closed {
                return;
            }
            st.phase = Phase::Closed;
            st.end = Some(end);
        }
        self.changed.notify_all();
        if clean {
            self.conn.close();
        } else {
            self.conn.reset();
        }
    }

    fn abnormal(&self) {
        let end = WebSocketClose {
            code: 1006,
            reason: String::new(),
            was_clean: false,
        };
        self.finish(end, false);
    }

    /// The server broke the protocol: a close frame saying why, then the connection dropped.
    fn fail(&self, code: u16, reason: &str) {
        if self.phase() == Phase::Open {
            let deadline = Instant::now().checked_add(self.close_timeout);
            self.write_close(&close_payload(Some(code), reason), deadline);
        }
        self.abnormal();
    }

    /// Node's `close()`: our close frame, then a `ws-close` thread reads (dropping data) until
    /// the server's close frame, or drops the connection at the timeout.
    fn start_close(self: &Arc<Self>, code: Option<u16>, reason: &str) {
        {
            let mut st = self.state();
            if st.phase != Phase::Open {
                return;
            }
            st.phase = Phase::Closing;
        }
        let deadline = Instant::now().checked_add(self.close_timeout);
        self.write_close(&close_payload(code, reason), deadline);
        let sh = self.clone();
        let drain = thread::Builder::new()
            .name("ws-close".into())
            .spawn(move || sh.drain(deadline));
        if drain.is_err() {
            self.abnormal();
        }
    }

    fn drain(&self, deadline: Option<Instant>) {
        while let Some(_turn) = self.turn(Lane::Read, deadline) {
            let mut input = lock(&self.input);
            input.src.deadline = deadline;
            let m = self.read_message(&mut input);
            input.src.deadline = None;
            if m.is_none() {
                return;
            }
        }
        // The deadline passed while a `recv` held the stream: the reset ends its read.
        self.abnormal();
    }

    /// The next data message, None once the connection is closed (Node's `readMessage`).
    fn read_message(&self, input: &mut Input) -> Option<WsMessage> {
        match self.read_frames(input) {
            Ok(m) => m,
            Err(Fail::Protocol(code, why)) => {
                self.fail(code, &why);
                None
            }
            Err(Fail::Abnormal) => {
                self.abnormal();
                None
            }
        }
    }

    fn read_frames(&self, input: &mut Input) -> Result<Option<WsMessage>, Fail> {
        let mut op = None;
        let mut data = Vec::new();
        loop {
            if self.phase() == Phase::Closed {
                return Ok(None);
            }
            let [b0, b1] = input.exact::<2>()?;
            let fin = b0 & 0x80 != 0;
            let opcode = b0 & 0x0f;
            if b0 & 0x70 != 0 {
                return Err(broke(1002, "reserved bits set"));
            }
            if b1 & 0x80 != 0 {
                return Err(broke(1002, "a masked frame from the server"));
            }
            let len = match b1 & 0x7f {
                126 => u64::from(u16::from_be_bytes(input.exact::<2>()?)),
                127 => {
                    let n = u64::from_be_bytes(input.exact::<8>()?);
                    if n >> 32 > 0x1f_ffff {
                        return Err(broke(1009, "frame too large"));
                    }
                    n
                }
                n => u64::from(n),
            };
            if opcode >= 8 {
                if !fin || len > 125 {
                    return Err(broke(1002, "a fragmented or long control frame"));
                }
                let mut p = Vec::new();
                input.read_into(&mut p, len as usize)?;
                match opcode {
                    OP_PING => {
                        if self.phase() == Phase::Open {
                            // A failed pong shows in the next read.
                            let _ = self.write_frame(OP_PONG, &p);
                        }
                    }
                    OP_CLOSE => return self.closed_by_server(p).map(|()| None),
                    OP_PONG => {}
                    _ => return Err(broke(1002, &format!("unknown opcode {opcode}"))),
                }
                continue;
            }
            match opcode {
                OP_CONT if op.is_none() => {
                    return Err(broke(1002, "a continuation frame with no message"));
                }
                OP_CONT => {}
                OP_TEXT | OP_BINARY if op.is_some() => {
                    return Err(broke(1002, "a new message inside a fragmented one"));
                }
                OP_TEXT | OP_BINARY => op = Some(opcode),
                _ => return Err(broke(1002, &format!("unknown opcode {opcode}"))),
            }
            if data.len() as u64 + len > self.max_message as u64 {
                return Err(broke(1009, "message too large"));
            }
            // At most max_message, so it fits a usize.
            input.read_into(&mut data, len as usize)?;
            if !fin {
                continue;
            }
            let kind = op.take();
            let message = std::mem::take(&mut data);
            if self.phase() != Phase::Open {
                // Closing: data is dropped, as by browsers.
                continue;
            }
            if kind == Some(OP_BINARY) {
                return Ok(Some(WsMessage::Binary(message)));
            }
            return match utf8(message) {
                Some(s) => Ok(Some(WsMessage::Text(s))),
                None => Err(broke(1007, "a text message that is not UTF-8")),
            };
        }
    }

    /// The server's close frame `p`: echoed unless ours went first, then a clean end.
    fn closed_by_server(&self, p: Vec<u8>) -> Result<(), Fail> {
        if p.len() == 1 {
            return Err(broke(1002, "a close frame of one byte"));
        }
        let code = match p[..] {
            [hi, lo, ..] => u16::from_be_bytes([hi, lo]),
            _ => 1005,
        };
        if p.len() >= 2 && !receivable(code) {
            return Err(broke(1002, "an invalid close code"));
        }
        let reason = utf8(p.get(2..).unwrap_or_default().to_vec());
        let reason = reason.ok_or_else(|| broke(1007, "a close reason that is not UTF-8"))?;
        if self.phase() == Phase::Open {
            let deadline = Instant::now().checked_add(self.close_timeout);
            self.write_close(&p[..p.len().min(2)], deadline);
        }
        let end = WebSocketClose {
            code,
            reason,
            was_clean: true,
        };
        self.finish(end, true);
        Ok(())
    }
}

/// One open WebSocket to the guest; `Clone + Send + Sync`. One thread may send while another
/// reads. The last clone's drop closes it, as Node's cancel of the messages does.
#[derive(Clone)]
pub struct GuestWebSocket(Arc<Handle>);

/// What the clones share; the `ws-close` thread holds only the `Shared`.
struct Handle(Arc<Shared>);

impl Drop for Handle {
    fn drop(&mut self) {
        self.0.start_close(None, "");
    }
}

impl GuestWebSocket {
    fn shared(&self) -> &Arc<Shared> {
        &self.0.0
    }

    /// The subprotocol the server picked, or "".
    pub fn protocol(&self) -> &str {
        &self.shared().protocol
    }

    /// The next message, read from the stream now (pings answered on the way); None once the
    /// connection is closed. One reader at a time: another `recv` waits for this one.
    pub fn recv(&self) -> Option<WsMessage> {
        let sh = self.shared();
        let _turn = sh.turn(Lane::Read, None)?;
        let mut input = lock(&sh.input);
        sh.read_message(&mut input)
    }

    /// Sends one message as one frame, once its bytes are written; false when ignored
    /// (closing or closed) or when the write failed, which closes with 1006.
    pub fn send(&self, m: &WsMessage) -> bool {
        let sh = self.shared();
        let (op, bytes) = match m {
            WsMessage::Text(s) => (OP_TEXT, s.as_bytes()),
            WsMessage::Binary(b) => (OP_BINARY, b.as_slice()),
        };
        if sh.phase() != Phase::Open {
            return false;
        }
        sh.write_frame(op, bytes).unwrap_or_else(|_| {
            sh.abnormal();
            false
        })
    }

    /// Starts the closing handshake (code 1000 or 3000-4999; reason up to 123 UTF-8 bytes; a
    /// reason without a code sends 1000); a thread `ws-close` reads on until the server's close
    /// frame, or `close_timeout` (then 1006). Once closing, it does nothing.
    pub fn close(&self, code: Option<u16>, reason: &str) -> Result<(), WebSocketError> {
        if let Some(c) = code
            && !sendable(c)
        {
            let e = format!("websocketOver: close code {c} is not 1000 or 3000-4999");
            return Err(type_error(e));
        }
        if reason.len() > 123 {
            return Err(type_error("websocketOver: close reason over 123 bytes"));
        }
        let code = code.or((!reason.is_empty()).then_some(1000));
        self.shared().start_close(code, reason);
        Ok(())
    }

    /// How the connection ended, once it has; the server's close is read by `recv` or by
    /// `close`'s thread.
    pub fn closed(&self) -> WebSocketClose {
        let sh = self.shared();
        let mut st = sh.state();
        loop {
            if let Some(end) = &st.end {
                return end.clone();
            }
            st = sh.changed.wait(st).unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// `closed`, waiting at most `d`.
    pub fn closed_timeout(&self, d: Duration) -> Option<WebSocketClose> {
        let Some(deadline) = Instant::now().checked_add(d) else {
            return Some(self.closed());
        };
        let sh = self.shared();
        let mut st = sh.state();
        loop {
            if let Some(end) = &st.end {
                return Some(end.clone());
            }
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return None;
            }
            let waited = sh.changed.wait_timeout(st, left);
            st = waited.unwrap_or_else(PoisonError::into_inner).0;
        }
    }
}

impl fmt::Debug for GuestWebSocket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sh = self.shared();
        f.debug_struct("GuestWebSocket")
            .field("protocol", &sh.protocol)
            .field("phase", &sh.phase())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use std::net::Shutdown;
    use std::os::unix::net::UnixStream;
    use std::sync::mpsc;
    use std::sync::{Mutex, MutexGuard, PoisonError};
    use std::thread::{self, JoinHandle};
    use std::time::Instant;

    use tungstenite::handshake::derive_accept_key;

    use super::*;
    use crate::api::{Command, Machine, Process};
    use crate::console::{Control, Exit};
    use crate::machine::Options;
    use crate::machine::tests::{Sink, lookup};
    use crate::testdir::TempDir;
    use crate::tty::End;
    use crate::vsock::Vsock;

    const WAIT: Duration = Duration::from_secs(10);
    const MS: Duration = Duration::from_millis(1);

    fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
        m.lock().unwrap_or_else(PoisonError::into_inner)
    }

    struct Request {
        line: String,
        headers: Vec<(String, String)>,
    }

    impl Request {
        /// Every value of the header `name`.
        fn all(&self, name: &str) -> Vec<&str> {
            let named = self.headers.iter().filter(|(n, _)| n == name);
            named.map(|(_, v)| v.as_str()).collect()
        }

        fn get(&self, name: &str) -> &str {
            match self.all(name)[..] {
                [v] => v,
                ref other => panic!("{name}: {other:?}"),
            }
        }
    }

    #[derive(Debug)]
    struct Frame {
        fin: bool,
        op: u8,
        payload: Vec<u8>,
    }

    /// The server's side of one connection, read on demand (Node's test `Peer`).
    struct Peer {
        s: UnixStream,
        buf: Vec<u8>,
    }

    impl Peer {
        fn new(s: UnixStream) -> Peer {
            s.set_read_timeout(Some(WAIT)).unwrap();
            Peer { s, buf: Vec::new() }
        }

        /// Reads until `n` bytes are buffered; false at the end (or a read timeout).
        fn need(&mut self, n: usize) -> bool {
            let mut tmp = vec![0u8; 65_536];
            while self.buf.len() < n {
                match self.s.read(&mut tmp) {
                    Ok(0) | Err(_) => return false,
                    Ok(k) => self.buf.extend_from_slice(&tmp[..k]),
                }
            }
            true
        }

        fn head(&mut self) -> Request {
            loop {
                if let Some(i) = self.buf.windows(4).position(|w| w == b"\r\n\r\n") {
                    let text = String::from_utf8(self.buf[..i].to_vec()).unwrap();
                    self.buf.drain(..i + 4);
                    let mut lines = text.split("\r\n");
                    let line = lines.next().unwrap().to_string();
                    let headers = lines
                        .map(|l| {
                            let (n, v) = l.split_once(':').unwrap();
                            (n.to_ascii_lowercase(), v.trim().to_string())
                        })
                        .collect();
                    return Request { line, headers };
                }
                assert!(self.need(self.buf.len() + 1), "EOF in the head");
            }
        }

        fn write(&mut self, b: &[u8]) {
            self.s.write_all(b).unwrap();
        }

        /// Answers the handshake.
        fn accept(&mut self, req: &Request, extra: &str) {
            let a = derive_accept_key(req.get("sec-websocket-key").as_bytes());
            let head = format!(
                "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {a}\r\n{extra}\r\n"
            );
            self.write(head.as_bytes());
        }

        /// The next client frame, unmasked, or None at the end; asserts it is masked.
        fn frame(&mut self) -> Option<Frame> {
            if !self.need(2) {
                return None;
            }
            let (b0, b1) = (self.buf[0], self.buf[1]);
            assert!(b1 & 0x80 != 0, "client frames are masked");
            let (mut len, mut off) = (usize::from(b1 & 127), 2);
            if len == 126 {
                assert!(self.need(4));
                len = usize::from(u16::from_be_bytes([self.buf[2], self.buf[3]]));
                off = 4;
            } else if len == 127 {
                assert!(self.need(10));
                len = u64::from_be_bytes(self.buf[2..10].try_into().unwrap()) as usize;
                off = 10;
            }
            if !self.need(off + 4 + len) {
                return None;
            }
            let mask: [u8; 4] = self.buf[off..off + 4].try_into().unwrap();
            let body = &self.buf[off + 4..off + 4 + len];
            let payload = body.iter().enumerate().map(|(i, b)| b ^ mask[i & 3]);
            let f = Frame {
                fin: b0 & 0x80 != 0,
                op: b0 & 15,
                payload: payload.collect(),
            };
            self.buf.drain(..off + 4 + len);
            Some(f)
        }

        /// A server frame, unmasked unless asked.
        fn send_with(&mut self, op: u8, p: &[u8], fin: bool, mask: bool, rsv: u8) {
            let n = p.len();
            let mut h = vec![u8::from(fin) << 7 | rsv | op];
            match n {
                0..=125 => h.push(n as u8),
                126..=65_535 => {
                    h.push(126);
                    h.extend_from_slice(&(n as u16).to_be_bytes());
                }
                _ => {
                    h.push(127);
                    h.extend_from_slice(&(n as u64).to_be_bytes());
                }
            }
            if mask {
                h[1] |= 0x80;
                h.extend_from_slice(&[0; 4]);
            }
            h.extend_from_slice(p);
            self.write(&h);
        }

        fn send(&mut self, op: u8, p: &[u8]) {
            self.send_with(op, p, true, false, 0);
        }

        fn close(&mut self, code: u16, reason: &str) {
            let mut p = code.to_be_bytes().to_vec();
            p.extend_from_slice(reason.as_bytes());
            self.send(8, &p);
        }

        /// The client ended the connection with nothing more sent.
        fn ended(&mut self) -> bool {
            let n = self.buf.len();
            n == 0 && !self.need(1)
        }
    }

    /// One connection whose server side `serve` plays on a thread; `open` dials it.
    struct Rig {
        client: Mutex<Option<UnixStream>>,
        ports: Mutex<Vec<u16>>,
        server: Option<JoinHandle<()>>,
    }

    fn rig(serve: impl FnOnce(&mut Peer) + Send + 'static) -> Rig {
        let (client, server) = UnixStream::pair().unwrap();
        let t = thread::spawn(move || serve(&mut Peer::new(server)));
        Rig {
            client: Mutex::new(Some(client)),
            ports: Mutex::new(Vec::new()),
            server: Some(t),
        }
    }

    impl Rig {
        fn open(
            &self,
            url: &str,
            opts: &WebSocketOptions,
        ) -> Result<GuestWebSocket, WebSocketError> {
            let connect = |port, _: &ConnectOptions| {
                lock(&self.ports).push(port);
                Ok(lock(&self.client).take().expect("one connect"))
            };
            websocket_over(connect, url, opts)
        }

        /// Waits for the server's script; a failure there fails the test.
        fn done(mut self) {
            let t = self.server.take().unwrap();
            t.join().expect("the server's script");
        }
    }

    fn default() -> WebSocketOptions {
        WebSocketOptions::default()
    }

    fn text(s: &str) -> WsMessage {
        WsMessage::Text(s.into())
    }

    fn ended(code: u16, reason: &str, was_clean: bool) -> WebSocketClose {
        WebSocketClose {
            code,
            reason: reason.into(),
            was_clean,
        }
    }

    fn abnormal() -> WebSocketClose {
        ended(1006, "", false)
    }

    fn type_error(message: &str) -> WebSocketError {
        WebSocketError {
            code: WebSocketCode::Type,
            message: message.into(),
        }
    }

    /// `recv` within `WAIT`, else the test fails.
    fn recv(ws: &GuestWebSocket) -> Option<WsMessage> {
        let (tx, rx) = mpsc::channel();
        let ws = ws.clone();
        thread::spawn(move || tx.send(ws.recv()));
        rx.recv_timeout(WAIT).expect("a message within the wait")
    }

    #[test]
    fn handshake_headers_text_and_binary_both_ways_fragments_with_a_ping_between() {
        let (tx, rx) = mpsc::channel();
        let r = rig(move |p| {
            let req = p.head();
            p.accept(&req, "Sec-WebSocket-Protocol: b\r\n");
            tx.send(req).unwrap();
            let f1 = p.frame().unwrap();
            assert_eq!((f1.fin, f1.op, f1.payload), (true, 1, "héllo".into()));
            let f2 = p.frame().unwrap();
            assert_eq!((f2.op, f2.payload), (2, vec![1, 2, 3]));
            p.send_with(1, b"frag", false, false, 0);
            p.send(9, b"pp");
            p.send(0, "mented ✓".as_bytes());
            let pong = p.frame().unwrap();
            assert_eq!((pong.op, pong.payload), (10, b"pp".to_vec()));
            p.send(2, &[9, 8]);
            let big = p.frame().unwrap();
            assert_eq!(big.payload.len(), 200_000);
            p.send(2, &big.payload);
            p.close(1000, "done");
            let echo = p.frame().unwrap();
            assert_eq!((echo.op, echo.payload), (8, vec![3, 232]));
            assert!(p.ended());
        });
        let header = |n: &str, v: &str| (n.to_string(), v.to_string());
        let opts = WebSocketOptions {
            protocols: vec!["a".into(), "b".into()],
            headers: vec![
                header("origin", "http://localhost:5173"),
                header("upgrade", "nope"),
                header("Sec-WebSocket-Key", "nope"),
            ],
            ..default()
        };
        let ws = r.open("ws://localhost:5173/path?token=x#frag", &opts);
        let ws = ws.expect("the handshake");
        assert_eq!(*lock(&r.ports), [5173]);
        let req = rx.recv_timeout(WAIT).unwrap();
        assert_eq!(req.line, "GET /path?token=x HTTP/1.1");
        assert_eq!(req.get("host"), "localhost:5173");
        assert_eq!(req.get("upgrade"), "websocket");
        assert_eq!(req.get("connection"), "Upgrade");
        assert_eq!(req.get("sec-websocket-version"), "13");
        assert_eq!(req.get("sec-websocket-protocol"), "a, b");
        assert_eq!(req.get("origin"), "http://localhost:5173");
        assert_ne!(req.get("sec-websocket-key"), "nope");
        assert_eq!(ws.protocol(), "b");
        assert!(ws.send(&text("héllo")));
        assert!(ws.send(&WsMessage::Binary(vec![1, 2, 3])));
        assert_eq!(recv(&ws), Some(text("fragmented ✓")));
        assert_eq!(recv(&ws), Some(WsMessage::Binary(vec![9, 8])));
        let big: Vec<u8> = (0..200_000).map(|i| i as u8).collect();
        assert!(ws.send(&WsMessage::Binary(big.clone())));
        assert!(
            recv(&ws) == Some(WsMessage::Binary(big)),
            "the echo differs"
        );
        assert_eq!(recv(&ws), None, "the close ends the messages");
        assert_eq!(ws.closed(), ended(1000, "done", true));
        r.done();
    }

    #[test]
    fn close_from_the_client_is_clean() {
        let r = rig(|p| {
            let req = p.head();
            p.accept(&req, "");
            p.send(1, b"dropped after close");
            let f = p.frame().unwrap();
            assert_eq!((f.op, f.payload), (8, b"\x03\xe8bye".to_vec()));
            p.close(1000, "bye");
            assert!(p.ended(), "nothing after the close frame");
        });
        let ws = r.open("ws://localhost/", &default()).unwrap();
        assert_eq!(ws.close(Some(1000), "bye"), Ok(()));
        assert!(!ws.send(&text("ignored")));
        assert_eq!(ws.closed(), ended(1000, "bye", true));
        assert_eq!(recv(&ws), None);
        r.done();
    }

    #[test]
    fn close_with_no_answer_is_1006_after_the_timeout() {
        let r = rig(|p| {
            let req = p.head();
            p.accept(&req, "");
            let f = p.frame().unwrap();
            assert_eq!((f.op, f.payload), (8, Vec::new()));
            assert!(p.ended());
        });
        let opts = WebSocketOptions {
            close_timeout: 100 * MS,
            ..default()
        };
        let ws = r.open("ws://localhost/", &opts).unwrap();
        let t = Instant::now();
        ws.close(None, "").unwrap();
        assert_eq!(ws.closed_timeout(WAIT), Some(abnormal()));
        let took = t.elapsed();
        assert!(took >= 100 * MS && took < 5 * WAIT / 10, "{took:?}");
        r.done();
    }

    #[test]
    fn eof_without_a_close_frame_is_1006() {
        let r = rig(|p| {
            let req = p.head();
            p.accept(&req, "");
            p.send(1, b"last");
            p.s.shutdown(Shutdown::Both).unwrap();
        });
        let ws = r.open("ws://localhost/", &default()).unwrap();
        assert_eq!(recv(&ws), Some(text("last")));
        assert_eq!(recv(&ws), None);
        assert_eq!(ws.closed(), abnormal());
        r.done();
    }

    fn never(_: u16, _: &ConnectOptions) -> Result<UnixStream, SessionError> {
        panic!("connect is not reached")
    }

    #[test]
    fn bad_arguments_have_nodes_texts() {
        let refused = |url: &str, opts: &WebSocketOptions| {
            websocket_over(never, url, opts).expect_err("refused")
        };
        let only = "websocketOver: only ws: and http: URLs are supported, not wss:";
        assert_eq!(refused("wss://localhost/", &default()), type_error(only));
        let protocols = |p: &[&str]| WebSocketOptions {
            protocols: p.iter().map(|s| s.to_string()).collect(),
            ..default()
        };
        let e = refused("ws://localhost/", &protocols(&["a b"]));
        assert_eq!(e, type_error("websocketOver: invalid subprotocol \"a b\""));
        let e = refused("ws://localhost/", &protocols(&["a", "a"]));
        assert_eq!(
            e,
            type_error("websocketOver: a subprotocol is offered twice")
        );
        let token = CancelToken::new();
        token.cancel();
        let cancelled = WebSocketOptions {
            cancel: Some(token),
            ..default()
        };
        let e = refused("ws://localhost/", &cancelled);
        assert_eq!(e.code, WebSocketCode::Aborted, "{e:?}");

        // close's arguments, on an open connection.
        let r = rig(|p| {
            let req = p.head();
            p.accept(&req, "");
            let f = p.frame().unwrap();
            assert_eq!((f.op, f.payload), (8, Vec::new()));
            p.close(1000, "");
            assert!(p.ended());
        });
        let ws = r.open("ws://localhost/", &default()).unwrap();
        let code = "websocketOver: close code 1001 is not 1000 or 3000-4999";
        assert_eq!(ws.close(Some(1001), ""), Err(type_error(code)));
        let long = "x".repeat(124);
        let over = "websocketOver: close reason over 123 bytes";
        assert_eq!(ws.close(Some(1000), &long), Err(type_error(over)));
        ws.close(None, "").unwrap();
        assert_eq!(ws.closed(), ended(1000, "", true));
        r.done();

        // Handshakes refused: the status, Node's text, and the connection dropped.
        let switching = |k: &str, extra: &str| {
            let a = derive_accept_key(k.as_bytes());
            format!(
                "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: {a}\r\n{extra}\r\n"
            )
        };
        type Answer = Box<dyn Fn(&str) -> String + Send + Sync>;
        let cases: Vec<(Answer, u16, &str)> = vec![
            (
                Box::new(|_| "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n".into()),
                404,
                "websocketOver: the server answered 404 Not Found instead of switching to WebSocket",
            ),
            (
                Box::new(|_| "HTTP/1.1 404\r\n\r\n".into()),
                404,
                "websocketOver: the server answered 404 instead of switching to WebSocket",
            ),
            (
                Box::new(|_| {
                    "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: AAAA\r\n\r\n".into()
                }),
                101,
                "websocketOver: wrong Sec-WebSocket-Accept",
            ),
            (
                Box::new(move |k| switching(k, "Sec-WebSocket-Extensions: permessage-deflate\r\n")),
                101,
                "websocketOver: the server picked an extension that was not offered",
            ),
            (
                Box::new(move |k| switching(k, "Sec-WebSocket-Protocol: zz\r\n")),
                101,
                "websocketOver: the server picked a subprotocol that was not offered (zz)",
            ),
        ];
        for (answer, status, message) in cases {
            let r = rig(move |p| {
                let req = p.head();
                p.write(answer(req.get("sec-websocket-key")).as_bytes());
                assert!(p.ended(), "the connection is dropped");
            });
            let e = r
                .open("ws://localhost/", &protocols(&["a"]))
                .expect_err("refused");
            let want = WebSocketError {
                code: WebSocketCode::Handshake { status },
                message: message.into(),
            };
            assert_eq!(e, want);
            r.done();
        }
    }

    #[test]
    fn dropping_the_last_clone_closes() {
        let r = rig(|p| {
            let req = p.head();
            p.accept(&req, "");
            let f = p.frame().unwrap();
            assert_eq!((f.op, f.payload), (1, b"still open".to_vec()));
            let f = p.frame().unwrap();
            assert_eq!((f.op, f.payload), (8, Vec::new()));
            p.close(1000, "");
            assert!(p.ended());
        });
        let ws = r.open("ws://localhost/", &default()).unwrap();
        let other = ws.clone();
        drop(ws);
        assert!(other.send(&text("still open")));
        drop(other);
        r.done();
    }

    #[test]
    fn send_while_another_thread_receives() {
        let r = rig(|p| {
            let req = p.head();
            p.accept(&req, "");
            let (mut texts, mut pong) = (0, None);
            while texts < 100 || pong.is_none() {
                let f = p.frame().expect("a frame");
                match f.op {
                    1 => {
                        p.send(1, &f.payload);
                        texts += 1;
                        if texts == 50 {
                            p.send(9, b"p50");
                        }
                    }
                    10 => pong = Some(f.payload),
                    op => panic!("opcode {op}"),
                }
            }
            assert_eq!(pong.unwrap(), b"p50");
            let f = p.frame().unwrap();
            assert_eq!((f.op, f.payload), (8, vec![3, 232]));
            p.close(1000, "");
            assert!(p.ended());
        });
        let ws = r.open("ws://localhost/", &default()).unwrap();
        let reader = {
            let ws = ws.clone();
            thread::spawn(move || (0..100).map(|_| ws.recv()).collect::<Vec<_>>())
        };
        // The reader waits in recv while this thread sends.
        thread::sleep(20 * MS);
        for i in 0..100 {
            assert!(ws.send(&text(&format!("m{i}"))));
        }
        let want: Vec<_> = (0..100).map(|i| Some(text(&format!("m{i}")))).collect();
        assert_eq!(reader.join().unwrap(), want);
        ws.close(Some(1000), "").unwrap();
        assert_eq!(ws.closed_timeout(WAIT), Some(ended(1000, "", true)));
        r.done();
    }

    #[test]
    fn close_ends_a_blocked_recv() {
        // The server answers: the blocked recv reads its close frame.
        let r = rig(|p| {
            let req = p.head();
            p.accept(&req, "");
            let f = p.frame().unwrap();
            assert_eq!(f.op, 8);
            p.close(1000, "bye");
            assert!(p.ended());
        });
        let ws = r.open("ws://localhost/", &default()).unwrap();
        let reader = {
            let ws = ws.clone();
            thread::spawn(move || ws.recv())
        };
        thread::sleep(50 * MS);
        ws.close(Some(1000), "bye").unwrap();
        assert_eq!(reader.join().unwrap(), None);
        assert_eq!(ws.closed_timeout(WAIT), Some(ended(1000, "bye", true)));
        r.done();

        // The server is silent: the timeout drops the connection under the blocked recv.
        let r = rig(|p| {
            let req = p.head();
            p.accept(&req, "");
            assert_eq!(p.frame().unwrap().op, 8);
            assert!(p.ended());
        });
        let opts = WebSocketOptions {
            close_timeout: 200 * MS,
            ..default()
        };
        let ws = r.open("ws://localhost/", &opts).unwrap();
        let reader = {
            let ws = ws.clone();
            thread::spawn(move || ws.recv())
        };
        thread::sleep(50 * MS);
        let t = Instant::now();
        ws.close(None, "").unwrap();
        assert_eq!(reader.join().unwrap(), None);
        assert!(t.elapsed() < 5 * WAIT / 10, "{:?}", t.elapsed());
        assert_eq!(ws.closed_timeout(WAIT), Some(abnormal()));
        r.done();
    }

    #[test]
    fn server_protocol_errors_close_with_nodes_codes() {
        type Play = Box<dyn Fn(&mut Peer) + Send + Sync>;
        let cases: Vec<(Play, u16, &str)> = vec![
            (
                Box::new(|p| p.send_with(1, b"x", true, true, 0)),
                1002,
                "a masked frame from the server",
            ),
            (
                Box::new(|p| p.send_with(1, b"x", true, false, 0x40)),
                1002,
                "reserved bits set",
            ),
            (
                Box::new(|p| p.send(1, &[0xff, 0xfe])),
                1007,
                "a text message that is not UTF-8",
            ),
            (
                Box::new(|p| p.send(2, &[0; 2000])),
                1009,
                "message too large",
            ),
            (
                Box::new(|p| p.send(0, b"x")),
                1002,
                "a continuation frame with no message",
            ),
            (Box::new(|p| p.send(3, b"x")), 1002, "unknown opcode 3"),
        ];
        for (play, code, reason) in cases {
            let r = rig(move |p| {
                let req = p.head();
                p.accept(&req, "");
                play(p);
                let f = p.frame().expect("a close frame");
                let mut want = code.to_be_bytes().to_vec();
                want.extend_from_slice(reason.as_bytes());
                assert_eq!((f.op, f.payload), (8, want));
                assert!(p.ended());
            });
            let opts = WebSocketOptions {
                max_message: 1000,
                ..default()
            };
            let ws = r.open("ws://localhost/", &opts).unwrap();
            assert_eq!(recv(&ws), None, "{reason}");
            assert_eq!(ws.closed(), abnormal(), "{reason}");
            r.done();
        }
    }

    /// A machine on `UNKERNEL_TEST_KERNEL` with the guest channel, once kwtty answers, with
    /// `ws-echo` from `UNKERNEL_TEST_GUEST_BIN` listening on 8765; None, with the skip line.
    fn echo_machine(jit_budget: Option<u32>) -> Option<Echo> {
        let (Some(k), Some(bin)) = (
            std::env::var_os("UNKERNEL_TEST_KERNEL"),
            std::env::var_os("UNKERNEL_TEST_GUEST_BIN"),
        ) else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL and UNKERNEL_TEST_GUEST_BIN");
            return None;
        };
        let echo = std::fs::read(std::path::Path::new(&bin).join("ws-echo")).expect("ws-echo");
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            vsock: Some(Vsock::closed()),
            jit_budget,
            ..Options::default()
        };
        let (control, sink) = (Control::new(), Sink::default());
        let (out, log) = (Box::new(sink.clone()), Box::new(sink.clone()));
        let m = Machine::start_in(opts.clone(), lookup(&opts), control.clone(), out, log);
        let m = m.expect("the machine starts");
        let sh = |script: &str| Command::new("sh").args(["-c", script]);
        let up = m.exec(&Command::new("true").open_timeout(60 * WAIT / 10));
        assert_eq!(up.map(|o| o.status), Ok(End::Exited(0)), "kwtty answers");
        let put = sh("cat > /tmp/ws-echo && chmod +x /tmp/ws-echo").stdin(echo);
        assert_eq!(m.exec(&put).map(|o| o.status), Ok(End::Exited(0)));
        let run = Command::new("/tmp/ws-echo")
            .arg("8765")
            .discard_stdout()
            .discard_stderr();
        let server = m.spawn(&run).expect("ws-echo starts");
        Some(Echo {
            m,
            control,
            sink,
            _server: server,
            _dir: dir,
        })
    }

    struct Echo {
        m: Machine,
        control: Arc<Control>,
        sink: Sink,
        _server: Process,
        _dir: TempDir,
    }

    /// `Machine::websocket` to `url`, retried while the guest's server does not listen yet.
    fn dial(
        m: &Machine,
        url: &str,
        opts: &WebSocketOptions,
    ) -> Result<GuestWebSocket, WebSocketError> {
        for _ in 0..100 {
            match m.websocket(url, opts) {
                Err(e) if e.code == WebSocketCode::Session(SessionCode::Econnrefused) => {
                    thread::sleep(100 * MS)
                }
                other => return other,
            }
        }
        panic!("{url}: nothing listens")
    }

    fn test_stop() -> Exit {
        Exit {
            code: 124,
            reason: "test".into(),
        }
    }

    #[test]
    fn echoes_through_a_guest_websocket_server() {
        let Some(Echo { m, _server, .. }) = echo_machine(None) else {
            return;
        };
        let chat = WebSocketOptions {
            protocols: vec!["chat".into()],
            ..default()
        };
        let ws = dial(&m, "ws://localhost:8765/echo", &chat).expect("the handshake");
        assert_eq!(ws.protocol(), "chat");
        assert!(ws.send(&text("hello")));
        assert_eq!(recv(&ws), Some(text("hello")));
        let bytes: Vec<u8> = (0..=255).collect();
        assert!(ws.send(&WsMessage::Binary(bytes.clone())));
        assert_eq!(recv(&ws), Some(WsMessage::Binary(bytes)));
        let big = "x".repeat(70_000);
        assert!(ws.send(&text(&big)));
        assert!(recv(&ws) == Some(text(&big)), "the 70,000 bytes differ");
        assert!(ws.send(&text("ping-me")));
        assert_eq!(recv(&ws), Some(text("pong-ok")));
        ws.close(Some(1000), "bye").unwrap();
        assert_eq!(ws.closed_timeout(WAIT), Some(ended(1000, "bye", true)));

        // The base has no httpd applet: an nc script answers 404, as Node's row does.
        let script = "#!/bin/sh\nwhile read -r l; do [ \"$l\" = \"$(printf '\\r')\" ] && break; done\nprintf 'HTTP/1.1 404 Not Found\\r\\nContent-Length: 0\\r\\nConnection: close\\r\\n\\r\\n'\n";
        let put = Command::new("sh")
            .args(["-c", "cat > /tmp/h404.sh && chmod +x /tmp/h404.sh"])
            .stdin(script);
        assert_eq!(m.exec(&put).map(|o| o.status), Ok(End::Exited(0)));
        let nc = Command::new("nc")
            .args(["-lk", "-s", "127.0.0.1", "-p", "8080", "-e", "/tmp/h404.sh"])
            .discard_stdout()
            .discard_stderr();
        let _nc = m.spawn(&nc).expect("nc starts");
        let e = dial(&m, "ws://localhost:8080/echo", &default()).expect_err("a 404");
        let want = WebSocketError {
            code: WebSocketCode::Handshake { status: 404 },
            message:
                "websocketOver: the server answered 404 Not Found instead of switching to WebSocket"
                    .into(),
        };
        assert_eq!(e, want);
        assert_eq!(m.stop(test_stop()), test_stop());
    }

    #[test]
    fn a_websocket_survives_a_jit_reset() {
        let Some(Echo {
            m,
            control,
            sink,
            _server,
            ..
        }) = echo_machine(Some(16))
        else {
            return;
        };
        let resets = || sink.text().matches("[host] jit reset: ").count();
        let ws = dial(&m, "ws://localhost:8765/echo", &default()).expect("the handshake");
        let (before, mut forced) = (resets(), false);
        for i in 0..200 {
            let msg = text(&format!("message {i} {}", "y".repeat(i * 37)));
            assert!(ws.send(&msg), "{i}");
            assert!(
                recv(&ws) == Some(msg),
                "{i}: the echo differs\n{}",
                sink.text()
            );
            // The budget may have reset only at the boot: then a reset is forced halfway.
            if i == 100 && resets() == before {
                forced = true;
                control.force_jit_reset();
                let t = Instant::now();
                while resets() == before {
                    assert!(t.elapsed() < 6 * WAIT, "no reset: {}", sink.text());
                    thread::sleep(10 * MS);
                }
            }
        }
        assert!(resets() > before, "{}", sink.text());
        let n = resets() - before;
        eprintln!("{n} resets while the websocket was open (one forced: {forced})");
        ws.close(Some(1000), "").unwrap();
        assert_eq!(ws.closed_timeout(WAIT), Some(ended(1000, "", true)));
        assert_eq!(m.stop(test_stop()), test_stop());
    }
}
