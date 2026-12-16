// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! `fetch` over a stream to a guest TCP port (Node's `fetchOver`, js/core/http.ts): one
//! HTTP/1.1 request per connection, the response body read only as the caller reads it.

use std::fmt;
use std::io::{self, Read, Write};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread;

use crate::api::{Bell, CancelHook, ConnectOptions, GuestStream};
use crate::stream::{PipeEnd, Read as Pipe};
use crate::tty::{SessionCode, SessionError};

/// The largest status line plus header block accepted, interim responses included.
pub const HTTP_MAX_HEADER_BYTES: usize = 65_536;

const MAX_CHUNK_LINE: usize = 4096;
const READ_CHUNK: usize = 16_384;
const NO_BODY_STATUS: [u16; 3] = [204, 205, 304];
/// Request headers `fetch_over` sets itself, or that would break its framing.
const SKIP_REQUEST: [&str; 8] = [
    "connection",
    "keep-alive",
    "proxy-connection",
    "transfer-encoding",
    "content-length",
    "upgrade",
    "te",
    "trailer",
];
/// Hop-by-hop response headers that do not belong on a response.
const SKIP_RESPONSE: [&str; 6] = [
    "connection",
    "keep-alive",
    "proxy-connection",
    "transfer-encoding",
    "trailer",
    "upgrade",
];
const TRUNCATED: &str = "fetchOver: the connection closed before the end of the response body";
const ABORTED: &str = "fetchOver: the request was aborted";

/// Why a fetch or a read of its body failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FetchCode {
    /// Node's TypeError: a bad request, or a response that is not HTTP/1.
    Type,
    Aborted,
    /// `connect` failed with this code.
    Session(SessionCode),
    /// The connection failed with this kind.
    Io(io::ErrorKind),
    /// `FetchResponse::bytes` met more than its cap.
    Enobufs,
}

/// A fetch's failure; `Display` is the message.
#[derive(Clone, Debug, PartialEq)]
pub struct FetchError {
    pub code: FetchCode,
    pub message: String,
}

impl FetchError {
    fn new(code: FetchCode, message: impl Into<String>) -> FetchError {
        FetchError {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for FetchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for FetchError {}

fn type_error(message: impl Into<String>) -> FetchError {
    FetchError::new(FetchCode::Type, message)
}

fn malformed(what: &str) -> FetchError {
    type_error(format!("fetchOver: malformed response: {what}"))
}

fn aborted() -> FetchError {
    FetchError::new(FetchCode::Aborted, ABORTED)
}

/// The `io::Error` of a failed body read; its source is the `FetchError`.
fn to_io(e: FetchError) -> io::Error {
    let kind = match e.code {
        FetchCode::Type if e.message == TRUNCATED => io::ErrorKind::UnexpectedEof,
        FetchCode::Type => io::ErrorKind::InvalidData,
        FetchCode::Aborted => io::ErrorKind::ConnectionAborted,
        FetchCode::Io(kind) => kind,
        FetchCode::Session(_) | FetchCode::Enobufs => io::ErrorKind::Other,
    };
    io::Error::new(kind, e)
}

fn from_io(e: io::Error) -> FetchError {
    match e.get_ref().and_then(|i| i.downcast_ref::<FetchError>()) {
        Some(fe) => fe.clone(),
        None => FetchError::new(FetchCode::Io(e.kind()), e.to_string()),
    }
}

/// A request body.
pub enum FetchBody {
    /// Sent with `Content-Length`.
    Bytes(Vec<u8>),
    /// Sent chunked by a thread `fetch-body`; taken by the first fetch that uses it.
    Reader(Mutex<Option<Box<dyn Read + Send>>>),
}

impl FetchBody {
    pub fn bytes(b: impl Into<Vec<u8>>) -> FetchBody {
        FetchBody::Bytes(b.into())
    }

    pub fn reader(r: impl Read + Send + 'static) -> FetchBody {
        FetchBody::Reader(Mutex::new(Some(Box::new(r))))
    }
}

/// What to fetch: Node's `fetchOver(connect, input, init)`.
pub struct FetchRequest {
    pub method: String,
    pub url: String,
    pub headers: Vec<(String, String)>,
    pub body: Option<FetchBody>,
    /// How the connection to the guest is made; its `cancel` also resets a connected fetch.
    pub connect: ConnectOptions,
}

impl FetchRequest {
    pub fn new(method: &str, url: &str) -> FetchRequest {
        FetchRequest {
            method: method.to_string(),
            url: url.to_string(),
            headers: Vec::new(),
            body: None,
            connect: ConnectOptions::default(),
        }
    }

    pub fn get(url: &str) -> FetchRequest {
        FetchRequest::new("GET", url)
    }

    pub fn header(mut self, name: &str, value: &str) -> FetchRequest {
        self.headers.push((name.to_string(), value.to_string()));
        self
    }

    pub fn body(mut self, body: FetchBody) -> FetchRequest {
        self.body = Some(body);
        self
    }
}

/// A response whose head is in; its body is read through `body()`.
pub struct FetchResponse {
    pub status: u16,
    pub status_text: String,
    /// Names in lowercase; repeated ones stay separate.
    pub headers: Vec<(String, String)>,
    body: ResponseBody,
    cap: Option<usize>,
}

impl FetchResponse {
    /// The header `name` (any case); repeated ones joined with ", " (`Headers.get`).
    pub fn header(&self, name: &str) -> Option<String> {
        let mut found = self
            .headers
            .iter()
            .filter(|(n, _)| n.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
            .peekable();
        found.peek()?;
        Some(found.collect::<Vec<_>>().join(", "))
    }

    pub fn body(&mut self) -> &mut ResponseBody {
        &mut self.body
    }

    pub fn into_body(self) -> ResponseBody {
        self.body
    }

    /// The whole body; ENOBUFS past the cap `Machine::fetch` sets.
    pub fn bytes(mut self) -> Result<Vec<u8>, FetchError> {
        let mut out = Vec::new();
        let mut buf = vec![0u8; 4 * READ_CHUNK];
        loop {
            // One byte past the cap is enough to know it was passed.
            let room = self
                .cap
                .map_or(buf.len(), |c| (c - out.len() + 1).min(buf.len()));
            let n = self.body.read(&mut buf[..room]).map_err(from_io)?;
            if n == 0 {
                return Ok(out);
            }
            if let Some(cap) = self.cap.filter(|c| out.len() + n > *c) {
                let message = format!("fetch: the response body is over {cap} bytes");
                let e = FetchError::new(FetchCode::Enobufs, message);
                self.body.fail(e.clone());
                return Err(e);
            }
            out.extend_from_slice(&buf[..n]);
        }
    }

    pub(crate) fn capped(mut self, cap: usize) -> FetchResponse {
        self.cap = Some(cap);
        self
    }
}

/// The first failure that ended a fetch from outside the reader (a cancel, a body that failed).
#[derive(Default)]
struct Cause(Mutex<Option<FetchError>>);

impl Cause {
    fn lock(&self) -> MutexGuard<'_, Option<FetchError>> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn set(&self, e: FetchError) {
        self.lock().get_or_insert(e);
    }

    fn get(&self) -> Option<FetchError> {
        self.lock().clone()
    }
}

/// The request's bytes that the caller's thread writes while it reads the response.
struct Upload {
    parts: Vec<Vec<u8>>,
    part: usize,
    at: usize,
}

/// The connection and its read buffer.
struct Conn {
    stream: GuestStream,
    buf: Vec<u8>,
    pos: usize,
    eof: bool,
    /// Bytes of lines read so far; the head's limit counts them.
    line_bytes: usize,
    upload: Option<Upload>,
    uploaded: Arc<AtomicBool>,
    cause: Arc<Cause>,
    bell: Arc<Bell>,
}

impl Conn {
    fn buffered(&self) -> usize {
        self.buf.len() - self.pos
    }

    fn append(&mut self, b: &[u8]) {
        self.buf.drain(..self.pos);
        self.pos = 0;
        self.buf.extend_from_slice(b);
    }

    /// Moves up to `limit` buffered bytes into `out`.
    fn take_into(&mut self, out: &mut [u8], limit: u64) -> usize {
        let n = out
            .len()
            .min(self.buffered())
            .min(limit.min(usize::MAX as u64) as usize);
        out[..n].copy_from_slice(&self.buf[self.pos..self.pos + n]);
        self.pos += n;
        n
    }

    /// Reads one more piece from the connection while the request goes on; false at its end.
    fn more(&mut self) -> Result<bool, FetchError> {
        if let Some(c) = self.cause.get() {
            return Err(c);
        }
        let got = if self.eof {
            Ok(false)
        } else if self.upload.is_some() {
            self.read_and_upload()
        } else {
            self.read_blocking()
        };
        // A cancel or a failed body that came while the read waited.
        if let Some(c) = self.cause.get() {
            return Err(c);
        }
        got
    }

    fn read_blocking(&mut self) -> Result<bool, FetchError> {
        let mut tmp = [0u8; READ_CHUNK];
        match (&self.stream).read(&mut tmp) {
            Ok(0) => {
                self.eof = true;
                Ok(false)
            }
            Ok(n) => {
                self.append(&tmp[..n]);
                Ok(true)
            }
            Err(e) => Err(from_io(e)),
        }
    }

    /// Reads with the `try_` forms, writing what the pipe takes of the request in between, so
    /// a response that comes before the upload ends is read.
    fn read_and_upload(&mut self) -> Result<bool, FetchError> {
        loop {
            let mut progress = false;
            if let Some(up) = &mut self.upload {
                let part = &up.parts[up.part][up.at..];
                match self.stream.try_write(part) {
                    Ok(0) => {}
                    Ok(n) => {
                        progress = true;
                        up.at += n;
                        if up.at == up.parts[up.part].len() {
                            up.part += 1;
                            up.at = 0;
                        }
                        if up.part == up.parts.len() {
                            self.upload = None;
                            self.uploaded.store(true, SeqCst);
                        }
                    }
                    // The server closed early: the response says what happened.
                    Err(_) => self.upload = None,
                }
            }
            match self.stream.try_read(READ_CHUNK) {
                Pipe::Bytes(b) => {
                    self.append(&b);
                    return Ok(true);
                }
                Pipe::End(PipeEnd::Eof) => {
                    self.eof = true;
                    return Ok(false);
                }
                Pipe::End(PipeEnd::Failed(kind, msg)) => {
                    return Err(FetchError::new(FetchCode::Io(kind), msg));
                }
                Pipe::Empty => {}
            }
            if self.cause.get().is_some() {
                return Ok(false);
            }
            if !progress {
                self.bell.wait();
            }
        }
    }

    /// The reset of a connection that is not at an orderly end.
    fn reset(&self) {
        self.stream.reset();
    }

    /// The end of a finished response: the half-close in order once the request is all sent,
    /// else a reset.
    fn close(&self) {
        if self.uploaded.load(SeqCst) {
            // A half-close that cannot fail.
            let _ = self.stream.shutdown(std::net::Shutdown::Write);
        } else {
            self.reset();
        }
    }
}

/// A buffered connection that `read_head` reads lines from: a fetch's, or a WebSocket's
/// handshake (Node's `Input`, which ws.ts shares with http.ts).
pub(crate) trait LineSource {
    /// The bytes read and not taken yet.
    fn unread(&self) -> &[u8];
    /// Takes `n` unread bytes as line bytes.
    fn take_line(&mut self, n: usize);
    /// The line bytes taken so far; the head's limit counts them.
    fn line_bytes(&self) -> usize;
    /// Reads one more piece; false at the end of the stream.
    fn fill(&mut self) -> Result<bool, FetchError>;

    /// The next line without its LF or CRLF, None at the end of the stream; a line that does
    /// not fit in `max` bytes with its terminator is a TypeError.
    fn read_line(&mut self, max: usize) -> Result<Option<Vec<u8>>, FetchError> {
        let too_long = || {
            let n = HTTP_MAX_HEADER_BYTES;
            type_error(format!(
                "fetchOver: response header block over {n} bytes, or a line too long"
            ))
        };
        let mut from = 0;
        loop {
            let avail = self.unread();
            if let Some(i) = avail[from..].iter().position(|&b| b == b'\n') {
                let i = i + from;
                if i + 1 > max {
                    return Err(too_long());
                }
                let end = if i >= 1 && avail[i - 1] == b'\r' {
                    i - 1
                } else {
                    i
                };
                let line = avail[..end].to_vec();
                self.take_line(i + 1);
                return Ok(Some(line));
            }
            if avail.len() >= max {
                return Err(too_long());
            }
            from = avail.len();
            if !self.fill()? {
                return Ok(None);
            }
        }
    }
}

impl LineSource for Conn {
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
        self.more()
    }
}

pub(crate) struct Head {
    pub(crate) status: u16,
    pub(crate) status_text: String,
    /// Names in lowercase, values trimmed.
    pub(crate) headers: Vec<(String, String)>,
}

fn latin1(b: &[u8]) -> String {
    b.iter().map(|&c| c as char).collect()
}

/// JSON.stringify of the first 80 characters, as Node's messages show a bad line.
pub(crate) fn quoted(b: &[u8]) -> String {
    let mut s = String::from('"');
    for &c in b.iter().take(80) {
        match c {
            b'"' => s.push_str("\\\""),
            b'\\' => s.push_str("\\\\"),
            8 => s.push_str("\\b"),
            9 => s.push_str("\\t"),
            10 => s.push_str("\\n"),
            12 => s.push_str("\\f"),
            13 => s.push_str("\\r"),
            0..=31 => s.push_str(&format!("\\u{c:04x}")),
            _ => s.push(c as char),
        }
    }
    s.push('"');
    s
}

pub(crate) fn is_token(name: &[u8]) -> bool {
    !name.is_empty()
        && name
            .iter()
            .all(|&c| c.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&c))
}

/// The status line `HTTP/1.[01] NNN[ reason]` (status 100 to 999) as (status, reason bytes).
fn parse_status(line: &[u8]) -> Option<(u16, &[u8])> {
    let rest = line.strip_prefix(b"HTTP/1.")?;
    let (&minor, rest) = rest.split_first()?;
    if minor != b'0' && minor != b'1' {
        return None;
    }
    let rest = rest.strip_prefix(b" ")?;
    let digits = rest.get(..3)?;
    if !(b'1'..=b'9').contains(&digits[0]) || !digits[1..].iter().all(u8::is_ascii_digit) {
        return None;
    }
    let status = digits
        .iter()
        .fold(0u16, |n, d| n * 10 + u16::from(d - b'0'));
    let after = &rest[3..];
    if after.is_empty() {
        return Some((status, after));
    }
    let reason = after.strip_prefix(b" ")?;
    (!reason.contains(&b'\r')).then_some((status, reason))
}

/// One response head: the status line and the header lines.
pub(crate) fn read_head(conn: &mut impl LineSource) -> Result<Head, FetchError> {
    let left = |c: &dyn LineSource| HTTP_MAX_HEADER_BYTES.saturating_sub(c.line_bytes());
    let mut line = conn.read_line(left(conn))?;
    // Stray empty lines before a status line.
    while line.as_deref() == Some(b"") {
        line = conn.read_line(left(conn))?;
    }
    let Some(line) = line else {
        return Err(type_error(
            "fetchOver: the connection closed before a response",
        ));
    };
    let Some((status, reason)) = parse_status(&line) else {
        return Err(malformed(&format!("status line {}", quoted(&line))));
    };
    let printable = |c: &u8| matches!(c, b'\t' | 0x20..=0x7e | 0x80..=0xff);
    let status_text = if reason.iter().all(printable) {
        latin1(reason)
    } else {
        String::new()
    };
    let mut headers = Vec::new();
    loop {
        let Some(line) = conn.read_line(left(conn))? else {
            let e = "fetchOver: the connection closed inside the response headers";
            return Err(type_error(e));
        };
        if line.is_empty() {
            return Ok(Head {
                status,
                status_text,
                headers,
            });
        }
        let colon = line.iter().position(|&c| c == b':').unwrap_or(0);
        if colon == 0 || !is_token(&line[..colon]) {
            return Err(malformed(&format!("header line {}", quoted(&line))));
        }
        let name = latin1(&line[..colon]).to_ascii_lowercase();
        let value = latin1(&line[colon + 1..]);
        headers.push((name, value.trim_matches([' ', '\t']).to_string()));
    }
}

#[derive(Clone, Copy)]
enum Chunk {
    Size,
    Data(u64),
    Crlf,
    /// The trailer bytes read so far.
    Trailers(usize),
}

/// The response body's framing.
#[derive(Clone, Copy)]
enum Framing {
    Length(u64),
    Chunked(Chunk),
    Eof,
    Done,
}

fn framing(method: &str, status: u16, headers: &[(String, String)]) -> Result<Framing, FetchError> {
    if method == "HEAD" || NO_BODY_STATUS.contains(&status) {
        return Ok(Framing::Done);
    }
    fn of<'a>(headers: &'a [(String, String)], name: &'a str) -> impl Iterator<Item = &'a str> {
        headers
            .iter()
            .filter(move |(n, _)| n == name)
            .map(|(_, v)| v.as_str())
    }
    let te = of(headers, "transfer-encoding")
        .collect::<Vec<_>>()
        .join(",");
    if !te.is_empty() {
        let last = te
            .split(',')
            .map(|c| c.trim().to_ascii_lowercase())
            .rfind(|c| !c.is_empty());
        return Ok(match last.as_deref() {
            Some("chunked") => Framing::Chunked(Chunk::Size),
            _ => Framing::Eof,
        });
    }
    let cl: Vec<&str> = of(headers, "content-length")
        .flat_map(|v| v.split(','))
        .map(str::trim)
        .collect();
    let Some(first) = cl.first() else {
        return Ok(Framing::Eof);
    };
    let digits = |v: &&str| (1..=15).contains(&v.len()) && v.bytes().all(|c| c.is_ascii_digit());
    if !cl.iter().all(|v| digits(v) && v == first) {
        let all = quoted(cl.join(", ").as_bytes());
        return Err(malformed(&format!("Content-Length {all}")));
    }
    // At most 15 digits: it fits.
    Ok(match first.parse::<u64>() {
        Ok(0) | Err(_) => Framing::Done,
        Ok(n) => Framing::Length(n),
    })
}

/// A chunk-size line: 1 to 13 hex digits, spaces or tabs, an optional `;extension`.
fn parse_chunk_size(line: &[u8]) -> Option<u64> {
    let digits = line.iter().take_while(|c| c.is_ascii_hexdigit()).count();
    if digits == 0 || digits > 13 {
        return None;
    }
    let rest = &line[digits..];
    let skip = rest
        .iter()
        .take_while(|&&c| c == b' ' || c == b'\t')
        .count();
    let rest = &rest[skip..];
    if !rest.is_empty() && (rest[0] != b';' || rest.contains(&b'\r')) {
        return None;
    }
    u64::from_str_radix(std::str::from_utf8(&line[..digits]).ok()?, 16).ok()
}

/// A response's body: bytes come from the connection only as `read` asks for them.
pub struct ResponseBody {
    conn: Conn,
    framing: Framing,
    /// The cancel hook of the connect's token; dropped with the body.
    hook: Option<CancelHook>,
    failed: Option<FetchError>,
    finished: bool,
}

impl ResponseBody {
    /// Ends the response in order (or by reset when the request is not all sent).
    fn finish(&mut self) {
        if !self.finished {
            self.finished = true;
            self.framing = Framing::Done;
            self.hook = None;
            self.conn.close();
        }
    }

    /// Fails every later read with `e` and resets the connection.
    fn fail(&mut self, e: FetchError) {
        if !self.finished {
            self.finished = true;
            self.hook = None;
            self.conn.reset();
        }
        self.framing = Framing::Done;
        self.failed.get_or_insert(e);
    }

    fn truncated() -> FetchError {
        type_error(TRUNCATED)
    }

    fn pull(&mut self, out: &mut [u8]) -> Result<usize, FetchError> {
        loop {
            match self.framing {
                Framing::Done => return Ok(0),
                Framing::Eof => {
                    if self.conn.buffered() == 0 && !self.conn.more()? {
                        self.finish();
                        return Ok(0);
                    }
                    return Ok(self.conn.take_into(out, u64::MAX));
                }
                Framing::Length(left) => {
                    if self.conn.buffered() == 0 && !self.conn.more()? {
                        return Err(Self::truncated());
                    }
                    let n = self.conn.take_into(out, left);
                    self.framing = Framing::Length(left - n as u64);
                    if left == n as u64 {
                        self.finish();
                    }
                    return Ok(n);
                }
                Framing::Chunked(Chunk::Size) => {
                    let Some(line) = self.conn.read_line(MAX_CHUNK_LINE)? else {
                        return Err(Self::truncated());
                    };
                    let Some(size) = parse_chunk_size(&line) else {
                        return Err(malformed(&format!("chunk size line {}", quoted(&line))));
                    };
                    self.framing = Framing::Chunked(match size {
                        0 => Chunk::Trailers(0),
                        n => Chunk::Data(n),
                    });
                }
                Framing::Chunked(Chunk::Data(left)) => {
                    if self.conn.buffered() == 0 && !self.conn.more()? {
                        return Err(Self::truncated());
                    }
                    let n = self.conn.take_into(out, left);
                    let after = left - n as u64;
                    let next = if after == 0 {
                        Chunk::Crlf
                    } else {
                        Chunk::Data(after)
                    };
                    self.framing = Framing::Chunked(next);
                    return Ok(n);
                }
                Framing::Chunked(Chunk::Crlf) => {
                    self.expect_crlf()?;
                    self.framing = Framing::Chunked(Chunk::Size);
                }
                Framing::Chunked(Chunk::Trailers(seen)) => {
                    // Skipped up to the empty line (or the end, tolerated after the last chunk).
                    let room = HTTP_MAX_HEADER_BYTES.saturating_sub(seen);
                    match self.conn.read_line(room)? {
                        None => {
                            self.finish();
                            return Ok(0);
                        }
                        Some(l) if l.is_empty() => {
                            self.finish();
                            return Ok(0);
                        }
                        Some(l) => {
                            self.framing = Framing::Chunked(Chunk::Trailers(seen + l.len() + 2));
                        }
                    }
                }
            }
        }
    }

    /// The CRLF (or a bare LF) after a chunk's data.
    fn expect_crlf(&mut self) -> Result<(), FetchError> {
        let bad = || malformed("no CRLF after a chunk");
        while self.conn.buffered() < 1 {
            if !self.conn.more()? {
                return Err(Self::truncated());
            }
        }
        match self.conn.buf[self.conn.pos] {
            b'\n' => self.conn.pos += 1,
            b'\r' => {
                while self.conn.buffered() < 2 {
                    if !self.conn.more()? {
                        return Err(Self::truncated());
                    }
                }
                if self.conn.buf[self.conn.pos + 1] != b'\n' {
                    return Err(bad());
                }
                self.conn.pos += 2;
            }
            _ => return Err(bad()),
        }
        Ok(())
    }
}

impl Read for ResponseBody {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if let Some(e) = &self.failed {
            return Err(to_io(e.clone()));
        }
        if let Some(c) = self.conn.cause.get() {
            self.fail(c.clone());
            return Err(to_io(c));
        }
        if out.is_empty() {
            return Ok(0);
        }
        self.pull(out).map_err(|e| {
            self.fail(e.clone());
            to_io(e)
        })
    }
}

impl Drop for ResponseBody {
    /// A drop before the end resets the connection.
    fn drop(&mut self) {
        if !self.finished {
            self.conn.reset();
        }
    }
}

impl fmt::Debug for ResponseBody {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResponseBody")
            .field("finished", &self.finished)
            .finish_non_exhaustive()
    }
}

/// Where the request goes: the connection's port, the Host header, the request target.
pub(crate) struct Target {
    pub(crate) port: u16,
    pub(crate) host: String,
    pub(crate) path: String,
}

fn invalid_url(url: &str) -> FetchError {
    type_error(format!("fetchOver: invalid URL {}", quoted(url.as_bytes())))
}

fn percent(out: &mut String, b: u8) {
    out.push_str(&format!("%{b:02X}"));
}

pub(crate) fn parse_url(url: &str) -> Result<Target, FetchError> {
    let invalid = || invalid_url(url);
    let colon = url.find(':').ok_or_else(invalid)?;
    let scheme = &url[..colon];
    let scheme_ok = scheme.starts_with(|c: char| c.is_ascii_alphabetic())
        && scheme
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "+-.".contains(c));
    if !scheme_ok {
        return Err(invalid());
    }
    if !scheme.eq_ignore_ascii_case("http") {
        let protocol = format!("{}:", scheme.to_ascii_lowercase());
        let e = format!("fetchOver: only http: URLs are supported, not {protocol}");
        return Err(type_error(e));
    }
    let rest = url[colon + 1..].strip_prefix("//").ok_or_else(invalid)?;
    let rest = rest.split('#').next().unwrap_or("");
    let end = rest.find(['/', '?']).unwrap_or(rest.len());
    let (authority, tail) = rest.split_at(end);
    if authority.contains('@') {
        return Err(type_error(
            "fetchOver: URLs with credentials are not supported",
        ));
    }
    let (host, port) = match authority.strip_prefix('[') {
        Some(v6) => {
            let close = v6.find(']').ok_or_else(invalid)?;
            let after = &v6[close + 1..];
            let port = after.strip_prefix(':').or(after.is_empty().then_some(""));
            (&authority[..close + 2], port.ok_or_else(invalid)?)
        }
        None => match authority.rsplit_once(':') {
            Some((h, p)) => (h, p),
            None => (authority, ""),
        },
    };
    let host_ok = !host.is_empty()
        && host
            .bytes()
            .all(|c| c.is_ascii_graphic() && !b"/\\?#@".contains(&c));
    if !host_ok {
        return Err(invalid());
    }
    let port = match port {
        "" => None,
        p if p.bytes().all(|c| c.is_ascii_digit()) => {
            Some(p.parse::<u16>().map_err(|_| invalid())?)
        }
        _ => return Err(invalid()),
    };
    let host = match port {
        Some(p) if p != 80 => format!("{}:{p}", host.to_ascii_lowercase()),
        _ => host.to_ascii_lowercase(),
    };
    let (path, query) = match tail.split_once('?') {
        Some((p, q)) => (p, Some(q)),
        None => (tail, None),
    };
    let mut target = String::new();
    if path.is_empty() {
        target.push('/');
    }
    for &b in path.as_bytes() {
        match b {
            0..=0x20 | 0x7f.. | b'"' | b'<' | b'>' | b'`' | b'{' | b'}' => percent(&mut target, b),
            _ => target.push(b as char),
        }
    }
    if let Some(q) = query {
        target.push('?');
        for &b in q.as_bytes() {
            match b {
                0..=0x20 | 0x7f.. | b'"' | b'<' | b'>' | b'\'' => percent(&mut target, b),
                _ => target.push(b as char),
            }
        }
    }
    Ok(Target {
        port: port.unwrap_or(80),
        host,
        path: target,
    })
}

fn latin1_bytes(s: &str, out: &mut Vec<u8>) {
    out.extend(s.chars().map(|c| c as u8));
}

/// The request head as bytes (a header text must be Latin-1 without CR or LF).
fn build_head(req: &FetchRequest, method: &str, target: &Target) -> Result<Vec<u8>, FetchError> {
    let not_latin1 = || type_error("fetchOver: a request header is not Latin-1 text");
    let plain = |s: &str| {
        s.chars()
            .all(|c| c as u32 <= 0xff && c != '\r' && c != '\n')
    };
    let mut headers = Vec::with_capacity(req.headers.len());
    for (name, value) in &req.headers {
        if !plain(name) || !plain(value) {
            return Err(not_latin1());
        }
        if !is_token(&name.chars().map(|c| c as u8).collect::<Vec<_>>()) {
            return Err(type_error(
                "fetchOver: a request header name is not a token",
            ));
        }
        headers.push((name.as_str(), value.trim_matches([' ', '\t'])));
    }
    let has = |n: &str| headers.iter().any(|(h, _)| h.eq_ignore_ascii_case(n));
    let host = headers.iter().find(|(h, _)| h.eq_ignore_ascii_case("host"));
    let mut head = Vec::new();
    latin1_bytes(
        &format!("{method} {} HTTP/1.1\r\nHost: ", target.path),
        &mut head,
    );
    latin1_bytes(host.map_or(target.host.as_str(), |(_, v)| v), &mut head);
    head.extend_from_slice(b"\r\n");
    for (name, value) in &headers {
        let lower = name.to_ascii_lowercase();
        if lower == "host" || SKIP_REQUEST.contains(&lower.as_str()) {
            continue;
        }
        latin1_bytes(&format!("{name}: {value}\r\n"), &mut head);
    }
    if !has("accept-encoding") {
        head.extend_from_slice(b"Accept-Encoding: identity\r\n");
    }
    match &req.body {
        Some(FetchBody::Reader(_)) => head.extend_from_slice(b"Transfer-Encoding: chunked\r\n"),
        Some(FetchBody::Bytes(b)) => {
            head.extend(format!("Content-Length: {}\r\n", b.len()).bytes())
        }
        None if matches!(method, "POST" | "PUT" | "PATCH") => {
            head.extend_from_slice(b"Content-Length: 0\r\n");
        }
        None => {}
    }
    head.extend_from_slice(b"Connection: close\r\n\r\n");
    Ok(head)
}

/// The method as fetch normalizes it: these six in capitals, others as given.
fn normalize_method(m: &str) -> Result<String, FetchError> {
    if !is_token(m.as_bytes()) {
        return Err(type_error("fetchOver: the request method is not a token"));
    }
    let known = ["DELETE", "GET", "HEAD", "OPTIONS", "POST", "PUT"];
    Ok(match known.iter().find(|k| k.eq_ignore_ascii_case(m)) {
        Some(k) => (*k).to_string(),
        None => m.to_string(),
    })
}

/// The thread `fetch-body`: the head, then the caller's reader as chunks.
fn pump(
    stream: GuestStream,
    head: Vec<u8>,
    mut reader: Box<dyn Read + Send>,
    uploaded: Arc<AtomicBool>,
    cause: Arc<Cause>,
) {
    let mut out = &stream;
    if out.write_all(&head).is_err() {
        return;
    }
    let mut buf = vec![0u8; READ_CHUNK];
    loop {
        match reader.read(&mut buf) {
            Ok(0) => {
                if out.write_all(b"0\r\n\r\n").is_ok() {
                    uploaded.store(true, SeqCst);
                }
                return;
            }
            Ok(n) => {
                let mut frame = format!("{n:x}\r\n").into_bytes();
                frame.extend_from_slice(&buf[..n]);
                frame.extend_from_slice(b"\r\n");
                // A failed write ends only the upload; the response says what happened.
                if out.write_all(&frame).is_err() {
                    return;
                }
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => {
                let message = format!("fetchOver: the request body failed: {e}");
                cause.set(FetchError::new(FetchCode::Io(e.kind()), message));
                stream.reset();
                return;
            }
        }
    }
}

/// One HTTP/1.1 request over the stream `connect` opens to the URL's port (default 80); only
/// `http:` URLs. The host goes only into the Host header. No redirect is followed.
pub fn fetch_over(
    connect: impl FnOnce(u16, &ConnectOptions) -> Result<GuestStream, SessionError>,
    req: &FetchRequest,
) -> Result<FetchResponse, FetchError> {
    let target = parse_url(&req.url)?;
    let method = normalize_method(&req.method)?;
    if req.body.is_some() && matches!(method.as_str(), "GET" | "HEAD") {
        return Err(type_error(
            "fetchOver: a GET or HEAD request cannot have a body",
        ));
    }
    let head = build_head(req, &method, &target)?;
    let reader = match &req.body {
        Some(FetchBody::Reader(slot)) => {
            let taken = slot.lock().unwrap_or_else(PoisonError::into_inner).take();
            Some(taken.ok_or_else(|| type_error("fetchOver: the request body was already used"))?)
        }
        _ => None,
    };
    let cancel = req.connect.cancel.as_ref();
    if cancel.is_some_and(|t| t.is_cancelled()) {
        return Err(aborted());
    }
    let stream = connect(target.port, &req.connect)
        .map_err(|e| FetchError::new(FetchCode::Session(e.code), e.message))?;

    let cause = Arc::new(Cause::default());
    let bell = Arc::new(Bell::default());
    let uploaded = Arc::new(AtomicBool::new(false));
    let waker = bell.clone();
    stream.on_wake(Arc::new(move || waker.ring()));
    let io_failure = |e: io::Error| FetchError::new(FetchCode::Io(e.kind()), e.to_string());
    let hook = match cancel {
        Some(token) => {
            let (s, c, b) = (
                stream.try_clone().map_err(io_failure)?,
                cause.clone(),
                bell.clone(),
            );
            Some(token.on_cancel(Box::new(move || {
                c.set(aborted());
                s.reset();
                b.ring();
            })))
        }
        None => None,
    };
    // A cancel that came during the connect already reset the stream.
    if let Some(c) = cause.get() {
        return Err(c);
    }

    let mut upload = None;
    match (reader, &req.body) {
        (Some(r), _) => {
            let s = stream.try_clone().map_err(io_failure)?;
            let (u, c) = (uploaded.clone(), cause.clone());
            let pumped = thread::Builder::new()
                .name("fetch-body".into())
                .spawn(move || pump(s, head, r, u, c));
            if let Err(e) = pumped {
                stream.reset();
                return Err(io_failure(e));
            }
        }
        (None, Some(FetchBody::Bytes(b))) => {
            let parts = vec![head, b.clone()];
            upload = Some(Upload {
                parts,
                part: 0,
                at: 0,
            });
        }
        (None, _) => {
            upload = Some(Upload {
                parts: vec![head],
                part: 0,
                at: 0,
            });
        }
    }
    let mut conn = Conn {
        stream,
        buf: Vec::new(),
        pos: 0,
        eof: false,
        line_bytes: 0,
        upload,
        uploaded,
        cause,
        bell,
    };
    let framed = read_response(&mut conn, &method);
    let (head, framing) = match framed {
        Ok(r) => r,
        Err(e) => {
            conn.reset();
            return Err(conn.cause.get().unwrap_or(e));
        }
    };

    let tokens: Vec<String> = head
        .headers
        .iter()
        .filter(|(n, _)| n == "connection")
        .flat_map(|(_, v)| v.split(','))
        .map(|t| t.trim().to_ascii_lowercase())
        .collect();
    let mut headers = Vec::new();
    for (name, value) in head.headers {
        let hop = SKIP_RESPONSE.contains(&name.as_str()) || tokens.contains(&name);
        let unframed = name == "content-length" && !matches!(framing, Framing::Length(_));
        if hop || unframed {
            continue;
        }
        // Node's Headers trims HTTP whitespace, then refuses a NUL, CR or LF left inside.
        let value = value.trim_matches(['\t', '\n', '\r', ' ']);
        if value.contains(['\0', '\r', '\n']) {
            conn.reset();
            return Err(malformed("a header value Headers does not accept"));
        }
        headers.push((name, value.to_string()));
    }
    let mut body = ResponseBody {
        conn,
        framing,
        hook,
        failed: None,
        finished: false,
    };
    if matches!(framing, Framing::Done) {
        body.finish();
    }
    Ok(FetchResponse {
        status: head.status,
        status_text: head.status_text,
        headers,
        body,
        cap: None,
    })
}

/// The final response head (interim ones skipped) and its body's framing.
fn read_response(conn: &mut Conn, method: &str) -> Result<(Head, Framing), FetchError> {
    let head = loop {
        let head = read_head(conn)?;
        if head.status == 101 {
            let e = "fetchOver: 101 Switching Protocols (an upgrade) is not supported";
            return Err(type_error(e));
        }
        if head.status >= 200 {
            break head;
        }
    };
    if head.status > 599 {
        return Err(malformed(&format!("status {}", head.status)));
    }
    let framed = framing(method, head.status, &head.headers)?;
    if let Some(c) = conn.cause.get() {
        return Err(c);
    }
    Ok((head, framed))
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;
    use std::sync::atomic::AtomicUsize;
    use std::sync::mpsc;
    use std::thread::JoinHandle;
    use std::time::{Duration, Instant};

    use super::*;
    use crate::api::CancelToken;
    use crate::stream::{PipeRx, PipeTx};

    const PIPE: usize = 65_536;
    const WAIT: Duration = Duration::from_secs(10);

    /// The server's side of one connection.
    struct ServerConn {
        port: u16,
        rx: PipeRx,
        tx: PipeTx,
        received: Mutex<Vec<u8>>,
        end: Mutex<Option<PipeEnd>>,
    }

    fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
        m.lock().unwrap_or_else(PoisonError::into_inner)
    }

    impl ServerConn {
        /// Takes in what the host sent, waiting up to `wait` for it.
        fn pull(&self, wait: Duration) {
            if lock(&self.end).is_some() {
                return;
            }
            let mut b = [0u8; 4096];
            match self.rx.read(&mut b, Some(wait)) {
                Ok(0) => *lock(&self.end) = Some(PipeEnd::Eof),
                Ok(n) => lock(&self.received).extend_from_slice(&b[..n]),
                Err(e) if e.kind() == io::ErrorKind::TimedOut => {}
                Err(e) => *lock(&self.end) = Some(PipeEnd::Failed(e.kind(), e.to_string())),
            }
        }

        fn text(&self) -> String {
            String::from_utf8_lossy(&lock(&self.received)).into_owned()
        }

        fn until(&self, pred: impl Fn(&str) -> bool) -> String {
            let t = Instant::now();
            loop {
                let text = self.text();
                if pred(&text) {
                    return text;
                }
                assert!(
                    lock(&self.end).is_none(),
                    "the host ended with {:?}: {text:?}",
                    lock(&self.end)
                );
                assert!(t.elapsed() < WAIT, "not within {WAIT:?}: {text:?}");
                self.pull(Duration::from_millis(20));
            }
        }

        /// The request head, once it is all in.
        fn head(&self) -> String {
            let text = self.until(|t| t.contains("\r\n\r\n"));
            text[..text.find("\r\n\r\n").unwrap() + 4].to_string()
        }

        fn send(&self, data: impl AsRef<[u8]>) {
            let mut data = data.as_ref();
            while !data.is_empty() {
                match self.tx.write(data, None) {
                    Ok(n) => data = &data[n..],
                    Err(_) => return,
                }
            }
        }

        fn end(&self) {
            self.tx.end(PipeEnd::Eof);
        }

        fn fail(&self, kind: io::ErrorKind, msg: &str) {
            self.tx.end(PipeEnd::Failed(kind, msg.into()));
        }

        /// How the host ended its sending side, waiting for it a while.
        fn host_end(&self) -> Option<PipeEnd> {
            let t = Instant::now();
            while lock(&self.end).is_none() && t.elapsed() < Duration::from_secs(2) {
                self.pull(Duration::from_millis(10));
            }
            lock(&self.end).clone()
        }

        /// Nothing ended yet after a short wait.
        fn still_open(&self) -> bool {
            self.pull(Duration::from_millis(50));
            lock(&self.end).is_none()
        }

        /// The host dropped or reset its reading side.
        fn writes_fail(&self) -> bool {
            let t = Instant::now();
            while t.elapsed() < Duration::from_secs(2) {
                if self.tx.try_write(b"x").is_err() {
                    return true;
                }
                thread::sleep(Duration::from_millis(5));
            }
            false
        }
    }

    type Serve = Arc<dyn Fn(&ServerConn) + Send + Sync>;

    /// A connect whose connections the test serves.
    struct Fake {
        conns: Mutex<Vec<Arc<ServerConn>>>,
        serve: Option<Serve>,
        threads: Mutex<Vec<JoinHandle<()>>>,
        calls: AtomicUsize,
    }

    type Connect<'a> =
        Box<dyn FnOnce(u16, &ConnectOptions) -> Result<GuestStream, SessionError> + 'a>;

    impl Fake {
        fn new() -> Fake {
            Fake {
                conns: Mutex::new(Vec::new()),
                serve: None,
                threads: Mutex::new(Vec::new()),
                calls: AtomicUsize::new(0),
            }
        }

        fn serving(f: impl Fn(&ServerConn) + Send + Sync + 'static) -> Fake {
            Fake {
                serve: Some(Arc::new(f)),
                ..Fake::new()
            }
        }

        fn connect(&self) -> Connect<'_> {
            Box::new(move |port, _| {
                self.calls.fetch_add(1, SeqCst);
                let (stream, rx, tx) = GuestStream::for_test(port, PIPE);
                let c = Arc::new(ServerConn {
                    port,
                    rx,
                    tx,
                    received: Mutex::new(Vec::new()),
                    end: Mutex::new(None),
                });
                lock(&self.conns).push(c.clone());
                if let Some(f) = &self.serve {
                    let f = f.clone();
                    lock(&self.threads).push(thread::spawn(move || f(&c)));
                }
                Ok(stream)
            })
        }

        fn conn(&self, i: usize) -> Arc<ServerConn> {
            lock(&self.conns)[i].clone()
        }

        /// The newest connection, once there is one.
        fn accept(&self) -> Arc<ServerConn> {
            let t = Instant::now();
            loop {
                if let Some(c) = lock(&self.conns).last() {
                    return c.clone();
                }
                assert!(t.elapsed() < WAIT, "no connection");
                thread::sleep(Duration::from_millis(1));
            }
        }

        /// Waits for the server threads; a panic in one fails the test.
        fn join(&self) {
            for t in std::mem::take(&mut *lock(&self.threads)) {
                t.join().expect("the server thread panicked");
            }
        }
    }

    /// Serves one fixed response once the request head is in.
    fn respond(parts: &[&str]) -> impl Fn(&ServerConn) + Send + Sync + 'static {
        let parts: Vec<Vec<u8>> = parts.iter().map(|p| p.as_bytes().to_vec()).collect();
        move |c| {
            c.head();
            for p in &parts {
                c.send(p);
            }
            c.end();
        }
    }

    fn get(f: &Fake, url: &str) -> Result<FetchResponse, FetchError> {
        fetch_over(f.connect(), &FetchRequest::get(url))
    }

    fn has(text: &str, needle: &str) -> bool {
        text.to_ascii_lowercase()
            .contains(&needle.to_ascii_lowercase())
    }

    fn is_abort(end: Option<PipeEnd>) -> bool {
        matches!(end, Some(PipeEnd::Failed(..)))
    }

    fn text_of(res: FetchResponse) -> String {
        String::from_utf8(res.bytes().expect("the body")).expect("utf-8")
    }

    #[test]
    fn get_with_content_length() {
        let wire = "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 5\r\nConnection: close\r\n\r\nhello";
        let f = Fake::serving(respond(&[wire]));
        let res = get(&f, "http://localhost:8000/a/b?x=1&y=2").unwrap();
        assert_eq!((res.status, res.status_text.as_str()), (200, "OK"));
        assert_eq!(res.header("content-type").as_deref(), Some("text/plain"));
        assert_eq!(res.header("content-length").as_deref(), Some("5"));
        assert_eq!(res.header("connection"), None);
        assert_eq!(text_of(res), "hello");
        f.join();
        let c = f.conn(0);
        assert_eq!(c.port, 8000);
        let head = c.text();
        let first = "GET /a/b?x=1&y=2 HTTP/1.1\r\nHost: localhost:8000\r\n";
        assert!(head.starts_with(first), "{head:?}");
        assert!(has(&head, "\r\nConnection: close\r\n"));
        assert!(has(&head, "\r\nAccept-Encoding: identity\r\n"));
        assert!(!has(&head, "content-length") && !has(&head, "transfer-encoding"));
        // Closed in order after the response, and the reading side let go.
        assert_eq!(c.host_end(), Some(PipeEnd::Eof));
        assert!(c.writes_fail());
    }

    #[test]
    fn the_host_does_not_half_close_before_the_response() {
        let f = Fake::new();
        let req =
            FetchRequest::new("POST", "http://localhost:8000/").body(FetchBody::bytes("data"));
        thread::scope(|s| {
            let p = s.spawn(|| fetch_over(f.connect(), &req));
            let c = f.accept();
            c.until(|t| t.ends_with("data"));
            assert!(c.still_open());
            c.send("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n");
            let res = p.join().unwrap().unwrap();
            assert_eq!(text_of(res), "");
            assert_eq!(c.host_end(), Some(PipeEnd::Eof));
        });
    }

    #[test]
    fn default_port_host_as_the_url_has_it_and_the_callers_accept_encoding() {
        let f = Fake::serving(respond(&["HTTP/1.0 200 OK\r\nContent-Length: 2\r\n\r\nok"]));
        let req = FetchRequest::get("http://example.test/")
            .header("Accept-Encoding", "gzip")
            .header("X-Test", "1");
        let res = fetch_over(f.connect(), &req).unwrap();
        assert_eq!(text_of(res), "ok");
        f.join();
        let c = f.conn(0);
        assert_eq!(c.port, 80);
        let t = c.text();
        assert!(t.contains("\r\nHost: example.test\r\n"), "{t:?}");
        assert!(has(&t, "\r\naccept-encoding: gzip\r\n"));
        assert!(!has(&t, "identity"));
        assert!(has(&t, "\r\nx-test: 1\r\n"));
    }

    #[test]
    fn chunked_split_at_awkward_places() {
        let wire = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5;ext=1\r\nhello\r\n1a\r\n abcdefghijklmnopqrstuvwxy\r\n0\r\nX-Trailer: t\r\n\r\n";
        let one_each: Vec<usize> = (1..wire.len()).collect();
        let mut splits: Vec<Vec<usize>> = (1..wire.len()).map(|i| vec![i]).collect();
        splits.push(one_each);
        for cuts in splits {
            let w = wire.to_string();
            let cuts2 = cuts.clone();
            let f = Fake::serving(move |c| {
                c.head();
                let mut at = 0;
                for cut in cuts2.iter().copied().chain([w.len()]) {
                    c.send(&w[at..cut]);
                    at = cut;
                    // The host has taken the piece before the next one goes.
                    let t = Instant::now();
                    while c.tx.len() > 0 && t.elapsed() < WAIT {
                        thread::yield_now();
                    }
                }
                c.end();
            });
            let res = get(&f, "http://localhost:8000/").unwrap();
            assert_eq!(res.header("transfer-encoding"), None);
            assert_eq!(
                text_of(res),
                "hello abcdefghijklmnopqrstuvwxy",
                "cuts {cuts:?}"
            );
            f.join();
        }
    }

    #[test]
    fn body_until_eof() {
        let f = Fake::serving(respond(&[
            "HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\n\r\nfirst ",
            "second ",
            "third",
        ]));
        let res = get(&f, "http://localhost:8000/").unwrap();
        assert_eq!(text_of(res), "first second third");
    }

    #[test]
    fn no_body_for_head_204_205_and_304() {
        let cases = [
            ("HEAD", 200, "Content-Length: 1234\r\n"),
            ("GET", 204, ""),
            ("GET", 304, "Content-Length: 99\r\n"),
            ("GET", 205, ""),
        ];
        for (method, status, extra) in cases {
            // No end: the client must not wait for a body.
            let wire = format!("HTTP/1.1 {status} Whatever\r\n{extra}ETag: \"x\"\r\n\r\n");
            let f = Fake::serving(move |c| {
                c.head();
                c.send(&wire);
            });
            let req = FetchRequest::new(method, "http://localhost:8000/");
            let res = fetch_over(f.connect(), &req).unwrap();
            assert_eq!(res.status, status);
            assert_eq!(res.header("etag").as_deref(), Some("\"x\""));
            assert_eq!(res.header("content-length"), None, "{method} {status}");
            assert_eq!(text_of(res), "");
            f.join();
            assert!(f.conn(0).host_end().is_some());
        }
    }

    #[test]
    fn interim_responses_are_skipped() {
        let f = Fake::serving(respond(&[
            "HTTP/1.1 100 Continue\r\n\r\n",
            "HTTP/1.1 103 Early Hints\r\nLink: </a.css>\r\n\r\nHTTP/1.1 201 Created\r\nContent-Length: 3\r\n\r\nnew",
        ]));
        let req = FetchRequest::new("PUT", "http://localhost:8000/").body(FetchBody::bytes("x"));
        let res = fetch_over(f.connect(), &req).unwrap();
        assert_eq!((res.status, res.status_text.as_str()), (201, "Created"));
        assert_eq!(res.header("link"), None);
        assert_eq!(text_of(res), "new");
    }

    #[test]
    fn status_101_is_rejected() {
        let wire = "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n\r\n";
        let f = Fake::serving(respond(&[wire]));
        let e = get(&f, "http://localhost:8000/").err().unwrap();
        assert_eq!(e.code, FetchCode::Type);
        assert!(e.message.contains("101"), "{e}");
        assert!(is_abort(f.conn(0).host_end()));
    }

    #[test]
    fn repeated_headers_are_kept() {
        let wire = "HTTP/1.1 200 OK\r\nSet-Cookie: a=1\r\nset-cookie: b=2; Path=/\r\nVary: Accept\r\nVARY: Origin\r\nContent-Length: 0\r\n\r\n";
        let f = Fake::serving(respond(&[wire]));
        let res = get(&f, "http://localhost:8000/").unwrap();
        let cookies: Vec<_> = res
            .headers
            .iter()
            .filter(|(n, _)| n == "set-cookie")
            .collect();
        assert_eq!(cookies.len(), 2);
        assert_eq!(cookies[0].1, "a=1");
        assert_eq!(cookies[1].1, "b=2; Path=/");
        assert_eq!(res.header("vary").as_deref(), Some("Accept, Origin"));
    }

    #[test]
    fn hop_by_hop_headers_are_dropped_content_encoding_kept() {
        let wire = "HTTP/1.1 200 OK\r\nConnection: close, X-Hop\r\nX-Hop: 1\r\nKeep-Alive: timeout=5\r\nContent-Encoding: gzip\r\nContent-Length: 1\r\n\r\nz";
        let f = Fake::serving(respond(&[wire]));
        let res = get(&f, "http://localhost:8000/").unwrap();
        assert_eq!(res.header("keep-alive"), None);
        assert_eq!(res.header("x-hop"), None);
        assert_eq!(res.header("content-encoding").as_deref(), Some("gzip"));
        assert_eq!(text_of(res), "z");
    }

    #[test]
    fn post_with_bytes_sends_content_length() {
        let f = Fake::serving(|c| {
            c.until(|t| t.ends_with("héllo"));
            c.send("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
            c.end();
        });
        let req = FetchRequest::new("POST", "http://localhost:8000/post")
            .header("Content-Type", "text/x")
            .body(FetchBody::bytes("héllo"));
        let res = fetch_over(f.connect(), &req).unwrap();
        assert_eq!(text_of(res), "ok");
        f.join();
        let t = f.conn(0).text();
        assert!(t.starts_with("POST /post HTTP/1.1\r\n"), "{t:?}");
        assert!(has(&t, "\r\nContent-Length: 6\r\n"));
        assert!(has(&t, "\r\ncontent-type: text/x\r\n"));
        assert!(!has(&t, "transfer-encoding"));
    }

    #[test]
    fn other_known_bodies_go_with_content_length() {
        let bodies: Vec<FetchBody> = vec![
            FetchBody::bytes(vec![1u8, 2, 3]),
            FetchBody::bytes([1u8, 2, 3]),
            FetchBody::bytes(&[1u8, 2, 3][..]),
            FetchBody::bytes("abc"),
            FetchBody::bytes(String::from("a=1&b=2")),
            FetchBody::bytes(Vec::new()),
        ];
        for body in bodies {
            let FetchBody::Bytes(sent) = &body else {
                unreachable!()
            };
            let sent = sent.clone();
            let n = sent.len();
            // The server answers only once the whole body is in, so the test sees all of it.
            let f = Fake::serving(move |c| {
                c.until(|t| t.find("\r\n\r\n").is_some_and(|at| t.len() >= at + 4 + n));
                c.send("HTTP/1.1 204 No Content\r\n\r\n");
                c.end();
            });
            let req = FetchRequest::new("POST", "http://localhost:8000/").body(body);
            fetch_over(f.connect(), &req).unwrap();
            f.join();
            let c = f.conn(0);
            let t = c.text();
            let len = format!("\r\nContent-Length: {}\r\n", sent.len());
            assert!(has(&t, &len), "{t:?}");
            let raw = lock(&c.received).clone();
            let at = t.find("\r\n\r\n").unwrap() + 4;
            assert_eq!(raw[at..], sent[..]);
        }
    }

    #[test]
    fn a_reader_body_is_sent_chunked() {
        let f = Fake::serving(|c| {
            c.until(|t| t.ends_with("0\r\n\r\n"));
            c.send("HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\ndone");
            c.end();
        });
        let reader = Cursor::new(b"abc".to_vec()).chain(Cursor::new(b"defghijklmnopq".to_vec()));
        let req =
            FetchRequest::new("POST", "http://localhost:8000/up").body(FetchBody::reader(reader));
        let res = fetch_over(f.connect(), &req).unwrap();
        assert_eq!(text_of(res), "done");
        f.join();
        let t = f.conn(0).text();
        assert!(has(&t, "\r\nTransfer-Encoding: chunked\r\n"));
        assert!(!has(&t, "content-length"));
        let body = &t[t.find("\r\n\r\n").unwrap() + 4..];
        assert_eq!(body, "3\r\nabc\r\ne\r\ndefghijklmnopq\r\n0\r\n\r\n");
    }

    /// A reader that blocks until the test drops its sender.
    struct Stuck(mpsc::Receiver<()>);

    impl Read for Stuck {
        fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
            let _ = self.0.recv();
            Ok(0)
        }
    }

    #[test]
    fn a_response_before_the_upload_ends() {
        let wire = "HTTP/1.1 413 Payload Too Large\r\nContent-Length: 3\r\n\r\nbig";
        // A reader body that never ends.
        let f = Fake::serving(respond(&[wire]));
        let (hold, never) = mpsc::channel();
        let req = FetchRequest::new("POST", "http://localhost:8000/")
            .body(FetchBody::reader(Stuck(never)));
        let res = fetch_over(f.connect(), &req).unwrap();
        assert_eq!(res.status, 413);
        assert_eq!(text_of(res), "big");
        assert!(
            is_abort(f.conn(0).host_end()),
            "the unfinished request is reset"
        );
        drop(hold);

        // A byte body the server never reads: the response comes while the pipe is full.
        let f = Fake::serving(respond(&[wire]));
        let req = FetchRequest::new("POST", "http://localhost:8000/")
            .body(FetchBody::bytes(vec![b'u'; 4 << 20]));
        let res = fetch_over(f.connect(), &req).unwrap();
        assert_eq!(res.status, 413);
        assert_eq!(text_of(res), "big");
        assert!(is_abort(f.conn(0).host_end()));
    }

    #[test]
    fn only_http_urls() {
        let f = Fake::new();
        for (url, scheme) in [
            ("https://localhost:8000/", "https:"),
            ("ftp://localhost/", "ftp:"),
            ("ws://localhost/", "ws:"),
        ] {
            let e = get(&f, url).err().unwrap();
            assert_eq!(e.code, FetchCode::Type);
            let want = format!("fetchOver: only http: URLs are supported, not {scheme}");
            assert_eq!(e.message, want);
        }
        assert_eq!(f.calls.load(SeqCst), 0);
    }

    #[test]
    fn malformed_responses_are_type_errors() {
        let bad = [
            "HTTP/2 200 OK\r\n\r\n",
            "hello\r\n\r\n",
            "HTTP/1.1 20 OK\r\n\r\n",
            "HTTP/1.1 200 OK\r\nbad header\r\n\r\n",
            "HTTP/1.1 200 OK\r\nContent-Length: 1, 2\r\n\r\nx",
            "HTTP/1.1 200 OK\r\nContent-Length: -1\r\n\r\n",
            "HTTP/1.1 700 Odd\r\n\r\n",
            "HTTP/1.1 200 OK\r\nContent-Length: 1234567890123456\r\n\r\n",
            "HTTP/1.1 200 OK\r\nX: a\0b\r\nContent-Length: 0\r\n\r\n",
        ];
        for wire in bad {
            let f = Fake::serving(respond(&[wire]));
            let e = get(&f, "http://localhost:8000/").err().expect(wire);
            assert_eq!(e.code, FetchCode::Type, "{wire:?}");
            assert!(
                e.message.starts_with("fetchOver: malformed response"),
                "{wire:?}: {e}"
            );
        }
        let f = Fake::serving(respond(&["HTTP/1.1 200 OK\r\nContent-Le"]));
        let e = get(&f, "http://localhost:8000/").err().unwrap();
        assert!(
            e.message.contains("closed inside the response headers"),
            "{e}"
        );
        let f = Fake::serving(respond(&[]));
        let e = get(&f, "http://localhost:8000/").err().unwrap();
        assert!(e.message.contains("closed before a response"), "{e}");
    }

    #[test]
    fn a_header_value_is_trimmed_and_checked_as_nodes_headers() {
        for wire in ["X: a\rb", "X: a\rb\r", "X: \ra\r\rb"] {
            let wire = format!("HTTP/1.1 200 OK\r\n{wire}\r\nContent-Length: 0\r\n\r\n");
            let f = Fake::serving(respond(&[&wire]));
            let e = get(&f, "http://localhost:8000/").err().expect(&wire);
            assert_eq!(e.code, FetchCode::Type, "{wire:?}");
            let text = "fetchOver: malformed response: a header value Headers does not accept";
            assert_eq!(e.message, text, "{wire:?}");
        }
        // A CR before the line's CRLF is trimmed, as a space is.
        let wire = "HTTP/1.1 200 OK\r\nX: a\r\r\nY: \r b \t\r\nContent-Length: 0\r\n\r\n";
        let f = Fake::serving(respond(&[wire]));
        let res = get(&f, "http://localhost:8000/").unwrap();
        assert_eq!(res.header("x").as_deref(), Some("a"));
        assert_eq!(res.header("y").as_deref(), Some("b"));
    }

    #[test]
    fn a_bad_chunk_fails_the_body() {
        let f = Fake::serving(respond(&[
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabcX\r\n0\r\n\r\n",
        ]));
        let e = get(&f, "http://localhost:8000/")
            .unwrap()
            .bytes()
            .unwrap_err();
        assert_eq!(e.code, FetchCode::Type);
        assert!(e.message.contains("no CRLF after a chunk"), "{e}");
        let f = Fake::serving(respond(&[
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\n",
        ]));
        let e = get(&f, "http://localhost:8000/")
            .unwrap()
            .bytes()
            .unwrap_err();
        assert!(e.message.contains("chunk size line"), "{e}");
        assert!(is_abort(f.conn(0).host_end()));
    }

    #[test]
    fn a_truncated_body_fails_the_read() {
        let wires = [
            "HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nshort",
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\na\r\nshort",
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n",
        ];
        for wire in wires {
            let f = Fake::serving(respond(&[wire]));
            let mut res = get(&f, "http://localhost:8000/").unwrap();
            assert_eq!(res.status, 200);
            let e = res.body().read_to_end(&mut Vec::new()).unwrap_err();
            assert_eq!(e.kind(), io::ErrorKind::UnexpectedEof, "{wire:?}");
            let inner = from_io(e);
            assert_eq!(inner.code, FetchCode::Type);
            assert!(
                inner
                    .message
                    .contains("before the end of the response body"),
                "{inner}"
            );
            assert!(is_abort(f.conn(0).host_end()), "{wire:?}");
            // The failure stays.
            assert_eq!(
                res.body().read(&mut [0u8; 4]).unwrap_err().kind(),
                io::ErrorKind::UnexpectedEof
            );
        }
    }

    #[test]
    fn a_failed_connect_fails() {
        let refused = SessionError::new(
            SessionCode::Econnrefused,
            "kwtty: ECONNREFUSED: 127.0.0.1:8000",
        );
        let want = refused.clone();
        let e = fetch_over(
            move |_, _| Err(refused),
            &FetchRequest::get("http://localhost:8000/"),
        )
        .err()
        .unwrap();
        assert_eq!(e.code, FetchCode::Session(SessionCode::Econnrefused));
        assert_eq!(e.message, want.message);
    }

    #[test]
    fn a_transport_error_while_reading_the_head_fails() {
        let f = Fake::serving(|c| {
            c.head();
            c.send("HTTP/1.1 200");
            c.fail(io::ErrorKind::ConnectionReset, "ECONNRESET");
        });
        let e = get(&f, "http://localhost:8000/").err().unwrap();
        assert_eq!(e.code, FetchCode::Io(io::ErrorKind::ConnectionReset));
        assert!(e.message.contains("ECONNRESET"), "{e}");
    }

    #[test]
    fn abort_before_during_connect_while_waiting_and_mid_body() {
        let url = "http://localhost:8000/";
        let with = |t: &CancelToken| {
            let mut req = FetchRequest::get(url);
            req.connect.cancel = Some(t.clone());
            req
        };
        // Already cancelled: no connect.
        let f = Fake::new();
        let t = CancelToken::new();
        t.cancel();
        let e = fetch_over(f.connect(), &with(&t)).err().unwrap();
        assert_eq!((e.code, e.message.as_str()), (FetchCode::Aborted, ABORTED));
        assert_eq!(f.calls.load(SeqCst), 0);

        // During the connect: its ABORTED comes through.
        let t = CancelToken::new();
        let waiting = t.clone();
        let canceller = thread::spawn({
            let t = t.clone();
            move || {
                thread::sleep(Duration::from_millis(50));
                t.cancel();
            }
        });
        let connect = move |_: u16, _: &ConnectOptions| {
            while !waiting.is_cancelled() {
                thread::sleep(Duration::from_millis(1));
            }
            Err(SessionError::new(
                SessionCode::Aborted,
                "kwtty: aborted while opening the session",
            ))
        };
        let e = fetch_over(connect, &with(&t)).err().unwrap();
        assert_eq!(e.code, FetchCode::Session(SessionCode::Aborted));
        canceller.join().unwrap();

        // A connect that lands after the cancel: the connection is reset.
        let f = Fake::new();
        let t = CancelToken::new();
        let late = t.clone();
        let inner = f.connect();
        let connect = move |p: u16, o: &ConnectOptions| {
            late.cancel();
            inner(p, o)
        };
        let e = fetch_over(connect, &with(&t)).err().unwrap();
        assert_eq!(e.code, FetchCode::Aborted);
        assert!(is_abort(f.conn(0).host_end()));

        // While waiting for the head.
        let f = Fake::new();
        let t = CancelToken::new();
        let req = with(&t);
        thread::scope(|s| {
            let p = s.spawn(|| fetch_over(f.connect(), &req));
            let c = f.accept();
            c.head();
            t.cancel();
            let e = p.join().unwrap().err().unwrap();
            assert_eq!((e.code, e.message.as_str()), (FetchCode::Aborted, ABORTED));
            assert!(is_abort(c.host_end()));
            assert!(c.writes_fail());
        });

        // Mid-body: the waiting read and a later one fail with Aborted.
        let f = Fake::new();
        let t = CancelToken::new();
        let req = with(&t);
        thread::scope(|s| {
            let p = s.spawn(|| fetch_over(f.connect(), &req));
            let c = f.accept();
            c.head();
            c.send("HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nsome");
            let mut res = p.join().unwrap().unwrap();
            let mut buf = [0u8; 16];
            let n = res.body().read(&mut buf).unwrap();
            assert_eq!(&buf[..n], b"some");
            let canceller = s.spawn(|| {
                thread::sleep(Duration::from_millis(50));
                t.cancel();
            });
            let e = res.body().read(&mut buf).unwrap_err();
            assert_eq!(e.kind(), io::ErrorKind::ConnectionAborted);
            assert_eq!(from_io(e).code, FetchCode::Aborted);
            canceller.join().unwrap();
            assert_eq!(
                from_io(res.body().read(&mut buf).unwrap_err()).code,
                FetchCode::Aborted
            );
            assert!(is_abort(c.host_end()));
            assert!(c.writes_fail());
        });
    }

    #[test]
    fn dropping_the_body_closes_the_connection() {
        let f = Fake::serving(respond(&["HTTP/1.1 200 OK\r\n\r\nendless"]));
        let res = get(&f, "http://localhost:8000/").unwrap();
        drop(res);
        let c = f.conn(0);
        assert!(is_abort(c.host_end()));
        assert!(c.writes_fail());
    }

    /// A response head of exactly `total` bytes.
    fn head_of(total: usize) -> String {
        let mut wire = String::from("HTTP/1.1 200 OK\r\nContent-Length: 0\r\n");
        let mut left = total - wire.len() - 2;
        while left > 0 {
            let mut l = left.min(1000);
            if left > l && left - l < 10 {
                l = left - 10;
            }
            wire.push_str(&format!("X-Pad: {}\r\n", "a".repeat(l - 9)));
            left -= l;
        }
        wire.push_str("\r\n");
        assert_eq!(wire.len(), total);
        wire
    }

    #[test]
    fn the_header_block_limit() {
        for ok in [HTTP_MAX_HEADER_BYTES - 1, HTTP_MAX_HEADER_BYTES] {
            let f = Fake::serving(respond(&[&head_of(ok)]));
            assert_eq!(
                get(&f, "http://localhost:8000/").unwrap().status,
                200,
                "{ok}"
            );
        }
        let f = Fake::serving(respond(&[&head_of(HTTP_MAX_HEADER_BYTES + 1)]));
        let e = get(&f, "http://localhost:8000/").err().unwrap();
        assert_eq!(e.code, FetchCode::Type);
        assert!(
            e.message.contains("response header block over 65536 bytes"),
            "{e}"
        );
        assert!(is_abort(f.conn(0).host_end()));

        // One line past the limit.
        let long = format!(
            "HTTP/1.1 200 OK\r\nX: {}\r\n\r\n",
            "a".repeat(HTTP_MAX_HEADER_BYTES)
        );
        let f = Fake::serving(respond(&[&long]));
        let e = get(&f, "http://localhost:8000/").err().unwrap();
        assert!(e.message.contains("header block over"), "{e}");
    }

    #[test]
    fn the_body_is_read_only_as_the_caller_reads() {
        const CHUNK: usize = 4096;
        const TOTAL: usize = 4 << 20;
        let produced = Arc::new(AtomicUsize::new(0));
        let p = produced.clone();
        let f = Fake::serving(move |c| {
            c.head();
            c.send(format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {TOTAL}\r\n\r\n"
            ));
            let piece = vec![b'a'; CHUNK];
            for _ in 0..TOTAL / CHUNK {
                let mut left = &piece[..];
                while !left.is_empty() {
                    match c.tx.write(left, None) {
                        Ok(n) => {
                            left = &left[n..];
                            p.fetch_add(n, SeqCst);
                        }
                        Err(_) => return,
                    }
                }
            }
            c.end();
        });
        let mut res = get(&f, "http://localhost:8000/").unwrap();
        // What the pipe holds, what the client buffered, and the head.
        let slack = PIPE + READ_CHUNK + 128;
        let mut consumed = 0;
        let mut buf = [0u8; CHUNK];
        for _ in 0..8 {
            consumed += res.body().read(&mut buf).unwrap();
            thread::sleep(Duration::from_millis(5));
            let made = produced.load(SeqCst);
            assert!(
                made <= consumed + slack,
                "produced {made}, consumed {consumed}"
            );
        }
        thread::sleep(Duration::from_millis(100));
        assert!(
            produced.load(SeqCst) <= consumed + slack,
            "produced with nobody reading"
        );
        loop {
            match res.body().read(&mut buf).unwrap() {
                0 => break,
                n => consumed += n,
            }
        }
        assert_eq!(consumed, TOTAL);
        f.join();
    }

    #[test]
    fn a_reader_body_is_used_once() {
        let f = Fake::serving(respond(&["HTTP/1.1 204 No Content\r\n\r\n"]));
        let req = FetchRequest::new("POST", "http://localhost:8000/")
            .body(FetchBody::reader(Cursor::new(b"abc".to_vec())));
        fetch_over(f.connect(), &req).unwrap();
        let e = fetch_over(f.connect(), &req).err().unwrap();
        assert_eq!(e.code, FetchCode::Type);
        assert_eq!(e.message, "fetchOver: the request body was already used");
        assert_eq!(f.calls.load(SeqCst), 1);
    }

    #[test]
    fn bytes_past_the_cap_is_enobufs() {
        let wire = "HTTP/1.1 200 OK\r\nContent-Length: 20\r\n\r\nhello worldhello world";
        let f = Fake::serving(respond(&[wire]));
        let res = get(&f, "http://localhost:8000/").unwrap().capped(10);
        let e = res.bytes().unwrap_err();
        assert_eq!(e.code, FetchCode::Enobufs);
        assert_eq!(e.message, "fetch: the response body is over 10 bytes");
        assert!(is_abort(f.conn(0).host_end()));
        // Exactly the cap passes; with no cap the body is whole.
        let f = Fake::serving(respond(&[wire]));
        let res = get(&f, "http://localhost:8000/").unwrap().capped(20);
        assert_eq!(res.bytes().unwrap().len(), 20);
        let f = Fake::serving(respond(&[wire]));
        assert_eq!(
            get(&f, "http://localhost:8000/")
                .unwrap()
                .bytes()
                .unwrap()
                .len(),
            20
        );
    }

    #[test]
    fn a_bad_request_is_a_type_error() {
        let f = Fake::new();
        let bad = |req: FetchRequest| fetch_over(f.connect(), &req).err().unwrap();
        let latin1 = "fetchOver: a request header is not Latin-1 text";
        for (name, value) in [
            ("X", "a\r\nb"),
            ("X", "a\nb"),
            ("X", "\u{100}"),
            ("X\u{263a}", "a"),
        ] {
            let e = bad(FetchRequest::get("http://a/").header(name, value));
            assert_eq!((e.code, e.message.as_str()), (FetchCode::Type, latin1));
        }
        let e = bad(FetchRequest::get("http://a/").header("a b", "x"));
        assert_eq!(e.code, FetchCode::Type);
        let e = bad(FetchRequest::get("http://a/").body(FetchBody::bytes("x")));
        assert!(e.message.contains("cannot have a body"), "{e}");
        for url in [
            "",
            "localhost",
            "/a",
            "http:/a",
            "http://",
            "http://a:99999/",
            "http://u@a/",
        ] {
            assert_eq!(bad(FetchRequest::get(url)).code, FetchCode::Type, "{url:?}");
        }
        assert_eq!(f.calls.load(SeqCst), 0);
    }

    #[test]
    fn urls_become_a_host_and_a_target() {
        let cases = [
            (
                "http://Example.TEST:80/a b?q=1 2#frag",
                "example.test",
                80,
                "/a%20b?q=1%202",
            ),
            ("http://[::1]:8080", "[::1]:8080", 8080, "/"),
            ("http://a?x=1", "a", 80, "/?x=1"),
            ("http://a:/p", "a", 80, "/p"),
        ];
        for (url, host, port, path) in cases {
            let t = parse_url(url).unwrap();
            assert_eq!(
                (t.host.as_str(), t.port, t.path.as_str()),
                (host, port, path),
                "{url}"
            );
        }
    }

    #[test]
    fn a_host_header_of_the_caller_is_the_host_line() {
        // A host header the caller gave is the Host line.
        let f = Fake::serving(respond(&["HTTP/1.1 204 No Content\r\n\r\n"]));
        let req = FetchRequest::get("http://localhost:8000/").header("host", "my.name");
        fetch_over(f.connect(), &req).unwrap();
        f.join();
        let t = f.conn(0).text();
        assert!(
            t.contains("\r\nHost: my.name\r\n") && !has(&t, "localhost"),
            "{t:?}"
        );
    }
}
