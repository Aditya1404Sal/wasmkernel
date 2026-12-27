// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! One HTTP/1.1 exchange with a program in a sandbox, over a stream to its port: the caller's
//! request out, then the program's answer, which is untrusted guest output: read strictly, every
//! part bounded, and never past the deadline.

use std::io::{self, Read, Write};
use std::time::{Duration, Instant};

use wasmkernel_sandbox::SandboxStream;

/// The most body bytes an answer carries; the rest is cut and the answer marked truncated.
pub const HTTP_BODY_CAP: usize = 8 << 20;
/// The timeout of a call that names none.
pub const HTTP_TIMEOUT: Duration = Duration::from_secs(30);

/// One request to a program in a sandbox.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpCall {
    pub port: u16,
    /// 1 to 16 letters A-Z.
    pub method: String,
    /// The request target: visible ASCII from `/`.
    pub path: String,
    /// Sent after `Host`, in order; never `Host`, `Content-Length`, `Transfer-Encoding` or
    /// `Connection`, which the exchange writes itself.
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
    /// For the connect and the exchange together.
    pub timeout: Duration,
}

impl Default for HttpCall {
    /// `GET /` on port 8080 within 30 s.
    fn default() -> HttpCall {
        HttpCall {
            port: 8080,
            method: "GET".into(),
            path: "/".into(),
            headers: Vec::new(),
            body: Vec::new(),
            timeout: HTTP_TIMEOUT,
        }
    }
}

/// The program's answer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpAnswer {
    pub status: u16,
    /// As the program sent them; a value that is not UTF-8 is shown with U+FFFD.
    pub headers: Vec<(String, String)>,
    pub body: Vec<u8>,
    /// The body is not all of it: cut at the cap, or ended by the deadline or an early close.
    pub truncated: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GuestHttpError {
    /// The call breaks a rule of `check`; nothing was sent.
    BadCall(String),
    /// The deadline came before the answer's full head.
    TimedOut,
    /// The answer is not HTTP/1.x, or breaks a bound or a framing rule.
    BadResponse(String),
}

/// The most bytes of an answer's head, its interim answers included, and of chunked trailers.
const HEAD_CAP: usize = 64 << 10;
/// The most header lines in one head.
const MAX_HEADERS: usize = 100;
/// The most bytes of a chunk-size line, its extensions included.
const CHUNK_LINE_CAP: usize = 4096;
/// The most hex digits of a chunk size: a u64.
const MAX_SIZE_DIGITS: usize = 16;
/// The most bytes one read asks for.
const READ_SIZE: usize = 16 << 10;
const MAX_METHOD: usize = 16;
/// The request headers the exchange writes itself.
const RESERVED: [&str; 4] = ["host", "content-length", "transfer-encoding", "connection"];

/// The caller's part of the request: the method, the path and each header, as `HttpCall`
/// describes them; the text says what is wrong.
pub fn check(call: &HttpCall) -> Result<(), String> {
    let method = call.method.as_bytes();
    if method.is_empty() || method.len() > MAX_METHOD || !method.iter().all(u8::is_ascii_uppercase)
    {
        return Err(format!(
            "bad method {:?}: use 1 to {MAX_METHOD} letters A-Z",
            call.method
        ));
    }
    if !call.path.starts_with('/') || !call.path.bytes().all(|b| b.is_ascii_graphic()) {
        return Err(format!(
            "bad path {:?}: it starts with / and has only visible ASCII (percent-encode the rest)",
            call.path
        ));
    }
    for (name, value) in &call.headers {
        if name.is_empty() || !name.bytes().all(is_token) {
            return Err(format!(
                "bad header name {name:?}: use the characters of an HTTP token"
            ));
        }
        if RESERVED.iter().any(|r| name.eq_ignore_ascii_case(r)) {
            return Err(format!("the header {name} is the server's to send"));
        }
        if value.bytes().any(|b| matches!(b, b'\r' | b'\n' | 0)) {
            return Err(format!("the value of header {name} has a CR, LF or NUL"));
        }
    }
    Ok(())
}

/// RFC 9110's tchar.
fn is_token(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b)
}

/// Sends `call` on `stream` and reads the answer, its body up to `cap` bytes. It checks the
/// deadline between reads and writes; a real stream must also wait no longer than `deadline`
/// in each one (`Bounded` does that).
pub fn exchange(
    stream: &mut (impl Read + Write),
    call: &HttpCall,
    deadline: Instant,
    cap: usize,
) -> Result<HttpAnswer, GuestHttpError> {
    check(call).map_err(GuestHttpError::BadCall)?;
    let sent = send(stream, call, deadline);
    if sent
        .as_ref()
        .is_err_and(|e| e.kind() == io::ErrorKind::TimedOut)
    {
        return Err(GuestHttpError::TimedOut);
    }
    let mut answer = Answer {
        stream,
        deadline,
        buf: Vec::new(),
        at: 0,
    };
    // A program may answer before it has read the whole request, then close.
    let head = answer.head().map_err(|e| match (e, &sent) {
        (GuestHttpError::BadResponse(why), Err(write)) => {
            bad(format!("{why} (the request was not all sent: {write})"))
        }
        (e, _) => e,
    })?;
    let (body, truncated) = match framing(&call.method, &head)? {
        Framing::Empty => (Vec::new(), false),
        Framing::Length(n) => answer.counted(n, cap),
        Framing::Chunked => answer.chunked(cap)?,
        Framing::ToClose => answer.until_close(cap),
    };
    Ok(HttpAnswer {
        status: head.status,
        headers: head.headers,
        body,
        truncated,
    })
}

fn bad(why: impl Into<String>) -> GuestHttpError {
    GuestHttpError::BadResponse(why.into())
}

/// The request line, `Host`, the caller's headers, `Content-Length`, `Connection: close`, the
/// body.
fn send(stream: &mut impl Write, call: &HttpCall, deadline: Instant) -> io::Result<()> {
    let mut head = format!(
        "{} {} HTTP/1.1\r\nHost: 127.0.0.1:{}\r\n",
        call.method, call.path, call.port
    );
    for (name, value) in &call.headers {
        head.push_str(&format!("{name}: {value}\r\n"));
    }
    head.push_str(&format!(
        "Content-Length: {}\r\nConnection: close\r\n\r\n",
        call.body.len()
    ));
    write_by(stream, head.as_bytes(), deadline)?;
    write_by(stream, &call.body, deadline)
}

/// `write_all`, ended with `TimedOut` at the deadline.
fn write_by(stream: &mut impl Write, mut bytes: &[u8], deadline: Instant) -> io::Result<()> {
    while !bytes.is_empty() {
        if Instant::now() >= deadline {
            return Err(io::ErrorKind::TimedOut.into());
        }
        match stream.write(bytes) {
            Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
            Ok(n) => bytes = &bytes[n.min(bytes.len())..],
            Err(e) if again(&e) => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// A read or write that stopped waiting: the deadline decides whether to try again.
fn again(e: &io::Error) -> bool {
    matches!(
        e.kind(),
        io::ErrorKind::Interrupted | io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
    )
}

struct Head {
    status: u16,
    headers: Vec<(String, String)>,
}

/// Where the body ends.
enum Framing {
    Empty,
    Length(u64),
    Chunked,
    ToClose,
}

/// Why no more bytes come.
enum End {
    Closed,
    /// The deadline passed.
    Late,
    Failed(io::Error),
}

/// The answer as it is read: `buf[at..]` holds the bytes read and not yet used.
struct Answer<'a, S> {
    stream: &'a mut S,
    deadline: Instant,
    buf: Vec<u8>,
    at: usize,
}

impl<S: Read> Answer<'_, S> {
    /// Reads more bytes after the unused ones, which move to the front; how many.
    fn fill(&mut self) -> Result<usize, End> {
        self.buf.drain(..self.at);
        self.at = 0;
        let len = self.buf.len();
        loop {
            if Instant::now() >= self.deadline {
                return Err(End::Late);
            }
            self.buf.resize(len + READ_SIZE, 0);
            let read = self.stream.read(&mut self.buf[len..]);
            let n = *read.as_ref().unwrap_or(&0);
            self.buf.truncate(len + n.min(READ_SIZE));
            match read {
                Ok(0) => return Err(End::Closed),
                Ok(n) => return Ok(n.min(READ_SIZE)),
                Err(e) if again(&e) => {}
                Err(e) => return Err(End::Failed(e)),
            }
        }
    }

    /// The final answer's head; interim (1xx) answers before it are skipped. The head is parsed
    /// whenever a line ends, so a stream that is not HTTP is refused at its first line.
    fn head(&mut self) -> Result<Head, GuestHttpError> {
        // The bytes of the interim answers skipped.
        let mut used = 0;
        let mut look = true;
        loop {
            let unused = self.buf.len() - self.at;
            if look || used + unused >= HEAD_CAP {
                if let Some((n, head)) = parse_head(&self.buf[self.at..])? {
                    used += n;
                    if used > HEAD_CAP {
                        return Err(bad(format!("its head is over {HEAD_CAP} bytes")));
                    }
                    self.at += n;
                    match head.status {
                        101 => return Err(bad("it switched protocols (101)")),
                        100..=199 => continue,
                        200..=599 => return Ok(head),
                        s => return Err(bad(format!("its status {s} is outside 100 to 599"))),
                    }
                }
                if used + unused >= HEAD_CAP {
                    return Err(bad(format!("its head is over {HEAD_CAP} bytes")));
                }
            }
            match self.fill() {
                Ok(n) => look = self.buf[self.buf.len() - n..].contains(&b'\n'),
                Err(End::Late) => return Err(GuestHttpError::TimedOut),
                Err(End::Closed) if used == 0 && self.buf.is_empty() => {
                    return Err(bad("the connection closed before any answer"));
                }
                Err(End::Closed) => return Err(bad("the connection closed in its head")),
                Err(End::Failed(e)) => return Err(bad(format!("reading it failed: {e}"))),
            }
        }
    }

    /// A body of `n` bytes, cut at `cap`.
    fn counted(&mut self, n: u64, cap: usize) -> (Vec<u8>, bool) {
        let mut body = Vec::new();
        let whole = self.copy(&mut body, n.min(cap as u64)).is_ok();
        (body, !whole || n > cap as u64)
    }

    /// A body that ends at the close, cut at `cap`.
    fn until_close(&mut self, cap: usize) -> (Vec<u8>, bool) {
        let mut body = Vec::new();
        loop {
            let unused = &self.buf[self.at..];
            let k = unused.len().min(cap.saturating_add(1) - body.len());
            body.extend_from_slice(&unused[..k]);
            self.at += k;
            if body.len() > cap {
                body.truncate(cap);
                return (body, true);
            }
            match self.fill() {
                Ok(_) => {}
                Err(End::Closed) => return (body, false),
                Err(_) => return (body, true),
            }
        }
    }

    /// A chunked body, cut at `cap` decoded bytes; the trailers are read and dropped.
    fn chunked(&mut self, cap: usize) -> Result<(Vec<u8>, bool), GuestHttpError> {
        let mut body = Vec::new();
        loop {
            let Some(line) = self.line(CHUNK_LINE_CAP, "a chunk-size line")? else {
                return Ok((body, true));
            };
            let size = chunk_size(&line)?;
            if size == 0 {
                break;
            }
            let room = (cap - body.len()) as u64;
            if size > room {
                let _ = self.copy(&mut body, room);
                return Ok((body, true));
            }
            if self.copy(&mut body, size).is_err() || !self.crlf()? {
                return Ok((body, true));
            }
        }
        let mut used = 0;
        loop {
            let Some(line) = self.line(HEAD_CAP, "a trailer line")? else {
                return Ok((body, true));
            };
            if line.is_empty() {
                return Ok((body, false));
            }
            used += line.len() + 2;
            if used > HEAD_CAP {
                return Err(bad(format!("its trailers are over {HEAD_CAP} bytes")));
            }
        }
    }

    /// Moves the next `n` bytes into `out`; `Err` when the stream ends first.
    fn copy(&mut self, out: &mut Vec<u8>, mut n: u64) -> Result<(), End> {
        while n > 0 {
            if self.at == self.buf.len() {
                self.fill()?;
            }
            let unused = &self.buf[self.at..];
            let k = unused.len().min(usize::try_from(n).unwrap_or(usize::MAX));
            out.extend_from_slice(&unused[..k]);
            self.at += k;
            n -= k as u64;
        }
        Ok(())
    }

    /// The CRLF after a chunk's data; false when the stream ends first.
    fn crlf(&mut self) -> Result<bool, GuestHttpError> {
        while self.buf.len() - self.at < 2 {
            if self.fill().is_err() {
                return Ok(false);
            }
        }
        if self.buf[self.at..self.at + 2] != *b"\r\n" {
            return Err(bad("a chunk's data does not end with CRLF"));
        }
        self.at += 2;
        Ok(true)
    }

    /// The next line without its CRLF, of at most `max` bytes; None when the stream ends first.
    fn line(&mut self, max: usize, what: &str) -> Result<Option<Vec<u8>>, GuestHttpError> {
        // Bytes already searched for the LF.
        let mut seen = 0;
        loop {
            let unused = &self.buf[self.at..];
            if let Some(i) = unused[seen..].iter().position(|&b| b == b'\n') {
                let lf = seen + i;
                if lf == 0 || unused[lf - 1] != b'\r' {
                    return Err(bad(format!("{what} ends without CR")));
                }
                if lf - 1 > max {
                    return Err(bad(format!("{what} is over {max} bytes")));
                }
                let line = unused[..lf - 1].to_vec();
                self.at += lf + 1;
                return Ok(Some(line));
            }
            if unused.len() > max.saturating_add(1) {
                return Err(bad(format!("{what} is over {max} bytes")));
            }
            seen = unused.len();
            if self.fill().is_err() {
                return Ok(None);
            }
        }
    }
}

/// The head at the start of `bytes` and its length; None while it is not all there.
fn parse_head(bytes: &[u8]) -> Result<Option<(usize, Head)>, GuestHttpError> {
    let mut headers = [httparse::EMPTY_HEADER; MAX_HEADERS];
    let mut parsed = httparse::Response::new(&mut headers);
    let n = match parsed.parse(bytes) {
        Ok(httparse::Status::Complete(n)) => n,
        Ok(httparse::Status::Partial) => return Ok(None),
        Err(httparse::Error::TooManyHeaders) => {
            return Err(bad(format!("its head has more than {MAX_HEADERS} headers")));
        }
        Err(e) => return Err(bad(format!("its head does not parse: {e}"))),
    };
    let headers = parsed
        .headers
        .iter()
        .map(|h| {
            let value = String::from_utf8_lossy(h.value).into_owned();
            (h.name.to_string(), value)
        })
        .collect();
    let status = parsed.code.unwrap_or(0);
    Ok(Some((n, Head { status, headers })))
}

/// Where the body ends (RFC 9112, 6.3). A length that can be read two ways is refused.
fn framing(method: &str, head: &Head) -> Result<Framing, GuestHttpError> {
    let mut length = None;
    let mut codings = Vec::new();
    for (name, value) in &head.headers {
        let value = value.trim_matches([' ', '\t']);
        if name.eq_ignore_ascii_case("content-length") {
            let n = match value.parse::<u64>() {
                Ok(n) if value.bytes().all(|b| b.is_ascii_digit()) => n,
                _ => return Err(bad(format!("its content-length {value:?} is not a length"))),
            };
            if length.is_some_and(|l| l != n) {
                return Err(bad("it has two different content-lengths"));
            }
            length = Some(n);
        } else if name.eq_ignore_ascii_case("transfer-encoding") {
            let parts = value.split(',').map(|c| c.trim_matches([' ', '\t']));
            codings.extend(parts.map(str::to_ascii_lowercase));
        }
    }
    if !codings.is_empty() {
        if length.is_some() {
            return Err(bad("it has both a content-length and a transfer-encoding"));
        }
        if codings != ["chunked"] {
            let codings = codings.join(", ");
            return Err(bad(format!(
                "its transfer-encoding {codings:?} is not chunked alone"
            )));
        }
    }
    if method == "HEAD" || matches!(head.status, 204 | 304) {
        return Ok(Framing::Empty);
    }
    Ok(match length {
        _ if !codings.is_empty() => Framing::Chunked,
        Some(n) => Framing::Length(n),
        None => Framing::ToClose,
    })
}

/// A chunk-size line's size: 1 to 16 hex digits, then nothing, or extensions after a `;`.
fn chunk_size(line: &[u8]) -> Result<u64, GuestHttpError> {
    let digits = line.iter().take_while(|b| b.is_ascii_hexdigit()).count();
    let (hex, rest) = line.split_at(digits);
    let ext = rest
        .iter()
        .position(|b| !matches!(b, b' ' | b'\t'))
        .map_or(&[][..], |i| &rest[i..]);
    let ext_ok = rest.is_empty()
        || (ext.first() == Some(&b';')
            && ext.iter().all(|&b| b == b'\t' || (b >= b' ' && b != 0x7f)));
    let size = std::str::from_utf8(hex)
        .ok()
        .filter(|_| (1..=MAX_SIZE_DIGITS).contains(&digits) && ext_ok)
        .and_then(|hex| u64::from_str_radix(hex, 16).ok());
    size.ok_or_else(|| {
        let shown = String::from_utf8_lossy(&line[..line.len().min(40)]);
        bad(format!("bad chunk-size line {shown:?}"))
    })
}

/// A sandbox stream whose every read and write waits at most until `deadline`.
pub struct Bounded<'a> {
    stream: &'a mut SandboxStream,
    deadline: Instant,
}

impl<'a> Bounded<'a> {
    pub fn new(stream: &'a mut SandboxStream, deadline: Instant) -> Bounded<'a> {
        Bounded { stream, deadline }
    }

    /// The time left; `TimedOut` once it is gone.
    fn left(&self) -> io::Result<Duration> {
        let left = self.deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(io::ErrorKind::TimedOut.into());
        }
        Ok(left)
    }
}

impl Read for Bounded<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.stream.set_read_timeout(Some(self.left()?))?;
        self.stream.read(buf)
    }
}

impl Write for Bounded<'_> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.stream.set_write_timeout(Some(self.left()?))?;
        self.stream.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.stream.flush()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    /// How long a silent or trickling peer waits in one read or write.
    const PAUSE: Duration = Duration::from_millis(5);
    const MIB: usize = 1 << 20;

    /// What the peer does once its answer is given out.
    #[derive(Clone, Copy, Debug)]
    enum Then {
        Close,
        /// Fails each read after a pause, as a stream with a read timeout does.
        Silent,
        /// One more byte after each pause, for ever.
        Trickle,
    }

    /// A program in memory: it keeps what the exchange writes and gives `answer` out `step`
    /// bytes per read.
    struct Peer {
        sent: Vec<u8>,
        answer: Vec<u8>,
        at: usize,
        step: usize,
        then: Then,
        /// It takes one byte per write, after a pause.
        slow_reader: bool,
    }

    fn peer(answer: &[u8], then: Then) -> Peer {
        Peer {
            sent: Vec::new(),
            answer: answer.to_vec(),
            at: 0,
            step: 7,
            then,
            slow_reader: false,
        }
    }

    impl Read for Peer {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            if self.at < self.answer.len() {
                let n = buf.len().min(self.step).min(self.answer.len() - self.at);
                buf[..n].copy_from_slice(&self.answer[self.at..self.at + n]);
                self.at += n;
                return Ok(n);
            }
            match self.then {
                Then::Close => Ok(0),
                Then::Silent => {
                    thread::sleep(PAUSE);
                    Err(io::ErrorKind::TimedOut.into())
                }
                Then::Trickle => {
                    thread::sleep(PAUSE);
                    buf[0] = b'x';
                    Ok(1)
                }
            }
        }
    }

    impl Write for Peer {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            let n = match self.slow_reader {
                true => {
                    thread::sleep(PAUSE);
                    buf.len().min(1)
                }
                false => buf.len(),
            };
            self.sent.extend_from_slice(&buf[..n]);
            Ok(n)
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn soon() -> Instant {
        Instant::now() + Duration::from_secs(10)
    }

    /// `GET /` answered by `answer`, then `then`.
    fn get(answer: &[u8], then: Then) -> Result<HttpAnswer, GuestHttpError> {
        exchange(&mut peer(answer, then), &HttpCall::default(), soon(), MIB)
    }

    fn h(name: &str, value: &str) -> (String, String) {
        (name.into(), value.into())
    }

    #[track_caller]
    fn bad_response(r: Result<HttpAnswer, GuestHttpError>, case: &str) {
        assert!(
            matches!(r, Err(GuestHttpError::BadResponse(_))),
            "{case}: {r:?}"
        );
    }

    #[test]
    fn content_length_body() {
        let mut p = peer(
            b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 5\r\n\r\nhello, and more",
            Then::Silent,
        );
        let a = exchange(&mut p, &HttpCall::default(), soon(), MIB).unwrap();
        let headers = vec![h("Content-Type", "text/plain"), h("Content-Length", "5")];
        let want = HttpAnswer {
            status: 200,
            headers,
            body: b"hello".to_vec(),
            truncated: false,
        };
        assert_eq!(a, want);
        let request = b"GET / HTTP/1.1\r\nHost: 127.0.0.1:8080\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";
        assert_eq!(
            String::from_utf8_lossy(&p.sent),
            String::from_utf8_lossy(request)
        );
        // An early close: what came, marked truncated.
        let a = get(
            b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nhello",
            Then::Close,
        )
        .unwrap();
        assert_eq!((a.body.as_slice(), a.truncated), (&b"hello"[..], true));
        // Two equal lengths are one.
        let a = get(
            b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\ncontent-length: 3\r\n\r\nabc",
            Then::Silent,
        );
        assert_eq!(a.unwrap().body, b"abc");
    }

    #[test]
    fn the_request_carries_the_callers_method_path_headers_and_body() {
        let call = HttpCall {
            port: 9000,
            method: "POST".into(),
            path: "/hook?x=1&y=%20".into(),
            headers: vec![h("X-Token", "a b\tc"), h("Accept", "*/*")],
            body: b"{\"n\":1}".to_vec(),
            ..HttpCall::default()
        };
        let mut p = peer(
            b"HTTP/1.1 201 Created\r\nContent-Length: 0\r\n\r\n",
            Then::Silent,
        );
        let a = exchange(&mut p, &call, soon(), MIB).unwrap();
        assert_eq!((a.status, a.body.len(), a.truncated), (201, 0, false));
        let request = "POST /hook?x=1&y=%20 HTTP/1.1\r\nHost: 127.0.0.1:9000\r\nX-Token: a b\tc\r\n\
                       Accept: */*\r\nContent-Length: 7\r\nConnection: close\r\n\r\n{\"n\":1}";
        assert_eq!(String::from_utf8_lossy(&p.sent), request);
    }

    #[test]
    fn chunked_body() {
        let a = get(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n7;name=\"v\"\r\n, world\r\nA \t;x\r\n0123456789\r\n0\r\nX-Trailer: t\r\n\r\n",
            Then::Silent,
        )
        .unwrap();
        assert_eq!(String::from_utf8_lossy(&a.body), "hello, world0123456789");
        assert_eq!((a.status, a.truncated), (200, false));
        assert_eq!(a.headers, [h("Transfer-Encoding", "chunked")]);
        // An early close: what came, marked truncated.
        let a = get(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: Chunked\r\n\r\n5\r\nhello\r\n",
            Then::Close,
        )
        .unwrap();
        assert_eq!((a.body.as_slice(), a.truncated), (&b"hello"[..], true));
    }

    #[test]
    fn a_bad_chunked_body_is_bad_response() {
        let long_extension = format!("5;{}\r\nhello\r\n0\r\n\r\n", "x".repeat(5000));
        let long_trailers = format!("0\r\n{}\r\n", "X-T: y\r\n".repeat(10_000));
        let cases: [(&str, &[u8]); 10] = [
            ("not hex", b"g\r\n"),
            ("no size", b"\r\nhello\r\n"),
            ("a space and no ;", b"5 \r\nhello\r\n0\r\n\r\n"),
            ("17 digits", b"00000000000000005\r\nhello\r\n0\r\n\r\n"),
            ("a bare LF", b"5\nhello\r\n0\r\n\r\n"),
            ("no CRLF after the data", b"5\r\nhelloXX0\r\n\r\n"),
            ("a NUL in an extension", b"5;a\x00\r\nhello\r\n0\r\n\r\n"),
            ("a sign", b"+5\r\nhello\r\n0\r\n\r\n"),
            ("a long extension", long_extension.as_bytes()),
            ("long trailers", long_trailers.as_bytes()),
        ];
        for (case, body) in cases {
            let head = &b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"[..];
            let mut p = peer(&[head, body].concat(), Then::Close);
            p.step = 4096;
            bad_response(exchange(&mut p, &HttpCall::default(), soon(), MIB), case);
        }
    }

    #[test]
    fn conflicting_lengths_are_bad_response() {
        for (case, head) in [
            ("two lengths", "Content-Length: 3\r\nContent-Length: 4"),
            (
                "length and chunked",
                "Content-Length: 3\r\nTransfer-Encoding: chunked",
            ),
            (
                "chunked and length",
                "Transfer-Encoding: chunked\r\nContent-Length: 3",
            ),
            ("another coding", "Transfer-Encoding: gzip"),
            ("chunked last", "Transfer-Encoding: gzip, chunked"),
            (
                "chunked twice",
                "Transfer-Encoding: chunked\r\nTransfer-Encoding: chunked",
            ),
            ("a negative length", "Content-Length: -1"),
            ("not a number", "Content-Length: 3a"),
            ("a list", "Content-Length: 3, 3"),
            ("too large", "Content-Length: 99999999999999999999999"),
        ] {
            let answer = format!("HTTP/1.1 200 OK\r\n{head}\r\n\r\nabc");
            bad_response(get(answer.as_bytes(), Then::Close), case);
        }
    }

    #[test]
    fn close_delimited_body() {
        let a = get(
            b"HTTP/1.0 200 OK\r\nServer: x\r\n\r\nall of it,\r\nup to the close",
            Then::Close,
        )
        .unwrap();
        assert_eq!(
            String::from_utf8_lossy(&a.body),
            "all of it,\r\nup to the close"
        );
        assert_eq!((a.status, a.truncated), (200, false));
        assert_eq!(a.headers, [h("Server", "x")]);
    }

    #[test]
    fn no_body_after_head_204_and_304() {
        let head = HttpCall {
            method: "HEAD".into(),
            ..HttpCall::default()
        };
        let mut p = peer(
            b"HTTP/1.1 200 OK\r\nContent-Length: 99\r\n\r\n",
            Then::Silent,
        );
        let a = exchange(&mut p, &head, soon(), MIB).unwrap();
        assert_eq!((a.body.len(), a.truncated), (0, false));
        for status in ["204 No Content", "304 Not Modified"] {
            let answer = format!("HTTP/1.1 {status}\r\nContent-Length: 9\r\n\r\n");
            let a = get(answer.as_bytes(), Then::Silent).unwrap();
            assert_eq!((a.body.len(), a.truncated), (0, false), "{status}");
        }
    }

    #[test]
    fn an_interim_answer_is_skipped_and_a_protocol_switch_is_refused() {
        let a = get(
            b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok",
            Then::Silent,
        )
        .unwrap();
        assert_eq!((a.status, a.body.as_slice()), (200, &b"ok"[..]));
        assert_eq!(a.headers, [h("Content-Length", "2")]);
        bad_response(
            get(
                b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: x\r\n\r\n",
                Then::Silent,
            ),
            "101",
        );
    }

    #[test]
    fn a_peer_that_never_closes_ends_at_the_deadline() {
        let wait = Duration::from_millis(300);
        let timed = |answer: &[u8], then: Then| {
            let started = Instant::now();
            let r = exchange(
                &mut peer(answer, then),
                &HttpCall::default(),
                started + wait,
                MIB,
            );
            let took = started.elapsed();
            assert!(
                took >= wait && took < wait + Duration::from_secs(2),
                "{then:?}: {took:?}"
            );
            r
        };
        for then in [Then::Silent, Then::Trickle] {
            // A body that does not end: the answer so far, truncated.
            for answer in [
                &b"HTTP/1.1 200 OK\r\n\r\nstart"[..],
                b"HTTP/1.1 200 OK\r\nContent-Length: 100000\r\n\r\nstart",
                b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nffff\r\nstart",
            ] {
                let a = timed(answer, then).unwrap();
                assert!(a.truncated && a.body.starts_with(b"start"), "{a:?}");
                assert_eq!(a.status, 200);
            }
            // A head that does not end, or no answer at all.
            for answer in [&b"HTTP/1.1 200 OK\r\nX-Slow: "[..], b""] {
                assert_eq!(timed(answer, then).unwrap_err(), GuestHttpError::TimedOut);
            }
        }
        // A program that reads the request a byte at a time.
        let started = Instant::now();
        let mut p = peer(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n", Then::Close);
        p.slow_reader = true;
        let call = HttpCall {
            method: "PUT".into(),
            body: vec![b'b'; 10_000],
            ..HttpCall::default()
        };
        let e = exchange(&mut p, &call, started + wait, MIB).unwrap_err();
        assert_eq!(e, GuestHttpError::TimedOut);
        assert!(started.elapsed() < wait + Duration::from_secs(2));
    }

    #[test]
    fn the_cap_truncates() {
        let cap = 10;
        let cut = |answer: &[u8], then: Then| {
            let started = Instant::now();
            let a = exchange(&mut peer(answer, then), &HttpCall::default(), soon(), cap).unwrap();
            // It stops at the cap: it waits for neither more bytes nor the close.
            assert!(started.elapsed() < Duration::from_secs(2));
            (String::from_utf8_lossy(&a.body).into_owned(), a.truncated)
        };
        let full = |body: &str, truncated| (body.to_string(), truncated);
        let ten = "0123456789";
        let length = |n: usize, body: &str| {
            format!("HTTP/1.1 200 OK\r\nContent-Length: {n}\r\n\r\n{body}").into_bytes()
        };
        assert_eq!(
            cut(&length(20, "0123456789abcdefghij"), Then::Silent),
            full(ten, true)
        );
        assert_eq!(cut(&length(10, ten), Then::Silent), full(ten, false));
        let to_close = |body: &str| format!("HTTP/1.1 200 OK\r\n\r\n{body}").into_bytes();
        assert_eq!(
            cut(&to_close("0123456789abc"), Then::Silent),
            full(ten, true)
        );
        assert_eq!(cut(&to_close(ten), Then::Close), full(ten, false));
        let chunked = |chunks: &str| {
            format!("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n{chunks}").into_bytes()
        };
        let giant = chunked("ffffffffffffffff\r\n0123456789abcdef");
        assert_eq!(cut(&giant, Then::Silent), full(ten, true));
        let over = chunked("6\r\n012345\r\n6\r\n6789ab\r\n0\r\n\r\n");
        assert_eq!(cut(&over, Then::Silent), full(ten, true));
        let exact = chunked("5\r\n01234\r\n5\r\n56789\r\n0\r\n\r\n");
        assert_eq!(cut(&exact, Then::Silent), full(ten, false));
    }

    #[test]
    fn a_header_with_cr_lf_is_refused() {
        let refused = |call: HttpCall, case: &str| {
            let mut p = peer(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n", Then::Close);
            let e = exchange(&mut p, &call, soon(), MIB).unwrap_err();
            assert!(matches!(e, GuestHttpError::BadCall(_)), "{case}: {e:?}");
            assert!(p.sent.is_empty(), "{case}");
            let why = check(&call).unwrap_err();
            assert_eq!(e, GuestHttpError::BadCall(why));
        };
        let header = |name: &str, value: &str| HttpCall {
            headers: vec![h("X-Ok", "1"), h(name, value)],
            ..HttpCall::default()
        };
        refused(header("X-A", "1\r\nX-Injected: 2"), "CR LF in a value");
        refused(header("X-A", "1\n"), "LF in a value");
        refused(header("X-A", "1\r"), "CR in a value");
        refused(header("X-A", "1\0"), "NUL in a value");
        refused(header("X-A\r\nX-B", "1"), "CR LF in a name");
        refused(header("X A", "1"), "a space in a name");
        refused(header("X-A:", "1"), "a colon in a name");
        refused(header("", "1"), "an empty name");
        for reserved in ["Host", "content-length", "Transfer-Encoding", "CONNECTION"] {
            refused(header(reserved, "x"), reserved);
        }
        let method = |m: &str| HttpCall {
            method: m.into(),
            ..HttpCall::default()
        };
        for m in ["", "get", "GE T", "G\r\nX", "ABCDEFGHIJKLMNOPQ"] {
            refused(method(m), m);
        }
        let path = |p: &str| HttpCall {
            path: p.into(),
            ..HttpCall::default()
        };
        for p in ["", "x", "/a b", "/a\r\nX: y", "/\u{e9}", "/a\tb"] {
            refused(path(p), p);
        }
        let e = check(&header("X-A", "1\r\n")).unwrap_err();
        assert!(e.contains("X-A"), "{e}");
        // What may pass.
        assert_eq!(check(&header("X-Mixed_Name.v2", "a\tb \u{e9}")), Ok(()));
        assert_eq!(check(&method("ABCDEFGHIJKLMNOP")), Ok(()));
        assert_eq!(check(&path("/a/b?c=%0D%0A#d")), Ok(()));
    }

    #[test]
    fn a_bad_status_line_is_bad_response() {
        for (case, answer) in [
            ("HTTP/2", &b"HTTP/2 200 OK\r\n\r\n"[..]),
            ("4 digits", b"HTTP/1.1 2000 OK\r\n\r\n"),
            ("no code", b"HTTP/1.1 OK\r\n\r\n"),
            ("another protocol", b"SSH-2.0-OpenSSH_9.6\r\n"),
            ("over 599", b"HTTP/1.1 600 Odd\r\n\r\n"),
            ("under 100", b"HTTP/1.1 099 Odd\r\n\r\n"),
            ("bytes", b"\x00\x01\x02\n"),
            ("a closed head", b"HTTP/1.1 200 OK\r\nX: y"),
            ("nothing", b""),
            ("a folded header", b"HTTP/1.1 200 OK\r\nX: a\r\n b\r\n\r\n"),
        ] {
            bad_response(get(answer, Then::Close), case);
        }
        // The garbage is found at its first line: no wait for a head that never comes.
        let started = Instant::now();
        bad_response(get(b"SSH-2.0-OpenSSH_9.6\r\n", Then::Silent), "a banner");
        assert!(started.elapsed() < Duration::from_secs(2));
    }

    #[test]
    fn a_head_over_its_bounds_is_bad_response() {
        let big = format!("HTTP/1.1 200 OK\r\nX-Big: {}\r\n\r\n", "a".repeat(70_000));
        let mut p = peer(big.as_bytes(), Then::Silent);
        p.step = 16 << 10;
        bad_response(exchange(&mut p, &HttpCall::default(), soon(), MIB), "70 KB");
        let many = format!("HTTP/1.1 200 OK\r\n{}\r\n", "X-H: 1\r\n".repeat(200));
        bad_response(get(many.as_bytes(), Then::Silent), "200 headers");
        // Interim answers count against the head's bound too.
        let interim = "HTTP/1.1 100 Continue\r\n\r\n".repeat(3000);
        let mut p = peer(interim.as_bytes(), Then::Silent);
        p.step = 16 << 10;
        bad_response(
            exchange(&mut p, &HttpCall::default(), soon(), MIB),
            "interim",
        );
    }

    #[test]
    fn a_header_value_that_is_not_utf8_is_shown_replaced() {
        let a = get(
            b"HTTP/1.1 200 OK\r\nX-Raw: a\xffb\r\nContent-Length: 0\r\n\r\n",
            Then::Silent,
        );
        assert_eq!(
            a.unwrap().headers,
            [h("X-Raw", "a\u{fffd}b"), h("Content-Length", "0")]
        );
    }
}
