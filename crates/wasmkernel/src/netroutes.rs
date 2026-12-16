// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Node's fetchRoutes (js/core/net-fetch.ts): a backend wrapper whose names (198.51.100.N) are
//! answered on port 80 by host code or a base URL, GET and HEAD in order, each connection on a
//! `net-route` thread of its own; other ports go to the inner backend by name.

use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::io::{self, BufRead, BufReader, Read};
use std::net::{Ipv4Addr, SocketAddrV4};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering::AcqRel, Ordering::Acquire};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::Instant;

use flate2::read::{DeflateDecoder, MultiGzDecoder, ZlibDecoder};

use crate::cpu::panic_text;
use crate::disk::Log;
use crate::http::{self, HttpConfig};
use crate::netloop::{EventSink, LoopBackend};
use crate::netstack::{Backend, ConnId, Event, FlowId, LookupError, NetError, QueryId, escape};

/// The routed addresses' network: route N (from 1) is 198.51.100.N.
pub(crate) const ROUTE_NET: Ipv4Addr = Ipv4Addr::new(198, 51, 100, 0);
pub(crate) const MAX_ROUTES: usize = 254;
/// Unparsed request bytes without a blank line past this are 431.
pub(crate) const MAX_HEAD: usize = 16 * 1024;
/// Connections served at once: one thread each.
pub(crate) const MAX_SERVED: usize = 64;
/// The most bytes of one body read, and of one `Data`.
const CHUNK: usize = 64 * 1024;

/// Request headers a string route forwards.
const FORWARD_HEADERS: [&str; 4] = ["range", "if-range", "if-modified-since", "if-none-match"];
/// Response headers copied into the answer, in this order, besides the length and framing.
const COPY_HEADERS: [&str; 5] = [
    "Content-Range",
    "ETag",
    "Last-Modified",
    "Accept-Ranges",
    "Content-Type",
];
/// Guest headers a handler does not get.
const HOP_HEADERS: [&str; 8] = [
    "host",
    "connection",
    "keep-alive",
    "transfer-encoding",
    "content-length",
    "upgrade",
    "proxy-connection",
    "te",
];

/// Node's reason table; "" for another status.
fn reason(status: u16) -> &'static str {
    match status {
        200 => "OK",
        204 => "No Content",
        206 => "Partial Content",
        301 => "Moved Permanently",
        302 => "Found",
        304 => "Not Modified",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        416 => "Range Not Satisfiable",
        431 => "Request Header Fields Too Large",
        500 => "Internal Server Error",
        502 => "Bad Gateway",
        503 => "Service Unavailable",
        _ => "",
    }
}

/// What answers a routed name: a base URL its requests go to, or host code.
#[derive(Clone)]
pub enum FetchRoute {
    /// `http://NAME/PATH?Q` is fetched from `BASE/PATH?Q` (trailing `/` of BASE dropped).
    Base(String),
    Handler(RouteHandler),
}

/// Host code that answers a routed request on a thread of its own; `Err` is a 503. The machine
/// keeps it: one that calls the machine holds a `WeakMachine`.
pub type RouteHandler = Arc<dyn Fn(RouteRequest) -> Result<RouteResponse, String> + Send + Sync>;

impl fmt::Debug for FetchRoute {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FetchRoute::Base(url) => f.debug_tuple("Base").field(url).finish(),
            FetchRoute::Handler(_) => f.write_str("Handler"),
        }
    }
}

impl PartialEq for FetchRoute {
    fn eq(&self, o: &FetchRoute) -> bool {
        match (self, o) {
            (FetchRoute::Base(a), FetchRoute::Base(b)) => a == b,
            (FetchRoute::Handler(a), FetchRoute::Handler(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }
}

/// A guest's request as a handler sees it.
#[derive(Clone, Debug, PartialEq)]
pub struct RouteRequest {
    /// GET or HEAD.
    pub method: String,
    /// `http://NAME/PATH?Q`, NAME the route's name.
    pub url: String,
    /// Lower-case names, in the guest's order, without the hop-by-hop ones and `host`.
    pub headers: Vec<(String, String)>,
}

/// A handler's answer.
#[derive(Debug)]
pub struct RouteResponse {
    pub status: u16,
    /// Empty: Node's reason for the status.
    pub status_text: String,
    pub headers: Vec<(String, String)>,
    pub body: RouteBody,
}

/// `Bytes` goes with a Content-Length; `Reader` is chunked unless the headers give
/// `content-length` and no `content-encoding`.
pub enum RouteBody {
    Bytes(Vec<u8>),
    Reader(Box<dyn Read + Send>),
}

impl fmt::Debug for RouteBody {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RouteBody::Bytes(b) => write!(f, "Bytes({} bytes)", b.len()),
            RouteBody::Reader(_) => f.write_str("Reader"),
        }
    }
}

impl RouteResponse {
    /// `status` with `body` and no headers.
    pub fn new(status: u16, body: impl Into<Vec<u8>>) -> RouteResponse {
        RouteResponse {
            status,
            status_text: String::new(),
            headers: Vec::new(),
            body: RouteBody::Bytes(body.into()),
        }
    }

    /// Adds a header.
    pub fn header(mut self, k: &str, v: &str) -> RouteResponse {
        self.headers.push((k.to_string(), v.to_string()));
        self
    }
}

// --- Request heads (Node's parseHead and parse) ----------------------------------------

/// One parsed request head (Node's Req).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Req {
    pub method: String,
    pub path: String,
    pub headers: Vec<(String, String)>,
    /// The connection closes after this answer.
    pub close: bool,
    /// Answered with this status, nothing fetched: a bad request.
    pub status: Option<u16>,
}

impl Req {
    fn bad(method: String, status: u16) -> Req {
        Req {
            method,
            path: "/".into(),
            headers: Vec::new(),
            close: true,
            status: Some(status),
        }
    }

    /// The memory it holds while queued: its strings, plus a constant per header and request.
    fn held_bytes(&self) -> usize {
        const HEADER: usize = 64;
        let headers = self.headers.iter().map(|(n, v)| HEADER + n.len() + v.len());
        std::mem::size_of::<Req>() + self.method.len() + self.path.len() + headers.sum::<usize>()
    }
}

/// Node's parseHead: the head without its blank line, as Latin-1.
pub(crate) fn parse_head(head: &[u8]) -> Req {
    let text = latin1(head);
    let mut lines = text.split("\r\n");
    let mut words = lines.next().unwrap_or_default().split(' ');
    let method = words.next().unwrap_or_default().to_string();
    let target = words.next().unwrap_or_default();
    let version = words.next().unwrap_or_default();
    if words.next().is_some() || !matches!(version, "HTTP/1.0" | "HTTP/1.1") {
        return Req::bad(method, 400);
    }
    let mut headers = Vec::new();
    for l in lines {
        match l.find(':') {
            Some(i) if i > 0 => {
                let name = js_trim(&l[..i]).to_lowercase();
                headers.push((name, js_trim(&l[i + 1..]).to_string()));
            }
            _ => return Req::bad(method, 400),
        }
    }
    let get = |n: &str| {
        headers
            .iter()
            .find(|(k, _)| k == n)
            .map(|(_, v)| v.as_str())
    };
    let conn = get("connection").unwrap_or_default();
    let close = match version {
        "HTTP/1.0" => !conn.to_ascii_lowercase().contains("keep-alive"),
        _ => has_word(conn, "close"),
    };
    if method != "GET" && method != "HEAD" {
        return Req::bad(method, 405);
    }
    let te = get("transfer-encoding").is_some_and(|v| !v.is_empty());
    if te || js_number(get("content-length").unwrap_or_default()) > 0.0 {
        return Req::bad(method, 400);
    }
    // The absolute form (a proxy's request) keeps its path.
    let path = match after_scheme(target) {
        Some(rest) => rest.find('/').map_or("/", |i| &rest[i..]),
        None => target,
    };
    if !path.starts_with('/') {
        return Req::bad(method, 400);
    }
    Req {
        path: path.to_string(),
        method,
        headers,
        close,
        status: None,
    }
}

/// Node's parse(): the complete heads at the front of `text`, each with what it holds (`held_bytes`,
/// at least its bytes). A request that closes, or 431, sets `closing`; then `text` is dropped. A
/// whole head over `MAX_HEAD` is 431 too (Node parses it).
fn take_requests(text: &mut Vec<u8>, closing: &mut bool) -> Vec<(Req, usize)> {
    let mut out = Vec::new();
    let mut taken = 0;
    while !*closing {
        let (pairs, _) = text[taken..].as_chunks::<2>();
        taken += pairs.iter().take_while(|c| *c == b"\r\n").count() * 2;
        let rest = &text[taken..];
        let end = find(rest, b"\r\n\r\n");
        if end.unwrap_or(rest.len()) > MAX_HEAD {
            let bad = Req::bad("GET".into(), 431);
            let n = bad.held_bytes();
            out.push((bad, n));
            *closing = true;
            break;
        }
        let Some(i) = end else {
            break;
        };
        let req = parse_head(&rest[..i]);
        taken += i + 4;
        *closing = req.close;
        let n = req.held_bytes().max(i + 4);
        out.push((req, n));
    }
    if *closing {
        *text = Vec::new();
    } else {
        text.drain(..taken);
    }
    out
}

fn find(b: &[u8], what: &[u8]) -> Option<usize> {
    b.windows(what.len()).position(|w| w == what)
}

/// Each byte as the char of that code point, as Node's latin1 decoder.
fn latin1(b: &[u8]) -> String {
    b.iter().map(|&c| char::from(c)).collect()
}

fn latin1_bytes(s: &str) -> Vec<u8> {
    s.chars().map(|c| u8::try_from(c).unwrap_or(b'?')).collect()
}

/// JavaScript's trim() over Latin-1 text.
fn js_trim(s: &str) -> &str {
    s.trim_matches(|c| matches!(c, '\t' | '\n' | '\x0b' | '\x0c' | '\r' | ' ' | '\u{a0}'))
}

/// `/\bWORD\b/i` for an ASCII word.
fn has_word(text: &str, word: &str) -> bool {
    let (t, w) = (text.as_bytes(), word.as_bytes());
    let is_word = |b: &u8| b.is_ascii_alphanumeric() || *b == b'_';
    (0..t.len().saturating_sub(w.len() - 1)).any(|i| {
        t[i..i + w.len()].eq_ignore_ascii_case(w)
            && (i == 0 || !is_word(&t[i - 1]))
            && !t.get(i + w.len()).is_some_and(is_word)
    })
}

/// JavaScript's Number() of a trimmed string: "" is 0, NaN for what is not a number.
fn js_number(s: &str) -> f64 {
    if s.is_empty() {
        return 0.0;
    }
    for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] {
        if s.len() > 2 && s.get(..2).is_some_and(|p| p.eq_ignore_ascii_case(prefix)) {
            let digits = s[2..].chars().try_fold(0.0, |v, c| {
                c.to_digit(radix)
                    .map(|d| v * f64::from(radix) + f64::from(d))
            });
            return digits.unwrap_or(f64::NAN);
        }
    }
    match s {
        "Infinity" | "+Infinity" => return f64::INFINITY,
        "-Infinity" => return f64::NEG_INFINITY,
        _ => {}
    }
    // Rust's parser also takes "inf" and "nan", which JavaScript does not.
    if s.bytes()
        .any(|b| b.is_ascii_alphabetic() && !matches!(b, b'e' | b'E'))
    {
        return f64::NAN;
    }
    s.parse().unwrap_or(f64::NAN)
}

/// What follows `http://` or `https://` (any case).
fn after_scheme(t: &str) -> Option<&str> {
    ["http://", "https://"].into_iter().find_map(|p| {
        t.get(..p.len())
            .filter(|h| h.eq_ignore_ascii_case(p))
            .map(|_| &t[p.len()..])
    })
}

// --- The route table -----------------------------------------------------------------

struct Route {
    name: String,
    route: FetchRoute,
}

/// Node's normName: lower case, one trailing dot dropped.
fn norm(name: &str) -> String {
    let n = name.to_lowercase();
    n.strip_suffix('.')
        .map_or_else(|| n.clone(), str::to_string)
}

/// The names in address order. A name given again takes the later route at its first
/// address, as a key given twice in a JavaScript object.
fn table(routes: &[(String, FetchRoute)]) -> Result<Vec<Route>, String> {
    let mut out: Vec<Route> = Vec::new();
    for (name, route) in routes {
        let name = norm(name);
        match out.iter().position(|r| r.name == name) {
            Some(i) => out[i].route = route.clone(),
            None if out.len() >= MAX_ROUTES => {
                return Err(format!("fetchRoutes: more than {MAX_ROUTES} routes"));
            }
            None => out.push(Route {
                name,
                route: route.clone(),
            }),
        }
    }
    Ok(out)
}

/// Refuses more than `MAX_ROUTES` names, as Node's fetchRoutes throws.
pub(crate) fn check_routes(routes: &[(String, FetchRoute)]) -> Result<(), String> {
    table(routes).map(drop)
}

fn address(i: usize) -> Ipv4Addr {
    let [a, b, c, _] = ROUTE_NET.octets();
    Ipv4Addr::new(a, b, c, (i + 1) as u8)
}

// --- A served connection ---------------------------------------------------------------

/// What the network thread and a route thread share about one served connection.
#[derive(Default)]
struct Gate {
    state: Mutex<GateState>,
    changed: Condvar,
}

#[derive(Default)]
struct GateState {
    queue: VecDeque<(Req, usize)>,
    /// What the queued requests hold (`Req::held_bytes`), counted in `buffered`.
    queued: usize,
    /// The guest ended: answer what is queued, then end.
    ended: bool,
    /// A request that closes is queued: no more come.
    closing: bool,
    paused: bool,
    /// A `Data` the loop has not taken yet: the next one waits.
    sent: bool,
    /// Destroyed or finished: the thread stops, its results dropped.
    dead: bool,
}

impl Gate {
    fn lock(&self) -> MutexGuard<'_, GateState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn set(&self, f: impl FnOnce(&mut GateState)) {
        f(&mut self.lock());
        self.changed.notify_all();
    }

    /// Waits while `f` holds and the connection lives.
    fn wait(&self, f: impl Fn(&GateState) -> bool) -> MutexGuard<'_, GateState> {
        let g = self.lock();
        let g = self.changed.wait_while(g, |g| !g.dead && f(g));
        g.unwrap_or_else(PoisonError::into_inner)
    }
}

/// The network thread's side of a served connection.
struct Served {
    gate: Arc<Gate>,
    /// The start of a head not complete yet.
    text: Vec<u8>,
    /// A request that closes was read: later bytes are dropped.
    closing: bool,
    /// Ended cleanly by its thread: the stack's calls are swallowed until its destroy.
    done: bool,
}

/// One route thread, counted until it ends.
struct Count(Arc<AtomicUsize>);

impl Count {
    fn new(n: &Arc<AtomicUsize>) -> Count {
        n.fetch_add(1, AcqRel);
        Count(n.clone())
    }
}

impl Drop for Count {
    fn drop(&mut self) {
        self.0.fetch_sub(1, AcqRel);
    }
}

/// Why an answer stopped early.
enum Stop {
    /// The connection is gone.
    Dead,
    /// The body failed: the connection closes with this error.
    Failed(String),
}

/// A `net-route` thread: it answers its connection's requests in order.
struct Job {
    id: ConnId,
    host: String,
    route: FetchRoute,
    gate: Arc<Gate>,
    events: EventSink,
    agent: Option<ureq::Agent>,
    log: Log,
    _count: Count,
}

impl Job {
    fn run(self) {
        loop {
            let next = {
                let mut g = self
                    .gate
                    .wait(|g| g.queue.is_empty() && !g.ended && !g.closing);
                if g.dead {
                    return;
                }
                g.queue.pop_front().map(|(req, n)| {
                    g.queued -= n;
                    req
                })
            };
            let Some(req) = next else {
                return self.finish(None);
            };
            // Its bytes left `buffered`: the guest's window may open.
            self.events.push(Event::Drained(self.id));
            match self.answer(&req) {
                Ok(()) => {}
                Err(Stop::Dead) => return,
                Err(Stop::Failed(why)) => return self.finish(Some(why)),
            }
        }
    }

    /// Node's finish: End and a clean Closed, or Closed with the error.
    fn finish(&self, err: Option<String>) {
        let mut g = self.gate.lock();
        if std::mem::replace(&mut g.dead, true) {
            return;
        }
        match err {
            None => {
                self.events.push(Event::End(self.id));
                self.events.push(Event::Closed(self.id, None));
            }
            Some(text) => {
                let err = NetError {
                    refused: false,
                    text,
                };
                self.events.push(Event::Closed(self.id, Some(err)));
            }
        }
    }

    fn answer(&self, req: &Req) -> Result<(), Stop> {
        if let Some(status) = req.status {
            return self.simple(req, status, None);
        }
        match self.fetch(req) {
            Ok(res) => self.respond(req, res),
            Err((status, why)) => {
                if self.gate.lock().dead {
                    return Err(Stop::Dead);
                }
                self.failed(req, &why);
                self.simple(req, status, Some(format!("fetch failed: {why}\n")))
            }
        }
    }

    /// Node's log line for a fetch that failed.
    fn failed(&self, req: &Req, why: &str) {
        let path = escape(&latin1_bytes(&req.path));
        (self.log)(&format!("[net] fetch http://{}{path}: {why}", self.host));
    }

    /// The handler's answer, or the string route's; Err: the status and why.
    fn fetch(&self, req: &Req) -> Result<RouteResponse, (u16, String)> {
        let base = match &self.route {
            FetchRoute::Base(base) => base,
            FetchRoute::Handler(h) => {
                let headers = req.headers.iter();
                let headers = headers.filter(|(k, _)| !HOP_HEADERS.contains(&k.as_str()));
                let q = RouteRequest {
                    method: req.method.clone(),
                    url: format!("http://{}{}", self.host, req.path),
                    headers: headers.cloned().collect(),
                };
                return match catch_unwind(AssertUnwindSafe(|| h(q))) {
                    Ok(res) => res.map_err(|why| (503, why)),
                    Err(p) => Err((503, panic_text(&*p))),
                };
            }
        };
        let Some(agent) = &self.agent else {
            return Err((503, "no http agent".into()));
        };
        let url = format!("{}{}", base.trim_end_matches('/'), req.path);
        let mut get = match req.method.as_str() {
            "HEAD" => agent.head(&url),
            _ => agent.get(&url),
        };
        for (k, v) in &req.headers {
            if FORWARD_HEADERS.contains(&k.as_str()) {
                get = get.header(k.as_str(), v.as_str());
            }
        }
        let res = get.call().map_err(|e| (503, e.to_string()))?;
        let status = res.status().as_u16();
        let headers: Vec<(String, String)> = res
            .headers()
            .iter()
            .filter_map(|(k, v)| Some((k.to_string(), v.to_str().ok()?.to_string())))
            .collect();
        let raw = res.into_body().into_reader();
        let body: Box<dyn Read + Send> = match header(&headers, "content-encoding") {
            _ if no_body(req, status) => Box::new(io::empty()),
            None => Box::new(raw),
            Some(c) => match c.trim().to_ascii_lowercase().as_str() {
                "identity" => Box::new(raw),
                "gzip" | "x-gzip" => Box::new(MultiGzDecoder::new(raw)),
                "deflate" => inflate(raw),
                _ => return Err((502, format!("unsupported content-encoding {c}"))),
            },
        };
        Ok(RouteResponse {
            status,
            status_text: String::new(),
            headers,
            body: RouteBody::Reader(body),
        })
    }

    /// Node's simple answer: the status, a text body (none for HEAD), then the close or not.
    fn simple(&self, req: &Req, status: u16, body: Option<String>) -> Result<(), Stop> {
        let text = reason(status);
        let body = body.unwrap_or_else(|| format!("{status} {text}\n"));
        let mut out = format!(
            "HTTP/1.1 {status} {text}\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nConnection: {}\r\n\r\n",
            body.len(),
            connection(req)
        )
        .into_bytes();
        if req.method != "HEAD" {
            out.extend_from_slice(body.as_bytes());
        }
        self.emit(out)
    }

    /// Node's answer: the status line, the length or chunked, the copied headers, the body.
    fn respond(&self, req: &Req, res: RouteResponse) -> Result<(), Stop> {
        let RouteResponse {
            status,
            status_text,
            headers,
            body,
        } = res;
        let get = |n: &str| header(&headers, n);
        let no_body = no_body(req, status);
        let given = get("content-length")
            .filter(|v| !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()));
        let len = match &body {
            RouteBody::Bytes(b) if !no_body || given.is_none() => Some(b.len().to_string()),
            _ => given.map(str::to_string),
        };
        let coding = get("content-encoding");
        let chunked = !no_body && (len.is_none() || coding.is_some());
        let text = match status_text.as_str() {
            t if t.is_empty() || t.contains(['\r', '\n']) => reason(status),
            t => t,
        };
        let mut head = format!("HTTP/1.1 {status} {text}\r\n");
        match len {
            Some(n) if coding.is_none() && status != 204 && status != 304 => {
                head += &format!("Content-Length: {n}\r\n");
            }
            _ if chunked => head += "Transfer-Encoding: chunked\r\n",
            _ => {}
        }
        for h in COPY_HEADERS {
            if let Some(v) = get(h) {
                head += &format!("{h}: {v}\r\n");
            }
        }
        head += &format!("Connection: {}\r\n\r\n", connection(req));
        self.emit(head.into_bytes())?;
        if no_body {
            return Ok(());
        }
        let frame = |b: &[u8]| {
            if !chunked {
                return b.to_vec();
            }
            let mut f = format!("{:x}\r\n", b.len()).into_bytes();
            f.extend_from_slice(b);
            f.extend_from_slice(b"\r\n");
            f
        };
        match body {
            RouteBody::Bytes(b) => {
                for c in b.chunks(CHUNK) {
                    self.emit(frame(c))?;
                }
            }
            RouteBody::Reader(mut r) => {
                let mut buf = vec![0; CHUNK];
                loop {
                    // Node reads the body only while the connection is not paused.
                    drop(self.ready()?);
                    let n = match catch_unwind(AssertUnwindSafe(|| r.read(&mut buf))) {
                        Ok(Ok(0)) => break,
                        Ok(Ok(n)) => n.min(CHUNK),
                        Ok(Err(e)) if e.kind() == io::ErrorKind::Interrupted => continue,
                        Ok(Err(e)) => return Err(self.body_failed(req, e.to_string())),
                        Err(p) => return Err(self.body_failed(req, panic_text(&*p))),
                    };
                    self.emit(frame(&buf[..n]))?;
                }
            }
        }
        if chunked {
            self.emit(b"0\r\n\r\n".to_vec())?;
        }
        Ok(())
    }

    /// A body that failed mid-way: Node's line, then the connection closes with the error.
    fn body_failed(&self, req: &Req, why: String) -> Stop {
        if self.gate.lock().dead {
            return Stop::Dead;
        }
        self.failed(req, &why);
        Stop::Failed(why)
    }

    /// Waits until the loop took the last `Data` and the stack has not paused the connection.
    fn ready(&self) -> Result<MutexGuard<'_, GateState>, Stop> {
        let g = self.gate.wait(|g| g.paused || g.sent);
        if g.dead { Err(Stop::Dead) } else { Ok(g) }
    }

    /// One `Data`: after the last one was taken, so a pause holds the rest.
    fn emit(&self, b: Vec<u8>) -> Result<(), Stop> {
        let mut g = self.ready()?;
        g.sent = true;
        self.events.push(Event::Data(self.id, b));
        Ok(())
    }
}

fn no_body(req: &Req, status: u16) -> bool {
    req.method == "HEAD" || status == 204 || status == 304 || status < 200
}

fn connection(req: &Req) -> &'static str {
    if req.close { "close" } else { "keep-alive" }
}

/// The first value of the header `name` (any case); one with a line break counts as absent.
fn header<'a>(headers: &'a [(String, String)], name: &str) -> Option<&'a str> {
    let (_, v) = headers.iter().find(|(k, _)| k.eq_ignore_ascii_case(name))?;
    (!v.contains(['\r', '\n'])).then_some(v.as_str())
}

/// HTTP's deflate: zlib, or raw deflate when the first byte is not zlib's (as undici).
fn inflate(r: impl Read + Send + 'static) -> Box<dyn Read + Send> {
    let mut r = BufReader::new(r);
    let raw = r
        .fill_buf()
        .is_ok_and(|b| b.first().is_some_and(|c| c & 0x0f != 8));
    if raw {
        Box::new(DeflateDecoder::new(r))
    } else {
        Box::new(ZlibDecoder::new(r))
    }
}

// --- The backend ---------------------------------------------------------------------

/// The routes around an inner backend, or around nothing (`NetBackendKind::NoHost`).
pub(crate) struct RoutesBackend {
    inner: Option<Box<dyn LoopBackend>>,
    /// Where `inner` pushes its events.
    inner_events: EventSink,
    routes: Vec<Route>,
    served: HashMap<ConnId, Served>,
    /// Route threads running, also those whose connection is gone.
    threads: Arc<AtomicUsize>,
    /// Where the route threads push their events.
    events: EventSink,
    sink: EventSink,
    /// For the string routes.
    agent: Option<ureq::Agent>,
    log: Log,
}

impl RoutesBackend {
    /// `inner` pushes its events to `inner_events` (a detached sink); the routes' go to `sink`.
    pub(crate) fn new(
        inner: Option<Box<dyn LoopBackend>>,
        inner_events: EventSink,
        routes: &[(String, FetchRoute)],
        sink: EventSink,
        log: Log,
    ) -> Result<RoutesBackend, String> {
        let routes = table(routes)?;
        let strings = routes
            .iter()
            .any(|r| matches!(r.route, FetchRoute::Base(_)));
        Ok(RoutesBackend {
            inner,
            inner_events,
            routes,
            served: HashMap::new(),
            threads: Arc::default(),
            events: sink.detached(),
            sink,
            agent: strings.then(|| http::agent(&HttpConfig::default())),
            log,
        })
    }

    /// Route threads running now.
    #[cfg(test)]
    pub(crate) fn serving(&self) -> usize {
        self.threads.load(Acquire)
    }

    /// The route at `a`.
    fn at(&self, a: Ipv4Addr) -> Option<usize> {
        let [n0, n1, n2, n3] = a.octets();
        let [r0, r1, r2, _] = ROUTE_NET.octets();
        let i = usize::from(n3).checked_sub(1)?;
        ((n0, n1, n2) == (r0, r1, r2) && i < self.routes.len()).then_some(i)
    }

    fn named(&self, name: &str) -> Option<usize> {
        let name = norm(name);
        self.routes.iter().position(|r| r.name == name)
    }

    fn refuse(&self, id: ConnId, text: String) {
        let err = NetError {
            refused: true,
            text,
        };
        self.sink.push(Event::Closed(id, Some(err)));
    }

    /// Port 80 is served; another port goes to the inner backend by name.
    fn routed(&mut self, id: ConnId, i: usize, port: u16) {
        if port == 80 {
            return self.serve(id, i);
        }
        let name = self.routes[i].name.clone();
        match &mut self.inner {
            Some(inner) => inner.connect_host(id, &name, port),
            None => self.refuse(
                id,
                format!("connection refused ({name} serves port 80 only)"),
            ),
        }
    }

    fn serve(&mut self, id: ConnId, i: usize) {
        let host = self.routes[i].name.clone();
        if self.threads.load(Acquire) >= MAX_SERVED {
            (self.log)(&format!(
                "[net] fetchRoutes: {MAX_SERVED} connections are being served; {host}:80 reset"
            ));
            return self.sink.push(Event::Closed(id, None));
        }
        let gate = Arc::new(Gate::default());
        let job = Job {
            id,
            host,
            route: self.routes[i].route.clone(),
            gate: gate.clone(),
            events: self.events.clone(),
            agent: self.agent.clone(),
            log: self.log.clone(),
            _count: Count::new(&self.threads),
        };
        let spawned = thread::Builder::new()
            .name("net-route".into())
            .spawn(move || job.run());
        match spawned {
            Ok(_) => {
                let s = Served {
                    gate,
                    text: Vec::new(),
                    closing: false,
                    done: false,
                };
                self.served.insert(id, s);
                self.sink.push(Event::Connected(id));
            }
            Err(e) => {
                let err = NetError {
                    refused: false,
                    text: format!("cannot start a thread: {e}"),
                };
                self.sink.push(Event::Closed(id, Some(err)));
            }
        }
    }

    /// Every served connection's thread stops; their results are dropped.
    fn abort_all(&mut self) {
        for (_, s) in self.served.drain() {
            s.gate.set(|g| g.dead = true);
        }
    }
}

impl Drop for RoutesBackend {
    fn drop(&mut self) {
        self.abort_all();
    }
}

impl Backend for RoutesBackend {
    fn connect(&mut self, id: ConnId, to: SocketAddrV4) {
        if let Some(i) = self.at(*to.ip()) {
            return self.routed(id, i, to.port());
        }
        match &mut self.inner {
            Some(inner) => inner.connect(id, to),
            None => self.refuse(id, "connection refused".into()),
        }
    }

    fn connect_host(&mut self, id: ConnId, host: &str, port: u16) {
        let literal = host.parse().ok().and_then(|a| self.at(a));
        if let Some(i) = literal.or_else(|| self.named(host)) {
            return self.routed(id, i, port);
        }
        match &mut self.inner {
            Some(inner) => inner.connect_host(id, host, port),
            None => self.refuse(id, "connection refused".into()),
        }
    }

    fn fail_connect(&mut self, id: ConnId, err: NetError) {
        match &mut self.inner {
            Some(inner) => inner.fail_connect(id, err),
            None => self.sink.push(Event::Closed(id, Some(err))),
        }
    }

    fn answers_name(&self, name: &str) -> bool {
        self.named(name).is_some() || self.inner.as_ref().is_some_and(|i| i.answers_name(name))
    }

    fn write(&mut self, id: ConnId, data: &[u8]) {
        let Some(s) = self.served.get_mut(&id) else {
            if let Some(inner) = &mut self.inner {
                inner.write(id, data);
            }
            return;
        };
        if s.done || s.closing {
            return;
        }
        s.text.extend_from_slice(data);
        let reqs = take_requests(&mut s.text, &mut s.closing);
        if !reqs.is_empty() {
            let closing = s.closing;
            s.gate.set(|g| {
                for (req, n) in reqs {
                    g.queued += n;
                    g.queue.push_back((req, n));
                }
                g.closing |= closing;
            });
        }
    }

    fn end(&mut self, id: ConnId) {
        match self.served.get(&id) {
            Some(s) if !s.done => s.gate.set(|g| g.ended = true),
            Some(_) => {}
            None => {
                if let Some(inner) = &mut self.inner {
                    inner.end(id);
                }
            }
        }
    }

    fn destroy(&mut self, id: ConnId) {
        match self.served.remove(&id) {
            Some(s) => s.gate.set(|g| g.dead = true),
            None => {
                if let Some(inner) = &mut self.inner {
                    inner.destroy(id);
                }
            }
        }
    }

    fn pause(&mut self, id: ConnId) {
        match self.served.get(&id) {
            Some(s) => s.gate.set(|g| g.paused = true),
            None => {
                if let Some(inner) = &mut self.inner {
                    inner.pause(id);
                }
            }
        }
    }

    fn resume(&mut self, id: ConnId) {
        match self.served.get(&id) {
            Some(s) => s.gate.set(|g| g.paused = false),
            None => {
                if let Some(inner) = &mut self.inner {
                    inner.resume(id);
                }
            }
        }
    }

    /// A served connection's unparsed and queued request bytes: the guest's window shrinks
    /// while its requests wait.
    fn buffered(&self, id: ConnId) -> usize {
        match self.served.get(&id) {
            Some(s) => s.text.len() + s.gate.lock().queued,
            None => self.inner.as_ref().map_or(0, |i| i.buffered(id)),
        }
    }

    fn has_udp(&self) -> bool {
        self.inner.as_ref().is_some_and(|i| i.has_udp())
    }

    fn udp_open(&mut self, id: FlowId, to: SocketAddrV4) {
        if self.at(*to.ip()).is_some() {
            let err = NetError {
                refused: true,
                text: "connection refused".into(),
            };
            return self.sink.push(Event::FlowClosed(id, Some(err)));
        }
        if let Some(inner) = &mut self.inner {
            inner.udp_open(id, to);
        }
    }

    fn udp_send(&mut self, id: FlowId, data: &[u8]) {
        if let Some(inner) = &mut self.inner {
            inner.udp_send(id, data);
        }
    }

    fn udp_close(&mut self, id: FlowId) {
        if let Some(inner) = &mut self.inner {
            inner.udp_close(id);
        }
    }

    fn lookup(&mut self, id: QueryId, name: &str) {
        if let Some(i) = self.named(name) {
            return self.sink.push(Event::Lookup(id, Ok(vec![address(i)])));
        }
        match &mut self.inner {
            Some(inner) => inner.lookup(id, name),
            None => self
                .sink
                .push(Event::Lookup(id, Err(LookupError::NotFound))),
        }
    }

    fn is_name_address(&self, a: Ipv4Addr) -> bool {
        self.at(a).is_some() || self.inner.as_ref().is_some_and(|i| i.is_name_address(a))
    }

    fn close_all(&mut self) {
        self.abort_all();
        if let Some(inner) = &mut self.inner {
            inner.close_all();
        }
    }
}

impl LoopBackend for RoutesBackend {
    fn ready(&mut self, ev: &mio::event::Event) {
        if let Some(i) = &mut self.inner {
            i.ready(ev);
        }
    }

    fn woken(&mut self) {
        if let Some(i) = &mut self.inner {
            i.woken();
        }
    }

    /// The inner backend's events, then the route threads': none for a connection the stack
    /// destroyed, and each `Data` taken frees its thread for the next.
    fn pass_on(&mut self) {
        if let Some(i) = &mut self.inner {
            i.pass_on();
        }
        for ev in self.inner_events.take() {
            self.sink.push(ev);
        }
        for ev in self.events.take() {
            let id = match &ev {
                Event::Data(id, _) | Event::End(id) | Event::Drained(id) | Event::Closed(id, _) => {
                    *id
                }
                _ => continue,
            };
            let Some(s) = self.served.get_mut(&id) else {
                continue;
            };
            match &ev {
                Event::Data(..) => s.gate.set(|g| g.sent = false),
                Event::Closed(_, None) => s.done = true,
                Event::Closed(_, Some(_)) => {
                    self.served.remove(&id);
                }
                _ => {}
            }
            self.sink.push(ev);
        }
    }

    fn next_deadline(&self) -> Option<Instant> {
        self.inner.as_ref().and_then(|i| i.next_deadline())
    }

    fn tick(&mut self, now: Instant) {
        if let Some(i) = &mut self.inner {
            i.tick(now);
        }
    }

    #[cfg(test)]
    fn sockets(&self) -> usize {
        self.inner.as_ref().map_or(0, |i| i.sockets())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::VecDeque;
    use std::io::{self, Write};
    use std::sync::Mutex;
    use std::thread;
    use std::time::Duration;

    use sha2::Digest;

    use super::*;
    use crate::console::Control;
    use crate::machine::Options;
    use crate::machine::tests::{Sink, run};
    use crate::net::{Net, NetBackendKind};
    use crate::netloop::make_backend;
    use crate::netpolicy::{Policy, Range};
    use crate::netstack::{DNS, Event, LookupError};
    use crate::nettest::{self, BackendHarness, Guest, LoopHarness, MSS_WS, dns_query, tcp, udp};
    use crate::testdir::TempDir;
    use crate::testhttp::{self, Reply, Server};

    const API: Ipv4Addr = Ipv4Addr::new(198, 51, 100, 1);
    const MIRROR: Ipv4Addr = Ipv4Addr::new(198, 51, 100, 2);
    const LIMIT: Duration = Duration::from_secs(5);
    const SYN: u8 = 2;
    const RST: u8 = 4;

    /// The inner backend: each call it gets, as a line.
    struct Inner {
        calls: Arc<Mutex<Vec<String>>>,
        udp: bool,
        sink: EventSink,
    }

    impl Inner {
        fn call(&self, line: String) {
            self.calls.lock().unwrap().push(line);
        }
    }

    impl Backend for Inner {
        fn connect(&mut self, _id: ConnId, to: SocketAddrV4) {
            self.call(format!("connect {to}"));
        }

        fn connect_host(&mut self, _id: ConnId, host: &str, port: u16) {
            self.call(format!("connect_host {host}:{port}"));
        }

        fn fail_connect(&mut self, id: ConnId, err: NetError) {
            self.sink.push(Event::Closed(id, Some(err)));
        }

        fn write(&mut self, id: ConnId, data: &[u8]) {
            self.call(format!("write {} {}", id.0, data.len()));
        }

        fn end(&mut self, id: ConnId) {
            self.call(format!("end {}", id.0));
        }

        fn destroy(&mut self, id: ConnId) {
            self.call(format!("destroy {}", id.0));
        }

        fn pause(&mut self, _id: ConnId) {}

        fn resume(&mut self, _id: ConnId) {}

        fn buffered(&self, _id: ConnId) -> usize {
            0
        }

        fn has_udp(&self) -> bool {
            self.udp
        }

        fn udp_open(&mut self, _id: FlowId, to: SocketAddrV4) {
            self.call(format!("udp_open {to}"));
        }

        fn udp_send(&mut self, id: FlowId, data: &[u8]) {
            self.call(format!("udp_send {} {}", id.0, data.len()));
        }

        fn udp_close(&mut self, id: FlowId) {
            self.call(format!("udp_close {}", id.0));
        }

        fn lookup(&mut self, _id: QueryId, name: &str) {
            self.call(format!("lookup {name}"));
        }

        fn close_all(&mut self) {}
    }

    impl LoopBackend for Inner {}

    fn handler(
        f: impl Fn(RouteRequest) -> Result<RouteResponse, String> + Send + Sync + 'static,
    ) -> FetchRoute {
        FetchRoute::Handler(Arc::new(f))
    }

    /// `/PATH?Q` of a handler's `http://NAME/PATH?Q`.
    fn path_of(url: &str) -> &str {
        let rest = url.strip_prefix("http://").unwrap();
        &rest[rest.find('/').unwrap()..]
    }

    /// 200 "hi" for every request.
    fn hi() -> FetchRoute {
        handler(|_| Ok(RouteResponse::new(200, "hi")))
    }

    fn two_routes() -> Vec<(&'static str, FetchRoute)> {
        let base = FetchRoute::Base("http://127.0.0.1:1/".into());
        vec![("Api.Local.", hi()), ("mirror.test", base)]
    }

    struct Rig {
        h: BackendHarness<RoutesBackend>,
        calls: Arc<Mutex<Vec<String>>>,
        log: Arc<Mutex<Vec<String>>>,
    }

    /// `routes` around the recording inner backend (`Some(has_udp)`), or around nothing.
    fn rig(routes: Vec<(&str, FetchRoute)>, inner: Option<bool>) -> Rig {
        let calls = Arc::new(Mutex::new(Vec::new()));
        let log = Arc::new(Mutex::new(Vec::new()));
        let (c, l) = (calls.clone(), log.clone());
        let routes: Vec<(String, FetchRoute)> = routes
            .into_iter()
            .map(|(n, r)| (n.to_string(), r))
            .collect();
        let h = BackendHarness::new(move |_, sink| {
            let events = sink.detached();
            let inner = inner.map(|udp| -> Box<dyn LoopBackend> {
                let sink = events.clone();
                Box::new(Inner {
                    calls: c,
                    udp,
                    sink,
                })
            });
            let log: Log = Arc::new(move |line: &str| l.lock().unwrap().push(line.to_string()));
            RoutesBackend::new(inner, events, &routes, sink, log).unwrap()
        });
        Rig { h, calls, log }
    }

    /// What a served connection sent.
    #[derive(Debug, Default)]
    struct Got {
        connected: bool,
        bytes: Vec<u8>,
        data: usize,
        ended: bool,
        closed: Option<Option<NetError>>,
    }

    fn fold(evs: &[Event], id: ConnId) -> Got {
        let mut g = Got::default();
        for ev in evs {
            match ev {
                Event::Connected(i) if *i == id => g.connected = true,
                Event::Data(i, d) if *i == id => {
                    g.bytes.extend_from_slice(d);
                    g.data += 1;
                }
                Event::End(i) if *i == id => g.ended = true,
                Event::Closed(i, e) if *i == id => g.closed = Some(e.clone()),
                _ => {}
            }
        }
        g
    }

    impl Rig {
        /// Connects `id` to `to`, port 80; it must be served.
        fn open(&mut self, id: u64, to: Ipv4Addr) {
            self.h.be.connect(ConnId(id), SocketAddrV4::new(to, 80));
            self.h.until(|e| fold(e, ConnId(id)).connected, LIMIT);
        }

        /// Writes `req` on `id`; what came until `done`.
        fn ask(&mut self, id: u64, req: &[u8], done: impl Fn(&Got) -> bool) -> Got {
            self.h.be.write(ConnId(id), req);
            self.until(id, done)
        }

        fn until(&mut self, id: u64, done: impl Fn(&Got) -> bool) -> Got {
            let evs = self.h.until(|e| done(&fold(e, ConnId(id))), LIMIT);
            fold(&evs, ConnId(id))
        }

        /// Nothing comes on `id` for 100 ms.
        fn quiet(&mut self, id: u64) {
            let g = fold(&self.h.run_for(Duration::from_millis(100)), ConnId(id));
            assert!(
                g.bytes.is_empty() && !g.ended && g.closed.is_none(),
                "{g:?}"
            );
        }

        fn lines(&self) -> Vec<String> {
            self.log.lock().unwrap().clone()
        }

        fn calls(&self) -> Vec<String> {
            self.calls.lock().unwrap().clone()
        }
    }

    fn at(b: &[u8], what: &[u8]) -> Option<usize> {
        b.windows(what.len()).position(|w| w == what)
    }

    /// One whole answer: the head, then Content-Length bytes or the chunked body's end.
    fn whole(g: &Got) -> bool {
        let Some(i) = at(&g.bytes, b"\r\n\r\n") else {
            return false;
        };
        let head = String::from_utf8_lossy(&g.bytes[..i]).to_ascii_lowercase();
        let body = &g.bytes[i + 4..];
        if let Some(n) = head
            .lines()
            .find_map(|l| l.strip_prefix("content-length: "))
        {
            return body.len() >= n.parse::<usize>().unwrap();
        }
        !head.contains("transfer-encoding: chunked") || body.ends_with(b"0\r\n\r\n")
    }

    /// The body of a chunked answer, its head cut.
    fn dechunk(b: &[u8]) -> Vec<u8> {
        let mut rest = &b[at(b, b"\r\n\r\n").unwrap() + 4..];
        let mut out = Vec::new();
        loop {
            let i = at(rest, b"\r\n").unwrap();
            let n = usize::from_str_radix(std::str::from_utf8(&rest[..i]).unwrap(), 16).unwrap();
            if n == 0 {
                return out;
            }
            out.extend_from_slice(&rest[i + 2..i + 2 + n]);
            assert_eq!(&rest[i + 2 + n..i + 4 + n], b"\r\n");
            rest = &rest[i + 4 + n..];
        }
    }

    fn text(b: &[u8]) -> String {
        String::from_utf8_lossy(b).into_owned()
    }

    #[test]
    fn routed_names_resolve_in_order() {
        let mut r = rig(two_routes(), Some(false));
        r.h.be.lookup(QueryId(1), "api.local");
        r.h.be.lookup(QueryId(2), "MIRROR.TEST");
        r.h.be.lookup(QueryId(3), "other.test");
        let got = r.h.until(|e| e.len() >= 2, LIMIT);
        let want = [
            Event::Lookup(QueryId(1), Ok(vec![API])),
            Event::Lookup(QueryId(2), Ok(vec![MIRROR])),
        ];
        assert_eq!(got, want);
        assert_eq!(r.calls(), ["lookup other.test"]);
        let be = &r.h.be;
        assert!(be.answers_name("api.local") && be.answers_name("Mirror.Test"));
        assert!(!be.answers_name("other.test"));
        assert!(be.is_name_address(API) && be.is_name_address(MIRROR));
        assert!(!be.is_name_address(Ipv4Addr::new(198, 51, 100, 3)));
        let mut alone = rig(two_routes(), None);
        alone.h.be.lookup(QueryId(4), "other.test");
        let got = alone.h.until(|e| !e.is_empty(), LIMIT);
        assert_eq!(got, [Event::Lookup(QueryId(4), Err(LookupError::NotFound))]);
    }

    #[test]
    fn more_than_254_routes_refuse_the_boot() {
        let routes = |n: usize| -> Vec<(String, FetchRoute)> {
            let base = FetchRoute::Base("http://127.0.0.1:1/".into());
            (0..n)
                .map(|i| (format!("r{i}.test"), base.clone()))
                .collect()
        };
        let dir = TempDir::new();
        let boot = |routes| {
            let opts = Options {
                kernel: Some(dir.0.join("none.wasm")),
                cache_dir: Some(dir.cache()),
                net: Some(Net {
                    routes,
                    ..Net::cli(NetBackendKind::NoHost, None)
                }),
                ..Options::default()
            };
            let (out, log) = (Box::new(io::sink()), Box::new(Sink::default()));
            run(&opts, Control::new(), out, log)
        };
        let e = boot(routes(255));
        let text = "fetchRoutes: more than 254 routes";
        assert_eq!((e.code, e.reason.as_str()), (1, text));
        // 254 names, one of them twice: the boot goes on, to the missing kernel.
        let mut twice = routes(254);
        twice.push(("R0.TEST.".into(), hi()));
        let e = boot(twice.clone());
        assert_eq!(e.code, 1);
        assert!(e.reason.starts_with("cannot load the kernel"), "{e:?}");
        assert_eq!(check_routes(&routes(255)), Err(text.to_string()));
        assert_eq!(check_routes(&twice), Ok(()));
    }

    #[test]
    fn a_get_is_answered_by_the_handler() {
        let seen = Arc::new(Mutex::new(Vec::new()));
        let s = seen.clone();
        let api = handler(move |q| {
            let res = match path_of(&q.url) {
                "/fine" => RouteResponse {
                    status_text: "Fine".into(),
                    ..RouteResponse::new(200, "")
                },
                "/odd" => RouteResponse::new(299, ""),
                _ => RouteResponse::new(200, "hi"),
            };
            s.lock().unwrap().push(q);
            Ok(res)
        });
        let mut r = rig(vec![("api.local", api)], None);
        r.open(1, API);
        let req = b"GET /x?y=1 HTTP/1.1\r\nHost: api.local\r\nX-A: b\r\n\r\n";
        let g = r.ask(1, req, whole);
        let want = "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\nhi";
        assert_eq!(text(&g.bytes), want);
        r.quiet(1);
        let want = RouteRequest {
            method: "GET".into(),
            url: "http://api.local/x?y=1".into(),
            headers: vec![("x-a".into(), "b".into())],
        };
        assert_eq!(seen.lock().unwrap()[..], [want]);
        // The handler's status text, else Node's reason, else none.
        let g = r.ask(1, b"GET /fine HTTP/1.1\r\n\r\n", whole);
        assert!(text(&g.bytes).starts_with("HTTP/1.1 200 Fine\r\n"), "{g:?}");
        let g = r.ask(1, b"GET /odd HTTP/1.1\r\n\r\n", whole);
        assert!(text(&g.bytes).starts_with("HTTP/1.1 299 \r\n"), "{g:?}");
    }

    #[test]
    fn head_gets_the_head_only() {
        let seen = Arc::new(Mutex::new(Vec::new()));
        let s = seen.clone();
        let api = handler(move |q| {
            s.lock().unwrap().push(q.method);
            Ok(RouteResponse::new(200, "hello").header("Content-Type", "text/plain"))
        });
        let mut r = rig(vec![("api.local", api)], None);
        r.open(1, API);
        let g = r.ask(1, b"HEAD /x HTTP/1.1\r\n\r\n", |g| {
            g.bytes.ends_with(b"\r\n\r\n")
        });
        let want = "HTTP/1.1 200 OK\r\nContent-Length: 5\r\nContent-Type: text/plain\r\nConnection: keep-alive\r\n\r\n";
        assert_eq!(text(&g.bytes), want);
        r.quiet(1);
        assert_eq!(seen.lock().unwrap()[..], ["HEAD"]);
    }

    #[test]
    fn http_1_0_closes_unless_keep_alive() {
        let answer =
            |c: &str| format!("HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: {c}\r\n\r\nhi");
        let mut r = rig(vec![("api.local", hi())], None);
        r.open(1, API);
        let g = r.ask(1, b"GET /a HTTP/1.0\r\n\r\n", |g| g.closed.is_some());
        assert_eq!(text(&g.bytes), answer("close"));
        assert!(g.ended && g.closed == Some(None), "{g:?}");
        r.open(2, API);
        let g = r.ask(
            2,
            b"GET /a HTTP/1.0\r\nConnection: Keep-Alive\r\n\r\n",
            whole,
        );
        assert_eq!(text(&g.bytes), answer("keep-alive"));
        r.quiet(2);
        let g = r.ask(2, b"GET /a HTTP/1.1\r\nConnection: x, Close\r\n\r\n", |g| {
            g.closed.is_some()
        });
        assert_eq!(text(&g.bytes), answer("close"));
        assert!(g.ended && g.closed == Some(None), "{g:?}");
        // "closed" is not the word close.
        r.open(3, API);
        let g = r.ask(3, b"GET /a HTTP/1.1\r\nConnection: closed\r\n\r\n", whole);
        assert_eq!(text(&g.bytes), answer("keep-alive"));
    }

    #[test]
    fn an_absolute_target_keeps_its_path() {
        let seen = Arc::new(Mutex::new(Vec::new()));
        let s = seen.clone();
        let api = handler(move |q| {
            s.lock().unwrap().push(q.url);
            Ok(RouteResponse::new(200, "hi"))
        });
        let mut r = rig(vec![("api.local", api)], None);
        r.open(1, API);
        r.ask(1, b"GET http://api.local/x?y HTTP/1.1\r\n\r\n", whole);
        r.ask(1, b"GET HTTPS://Other.Host HTTP/1.1\r\n\r\n", whole);
        let g = r.ask(1, b"GET x HTTP/1.1\r\n\r\n", |g| g.closed.is_some());
        assert!(
            text(&g.bytes).starts_with("HTTP/1.1 400 Bad Request\r\n"),
            "{g:?}"
        );
        assert_eq!(
            seen.lock().unwrap()[..],
            ["http://api.local/x?y", "http://api.local/"]
        );
    }

    #[test]
    fn pipelined_requests_are_answered_in_order() {
        let api = handler(|q| {
            if path_of(&q.url) == "/slow" {
                thread::sleep(Duration::from_millis(100));
                return Ok(RouteResponse::new(200, "slow"));
            }
            Ok(RouteResponse::new(200, "fast"))
        });
        let mut r = rig(vec![("api.local", api)], None);
        r.open(1, API);
        let both = b"GET /slow HTTP/1.1\r\n\r\nGET /fast HTTP/1.1\r\n\r\n";
        let g = r.ask(1, both, |g| g.bytes.ends_with(b"fast"));
        let one = |b: &str| {
            format!("HTTP/1.1 200 OK\r\nContent-Length: 4\r\nConnection: keep-alive\r\n\r\n{b}")
        };
        assert_eq!(text(&g.bytes), one("slow") + &one("fast"));
    }

    /// Node's simple answer to a bad request.
    fn simple(status: &str, conn: &str) -> String {
        let body = format!("{status}\n");
        format!(
            "HTTP/1.1 {status}\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nConnection: {conn}\r\n\r\n{body}",
            body.len()
        )
    }

    #[test]
    fn bad_requests_get_nodes_answers() {
        let rt5 = "HTTP/1.1 405 Method Not Allowed\r\nContent-Type: text/plain\r\nContent-Length: 23\r\nConnection: close\r\n\r\n405 Method Not Allowed\n";
        assert_eq!(simple("405 Method Not Allowed", "close"), rt5);
        let mut r = rig(vec![("api.local", hi())], None);
        let cases: [(&[u8], &str); 4] = [
            // What follows a request that closes is not read.
            (
                b"POST / HTTP/1.1\r\nHost: api.local\r\n\r\nGET / HTTP/1.1\r\n\r\n",
                "405 Method Not Allowed",
            ),
            (b"GET / HTTP/2.0\r\n\r\n", "400 Bad Request"),
            (b"GET / HTTP/1.1\r\nNoColon\r\n\r\n", "400 Bad Request"),
            (
                b"GET / HTTP/1.1\r\nContent-Length: 5\r\n\r\n",
                "400 Bad Request",
            ),
        ];
        for (i, (req, status)) in cases.into_iter().enumerate() {
            let id = i as u64 + 1;
            r.open(id, API);
            let g = r.ask(id, req, |g| g.closed.is_some());
            assert_eq!(text(&g.bytes), simple(status, "close"), "{status}");
            assert!(g.ended && g.closed == Some(None), "{g:?}");
        }
        r.open(5, API);
        let g = r.ask(5, b"HEAD / HTTP/2.0\r\n\r\n", |g| g.closed.is_some());
        let want = "HTTP/1.1 400 Bad Request\r\nContent-Type: text/plain\r\nContent-Length: 16\r\nConnection: close\r\n\r\n";
        assert_eq!(text(&g.bytes), want);
        // 16 KiB without the blank line waits; one byte more is 431, and the close.
        r.open(6, API);
        let mut long = b"GET / HTTP/1.1\r\nX-Long: ".to_vec();
        long.resize(MAX_HEAD, b'a');
        r.h.be.write(ConnId(6), &long);
        r.quiet(6);
        let g = r.ask(6, b"a", |g| g.closed.is_some());
        let rt6 = simple("431 Request Header Fields Too Large", "close");
        assert_eq!(text(&g.bytes), rt6);
        assert!(rt6.contains("Content-Length: 36\r\n"));
        assert!(g.ended, "{g:?}");
    }

    #[test]
    fn a_whole_head_over_16_kib_is_431_too() {
        let served = Arc::new(AtomicUsize::new(0));
        let n = served.clone();
        let counted = handler(move |_| {
            n.fetch_add(1, AcqRel);
            Ok(RouteResponse::new(200, "hi"))
        });
        let mut r = rig(vec![("api.local", counted)], None);
        // 40 KiB of headers with the blank line, in one write.
        r.open(1, API);
        let mut big = b"GET / HTTP/1.1\r\nHost: api.local\r\n".to_vec();
        while big.len() < 40 * 1024 {
            big.extend_from_slice(b"a:\r\n");
        }
        big.extend_from_slice(b"\r\n");
        let g = r.ask(1, &big, |g| g.closed.is_some());
        let rt = simple("431 Request Header Fields Too Large", "close");
        assert_eq!(text(&g.bytes), rt);
        assert_eq!(served.load(Acquire), 0, "the handler never ran");
        // A head of 16 KiB to its blank line is served.
        r.open(2, API);
        let mut edge = b"GET / HTTP/1.1\r\nHost: api.local\r\nX-Long: ".to_vec();
        edge.resize(MAX_HEAD, b'a');
        edge.extend_from_slice(b"\r\n\r\n");
        let g = r.ask(2, &edge, |g| text(&g.bytes).ends_with("hi"));
        assert!(text(&g.bytes).starts_with("HTTP/1.1 200 OK\r\n"), "{g:?}");
    }

    #[test]
    fn queued_requests_count_the_memory_they_hold() {
        let (release, wait) = std::sync::mpsc::channel::<()>();
        let wait = Mutex::new(wait);
        // The first request holds the route thread, so the others queue.
        let api = handler(move |_| {
            let _ = wait.lock().unwrap().recv_timeout(LIMIT);
            Ok(RouteResponse::new(200, "x"))
        });
        let mut r = rig(vec![("api.local", api)], None);
        r.open(1, API);
        let mut head = b"GET / HTTP/1.1\r\n".to_vec();
        for _ in 0..100 {
            head.extend_from_slice(b"a:b\r\n");
        }
        head.extend_from_slice(b"\r\n");
        let flood = head.repeat(50);
        r.h.be.write(ConnId(1), &flood);
        // Each header holds two strings, far more than its 5 bytes on the wire.
        let held = r.h.be.buffered(ConnId(1));
        assert!(held >= 49 * 100 * 64, "{held} for {} bytes", flood.len());
        drop(release);
        r.until(1, |g| text(&g.bytes).matches("200 OK").count() == 50);
        assert_eq!(r.h.be.buffered(ConnId(1)), 0);
    }

    /// Reads `parts`, one per read.
    struct Parts(VecDeque<Vec<u8>>);

    impl Read for Parts {
        fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
            let Some(mut p) = self.0.pop_front() else {
                return Ok(0);
            };
            let n = p.len().min(b.len());
            b[..n].copy_from_slice(&p[..n]);
            if n < p.len() {
                p.drain(..n);
                self.0.push_front(p);
            }
            Ok(n)
        }
    }

    fn reader(parts: &[&[u8]]) -> RouteResponse {
        let parts = Parts(parts.iter().map(|p| p.to_vec()).collect());
        RouteResponse {
            body: RouteBody::Reader(Box::new(parts)),
            ..RouteResponse::new(200, "")
        }
    }

    #[test]
    fn a_reader_body_is_chunked() {
        let api = handler(|q| {
            let res = reader(&[b"abc", b"de"]);
            Ok(match path_of(&q.url) {
                "/sized" => res.header("content-length", "5"),
                _ => res,
            })
        });
        let mut r = rig(vec![("api.local", api)], None);
        r.open(1, API);
        let g = r.ask(1, b"GET /chunked HTTP/1.1\r\n\r\n", whole);
        let want = "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: keep-alive\r\n\r\n3\r\nabc\r\n2\r\nde\r\n0\r\n\r\n";
        assert_eq!(text(&g.bytes), want);
        let g = r.ask(1, b"GET /sized HTTP/1.1\r\n\r\n", whole);
        let want = "HTTP/1.1 200 OK\r\nContent-Length: 5\r\nConnection: keep-alive\r\n\r\nabcde";
        assert_eq!(text(&g.bytes), want);
    }

    #[test]
    fn only_nodes_response_headers_are_copied() {
        let api = handler(|_| {
            Ok(RouteResponse::new(200, "x")
                .header("X-Other", "no")
                .header("Set-Cookie", "k=v")
                .header("content-type", "text/x-test")
                .header("Accept-Ranges", "bytes")
                .header("etag", "\"e\"")
                .header("Last-Modified", "Tue, 01 Dec 2026 00:00:00 GMT")
                .header("CONTENT-RANGE", "bytes 0-0/1"))
        });
        let mut r = rig(vec![("api.local", api)], None);
        r.open(1, API);
        let g = r.ask(1, b"GET / HTTP/1.1\r\n\r\n", whole);
        let want = "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Range: bytes 0-0/1\r\nETag: \"e\"\r\nLast-Modified: Tue, 01 Dec 2026 00:00:00 GMT\r\nAccept-Ranges: bytes\r\nContent-Type: text/x-test\r\nConnection: keep-alive\r\n\r\nx";
        assert_eq!(text(&g.bytes), want);
    }

    #[test]
    fn a_handler_error_or_panic_is_503_with_nodes_line() {
        let api = handler(|q| {
            let panics = q.headers.iter().any(|(k, v)| k == "x-mode" && v == "panic");
            match path_of(&q.url) {
                "/x" if panics => panic!("boom"),
                "/x" => Err("boom".into()),
                _ => Ok(RouteResponse::new(200, "ok")),
            }
        });
        let mut r = rig(vec![("api.local", api)], None);
        let want = "HTTP/1.1 503 Service Unavailable\r\nContent-Type: text/plain\r\nContent-Length: 19\r\nConnection: keep-alive\r\n\r\nfetch failed: boom\n";
        r.open(1, API);
        let g = r.ask(1, b"GET /x HTTP/1.1\r\n\r\n", whole);
        assert_eq!(text(&g.bytes), want);
        r.open(2, API);
        let g = r.ask(2, b"GET /x HTTP/1.1\r\nX-Mode: panic\r\n\r\n", whole);
        assert_eq!(text(&g.bytes), want);
        assert_eq!(r.lines(), ["[net] fetch http://api.local/x: boom"; 2]);
        r.open(3, API);
        let g = r.ask(3, b"GET /ok HTTP/1.1\r\n\r\n", whole);
        assert!(text(&g.bytes).starts_with("HTTP/1.1 200 OK\r\n"), "{g:?}");
        // The connection whose handler panicked serves on.
        let g = r.ask(2, b"GET /ok HTTP/1.1\r\n\r\n", whole);
        assert!(text(&g.bytes).ends_with("\r\n\r\nok"), "{g:?}");
    }

    #[test]
    fn a_base_route_rewrites_the_prefix_and_forwards_only_cache_headers() {
        let replies = [
            (0, Reply::Status(206)),
            (0, Reply::Total(16)),
            (0, Reply::Length(2)),
        ];
        let s = Server::new(testhttp::img(16), &replies);
        let base = FetchRoute::Base(format!("{}/base/", s.origin()));
        let mut r = rig(vec![("api.local", hi()), ("mirror.test", base)], None);
        r.open(1, MIRROR);
        let req =
            b"GET /a/b?c HTTP/1.1\r\nHost: mirror.test\r\nRange: bytes=0-1\r\nCookie: x\r\n\r\n";
        let g = r.ask(1, req, whole);
        let mut want = b"HTTP/1.1 206 Partial Content\r\nContent-Length: 2\r\nContent-Range: bytes 0-1/16\r\nConnection: keep-alive\r\n\r\n".to_vec();
        want.extend_from_slice(&testhttp::img(16)[..2]);
        assert_eq!(text(&g.bytes), text(&want));
        let e = &s.log()[0];
        let seen = (e.method.as_str(), e.path.as_str(), e.range);
        assert_eq!(seen, ("GET", "/base/a/b?c", Some((0, 2))));
        assert_eq!(e.encoding.as_deref(), Some("identity"));
        let names: Vec<String> = s.headers()[0].iter().map(|(k, _)| k.clone()).collect();
        assert!(names.contains(&"range".to_string()), "{names:?}");
        assert!(!names.contains(&"cookie".to_string()), "{names:?}");
    }

    #[test]
    fn a_gzip_answer_is_decoded_and_chunked() {
        let body = b"hello from the gzip route\n".repeat(200);
        let mut gz = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
        gz.write_all(&body).unwrap();
        let mut zl = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::default());
        zl.write_all(&body).unwrap();
        let files = vec![
            ("base/z".to_string(), gz.finish().unwrap()),
            ("base/d".to_string(), zl.finish().unwrap()),
        ];
        let replies = [
            (0, Reply::Encoding("gzip")),
            (1, Reply::Encoding("deflate")),
        ];
        let s = Server::files(files, &replies);
        let base = FetchRoute::Base(format!("{}/base", s.origin()));
        let mut r = rig(vec![("api.local", hi()), ("mirror.test", base)], None);
        r.open(1, MIRROR);
        for path in ["/z", "/d"] {
            let g = r.ask(1, format!("GET {path} HTTP/1.1\r\n\r\n").as_bytes(), whole);
            let head =
                "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nConnection: keep-alive\r\n\r\n";
            assert!(text(&g.bytes).starts_with(head), "{path}: {g:?}");
            assert!(dechunk(&g.bytes) == body, "{path}");
        }
    }

    #[test]
    fn another_coding_is_502() {
        let s = Server::files(
            vec![("z".into(), b"x".to_vec())],
            &[(0, Reply::Encoding("br"))],
        );
        let base = FetchRoute::Base(s.origin());
        let mut r = rig(vec![("api.local", hi()), ("mirror.test", base)], None);
        r.open(1, MIRROR);
        let g = r.ask(1, b"GET /z HTTP/1.1\r\n\r\n", whole);
        let body = "fetch failed: unsupported content-encoding br\n";
        let want = format!(
            "HTTP/1.1 502 Bad Gateway\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n{body}",
            body.len()
        );
        assert_eq!(text(&g.bytes), want);
        let line = "[net] fetch http://mirror.test/z: unsupported content-encoding br";
        assert_eq!(r.lines(), [line]);
    }

    #[test]
    fn a_base_route_that_cannot_connect_is_503() {
        let (port, _held) = nettest::refused_tcp_port();
        let base = FetchRoute::Base(format!("http://127.0.0.1:{port}"));
        let mut r = rig(vec![("api.local", hi()), ("mirror.test", base)], None);
        r.open(1, MIRROR);
        let g = r.ask(1, b"GET /x HTTP/1.1\r\n\r\n", whole);
        let t = text(&g.bytes);
        let head = "HTTP/1.1 503 Service Unavailable\r\nContent-Type: text/plain\r\n";
        assert!(t.starts_with(head), "{t}");
        let body = t.split_once("\r\n\r\n").unwrap().1;
        let why = body.strip_prefix("fetch failed: ").unwrap().trim_end();
        assert!(!why.is_empty(), "{t}");
        assert_eq!(
            r.lines(),
            [format!("[net] fetch http://mirror.test/x: {why}")]
        );
    }

    #[test]
    fn udp_to_a_routed_address_is_refused() {
        let mut r = rig(two_routes(), Some(true));
        assert!(r.h.be.has_udp());
        r.h.be.udp_open(FlowId(1), SocketAddrV4::new(MIRROR, 80));
        r.h.be.udp_send(FlowId(1), b"x");
        let got = r.h.until(|e| !e.is_empty(), LIMIT);
        let refused = NetError {
            refused: true,
            text: "connection refused".into(),
        };
        assert_eq!(got, [Event::FlowClosed(FlowId(1), Some(refused))]);
        assert!(
            !r.calls().iter().any(|c| c.starts_with("udp_open")),
            "{:?}",
            r.calls()
        );
    }

    #[test]
    fn other_udp_goes_to_the_inner() {
        let mut r = rig(two_routes(), Some(true));
        r.h.be
            .udp_open(FlowId(2), SocketAddrV4::new(Ipv4Addr::new(1, 1, 1, 1), 53));
        r.h.be.udp_send(FlowId(2), b"q");
        r.h.be.udp_close(FlowId(2));
        assert_eq!(
            r.calls(),
            ["udp_open 1.1.1.1:53", "udp_send 2 1", "udp_close 2"]
        );
        assert!(r.h.run_for(Duration::from_millis(50)).is_empty());
    }

    #[test]
    fn no_host_has_no_udp() {
        assert!(!rig(two_routes(), None).h.be.has_udp());
        assert!(!rig(two_routes(), Some(false)).h.be.has_udp());
        assert!(!rig(Vec::new(), None).h.be.has_udp());
    }

    #[test]
    fn another_port_goes_to_the_inner_by_name() {
        let mut r = rig(two_routes(), Some(false));
        r.h.be.connect(ConnId(1), SocketAddrV4::new(MIRROR, 443));
        r.h.be.connect_host(ConnId(2), "Mirror.Test", 8443);
        let other = SocketAddrV4::new(Ipv4Addr::new(1, 1, 1, 1), 443);
        r.h.be.connect(ConnId(3), other);
        r.h.be.connect_host(ConnId(4), "other.test", 443);
        let want = [
            "connect_host mirror.test:443",
            "connect_host mirror.test:8443",
            "connect 1.1.1.1:443",
            "connect_host other.test:443",
        ];
        assert_eq!(r.calls(), want);
        // A routed name on port 80 is served, by name too.
        r.h.be.connect_host(ConnId(5), "API.local", 80);
        r.until(5, |g| g.connected);
        let mut alone = rig(two_routes(), None);
        alone
            .h
            .be
            .connect(ConnId(1), SocketAddrV4::new(MIRROR, 443));
        alone.h.be.connect(ConnId(2), other);
        alone.h.be.connect_host(ConnId(3), "other.test", 443);
        let got = alone.h.until(|e| e.len() >= 3, LIMIT);
        let refused = |text: &str| {
            Some(NetError {
                refused: true,
                text: text.into(),
            })
        };
        let want = [
            Event::Closed(
                ConnId(1),
                refused("connection refused (mirror.test serves port 80 only)"),
            ),
            Event::Closed(ConnId(2), refused("connection refused")),
            Event::Closed(ConnId(3), refused("connection refused")),
        ];
        assert_eq!(got, want);
    }

    #[test]
    fn pause_holds_a_body_after_one_more_data() {
        let body: Arc<Vec<u8>> = Arc::new(testhttp::img(1 << 20));
        let b = body.clone();
        let api = handler(move |_| {
            let res = RouteResponse {
                body: RouteBody::Reader(Box::new(io::Cursor::new(b.to_vec()))),
                ..RouteResponse::new(200, "")
            };
            Ok(res.header("content-length", &b.len().to_string()))
        });
        let mut r = rig(vec![("api.local", api)], None);
        r.open(1, API);
        let first = r.ask(1, b"GET / HTTP/1.1\r\n\r\n", |g| g.data >= 3);
        r.h.be.pause(ConnId(1));
        let held = fold(&r.h.run_for(Duration::from_millis(300)), ConnId(1));
        assert!(held.data <= 1, "{} Data after the pause", held.data);
        r.h.be.resume(ConnId(1));
        let mut bytes = [first.bytes, held.bytes].concat();
        let i = at(&bytes, b"\r\n\r\n").unwrap() + 4;
        let rest = r.until(1, |g| bytes.len() + g.bytes.len() >= i + body.len());
        bytes.extend_from_slice(&rest.bytes);
        let sum = |b: &[u8]| sha2::Sha256::digest(b);
        assert_eq!(bytes.len() - i, body.len());
        assert_eq!(sum(&bytes[i..]), sum(&body));
    }

    #[test]
    fn routed_addresses_skip_the_address_policy() {
        let net = Net {
            policy: Policy {
                allow: vec![Range::parse("10.0.0.0/8").unwrap()],
                ..Policy::open()
            },
            routes: vec![("api.local".into(), hi())],
            ..Net::cli(NetBackendKind::NoHost, None)
        };
        let policy = net.policy.clone();
        let mut h = LoopHarness::with_backend(policy, move |registry, sink, log| {
            make_backend(&net, registry, sink, log)
        });
        h.send(udp(5353, DNS, 53, &dns_query("api.local", 1, 7)));
        let got = h.until(|f| !f.is_empty(), LIMIT);
        let p = &got[0].payload;
        assert_eq!(p[3] & 15, 0, "NOERROR");
        assert_eq!(p[p.len() - 4..], API.octets());
        let mut g = Guest::connect(&mut h, 40000, (API, 80), &MSS_WS);
        g.data = b"GET / HTTP/1.1\r\n\r\n".to_vec();
        g.drive(&mut h, LIMIT, |g| g.got.ends_with(b"hi"));
        assert!(
            g.got.starts_with(b"HTTP/1.1 200 OK\r\n"),
            "{:?}",
            text(&g.got)
        );
        // An address outside the policy is denied.
        let other = Ipv4Addr::new(1, 1, 1, 1);
        h.send(tcp(40001, other, 80, 1000, 0, SYN, &[], &[]));
        let got = h.until(|f| !f.is_empty(), LIMIT);
        assert_eq!(got[0].flags.unwrap() & RST, RST);
        let line = "[net] tcp connect 1.1.1.1:80: denied by the network policy";
        assert!(h.lines().contains(&line.to_string()), "{:?}", h.lines());
    }

    #[test]
    fn a_routed_name_on_another_port_meets_the_address_policy() {
        // localhost on port 8080 goes to Direct by name; 127.0.0.1 is not allowed.
        let net = Net {
            policy: Policy {
                host_loopback: false,
                ..Policy::open()
            },
            routes: vec![("localhost".into(), hi())],
            ..Net::cli(NetBackendKind::Direct, None)
        };
        let policy = net.policy.clone();
        let mut h = LoopHarness::with_backend(policy, move |registry, sink, log| {
            make_backend(&net, registry, sink, log)
        });
        h.send(tcp(40000, API, 8080, 1000, 0, SYN, &[], &[]));
        let got = h.until(|f| !f.is_empty(), LIMIT);
        assert_eq!(got[0].flags.unwrap() & RST, RST, "{got:?}");
        let line = "[net] tcp connect 198.51.100.1:8080: localhost: 127.0.0.1 denied by the network policy";
        assert_eq!(h.lines(), [line]);
    }

    #[test]
    fn the_65th_served_connection_is_reset_with_one_line() {
        let mut r = rig(vec![("api.local", hi())], None);
        for id in 1..=MAX_SERVED as u64 {
            r.open(id, API);
        }
        assert_eq!(r.h.be.serving(), MAX_SERVED);
        r.h.be.connect(ConnId(65), SocketAddrV4::new(API, 80));
        let g = r.until(65, |g| g.closed.is_some());
        assert_eq!((g.connected, g.closed), (false, Some(None)));
        let line = "[net] fetchRoutes: 64 connections are being served; api.local:80 reset";
        assert_eq!(r.lines(), [line]);
        // One that ends makes room.
        r.h.be.end(ConnId(1));
        r.until(1, |g| g.closed.is_some());
        let t = std::time::Instant::now();
        while r.h.be.serving() == MAX_SERVED {
            assert!(t.elapsed() < LIMIT, "the thread did not end");
            thread::sleep(Duration::from_millis(5));
        }
        r.open(66, API);
        assert_eq!(r.lines(), [line]);
    }

    #[test]
    fn parse_head_follows_nodes_rules() {
        let req = parse_head(b"GET /a HTTP/1.1\r\nX-A:  b \r\nConnection: keep-alive");
        let want = Req {
            method: "GET".into(),
            path: "/a".into(),
            headers: vec![
                ("x-a".into(), "b".into()),
                ("connection".into(), "keep-alive".into()),
            ],
            close: false,
            status: None,
        };
        assert_eq!(req, want);
        let status = |h: &[u8]| parse_head(h).status;
        assert_eq!(status(b"GET  /a HTTP/1.1"), Some(400), "two spaces");
        assert_eq!(status(b"GET /a HTTP/1.1 x"), Some(400));
        assert_eq!(status(b"GET /a HTTP/1.1\r\n: b"), Some(400));
        assert_eq!(status(b"PUT /a HTTP/1.1"), Some(405));
        assert_eq!(
            status(b"GET /a HTTP/1.1\r\nTransfer-Encoding: chunked"),
            Some(400)
        );
        assert_eq!(status(b"GET /a HTTP/1.1\r\nContent-Length: 0"), None);
        assert_eq!(
            status(b"GET /a HTTP/1.1\r\nContent-Length: abc"),
            None,
            "NaN"
        );
        assert_eq!(
            status(b"GET /a HTTP/1.1\r\nContent-Length: 0x10"),
            Some(400)
        );
        assert_eq!(
            status(b"GET /a HTTP/1.1\r\nTransfer-Encoding:"),
            None,
            "empty"
        );
        let bad = parse_head(b"HEAD /a HTTP/3");
        assert_eq!((bad.method.as_str(), bad.close), ("HEAD", true));
        // Latin-1: each byte is one char.
        let req = parse_head(b"GET /\xe9 HTTP/1.1");
        assert_eq!(req.path, "/\u{e9}");
    }
}
