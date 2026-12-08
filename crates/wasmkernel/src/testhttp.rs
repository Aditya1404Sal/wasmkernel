// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A Range server on 127.0.0.1 for the HTTP disk tests: one image at `/img`, a redirect to it
//! at `/r/img`, named files at `/NAME` (a release folder), a log of the requests, and answers
//! that go wrong by request index.

use std::io::{BufRead, BufReader, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::Duration;

/// Node's test pattern (test/block.test.ts): byte i = (i * 7 + (i >> 12)) & 255.
pub(crate) fn img(n: usize) -> Vec<u8> {
    (0..n).map(|i| (i * 7 + (i >> 12)) as u8).collect()
}

/// What is wrong with the answer to one request; the replies of one index add up.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Reply {
    /// 200 with the whole image, as a server that knows no Range.
    NoRange,
    /// This status and no body.
    Status(u16),
    /// Half of the body, then the connection closes; the Content-Length stays.
    Short,
    /// A Content-Range one sector after the asked one.
    Misplaced,
    /// 4096 bytes more than asked, and a Content-Length that says so.
    Long,
    /// A body of this many bytes, and a Content-Length that says so.
    Length(u64),
    /// No Content-Length: the body ends where the connection closes.
    NoLength,
    ChangeEtag,
    NoEtag,
    /// A total one sector larger.
    Resized,
    /// This total in the Content-Range, whatever the image's size.
    Total(u64),
    /// This Content-Encoding; the body is the same.
    Encoding(&'static str),
    /// No answer: the connection stays open until the server is dropped.
    Stall,
    /// The answer waits for `release` or the next `pulse`.
    Hold,
    /// The body after its first bytes, this many, waits for `release` or the next `pulse`.
    HoldAfter(u64),
    /// The body after its first bytes, this many, never comes: the connection stays open
    /// until the server is dropped.
    StallAfter(u64),
}

/// One request, in the order the server read them. `range` is `[start, end)`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Entry {
    pub method: String,
    pub path: String,
    pub range: Option<(u64, u64)>,
    /// The Accept-Encoding header.
    pub encoding: Option<String>,
    /// 0: never answered (`Reply::Stall`).
    pub status: u16,
}

struct State {
    log: Vec<Entry>,
    /// Each request's header lines, names lower-cased, in the order they came.
    headers: Vec<Vec<(String, String)>>,
    released: bool,
    /// The pulses so far: each lets the answers held before it go.
    pulses: u64,
    stop: bool,
    /// How long each answer waits before it is written.
    delay: Duration,
    /// Answers written (or given up on) so far.
    answered: usize,
}

struct Shared {
    image: Vec<u8>,
    /// `/NAME` -> its bytes, answered whole (200).
    files: Mutex<Vec<(String, Vec<u8>)>>,
    replies: Vec<(usize, Reply)>,
    addr: SocketAddr,
    state: Mutex<State>,
    changed: Condvar,
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Waits until `f` holds or the server is dropped; true when `f` holds.
    fn wait(&self, f: impl Fn(&State) -> bool) -> bool {
        let mut s = self.lock();
        while !f(&s) && !s.stop {
            s = self.changed.wait(s).unwrap_or_else(PoisonError::into_inner);
        }
        f(&s)
    }
}

pub(crate) struct Server(Arc<Shared>);

impl Server {
    /// Serves `image`; `replies` are `(request index, what is wrong with its answer)`.
    pub(crate) fn new(image: Vec<u8>, replies: &[(usize, Reply)]) -> Server {
        Server::start(image, Vec::new(), replies)
    }

    /// Serves each `(NAME, bytes)` at `/NAME`, as a release folder.
    pub(crate) fn files(files: Vec<(String, Vec<u8>)>, replies: &[(usize, Reply)]) -> Server {
        Server::start(Vec::new(), files, replies)
    }

    fn start(image: Vec<u8>, files: Vec<(String, Vec<u8>)>, replies: &[(usize, Reply)]) -> Server {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let shared = Arc::new(Shared {
            image,
            files: Mutex::new(files),
            replies: replies.to_vec(),
            addr: listener.local_addr().unwrap(),
            state: Mutex::new(State {
                log: Vec::new(),
                headers: Vec::new(),
                released: false,
                pulses: 0,
                stop: false,
                delay: Duration::ZERO,
                answered: 0,
            }),
            changed: Condvar::new(),
        });
        let s = shared.clone();
        thread::spawn(move || {
            for conn in listener.incoming() {
                if s.lock().stop {
                    break;
                }
                if let Ok(conn) = conn {
                    let s = s.clone();
                    thread::spawn(move || serve(conn, &s));
                }
            }
        });
        Server(shared)
    }

    /// `http://127.0.0.1:PORT`.
    pub(crate) fn origin(&self) -> String {
        format!("http://{}", self.0.addr)
    }

    pub(crate) fn url(&self) -> String {
        format!("{}/img", self.origin())
    }

    /// Answers 302 to `url()`.
    pub(crate) fn redirect_url(&self) -> String {
        format!("{}/r/img", self.origin())
    }

    pub(crate) fn image(&self) -> &[u8] {
        &self.0.image
    }

    pub(crate) fn log(&self) -> Vec<Entry> {
        self.0.lock().log.clone()
    }

    /// Every request's header lines, in the order the requests came.
    pub(crate) fn headers(&self) -> Vec<Vec<(String, String)>> {
        self.0.lock().headers.clone()
    }

    /// The `[start, end)` of every request that had a Range, in the order they came.
    pub(crate) fn ranges(&self) -> Vec<(u64, u64)> {
        self.log().iter().filter_map(|e| e.range).collect()
    }

    /// Waits until the server has read `n` requests; fails after 5 s.
    pub(crate) fn seen(&self, n: usize) {
        let s = self.0.lock();
        let wait = Duration::from_secs(5);
        let r = self
            .0
            .changed
            .wait_timeout_while(s, wait, |s| s.log.len() < n);
        let (s, _) = r.unwrap_or_else(PoisonError::into_inner);
        assert!(s.log.len() >= n, "{} of {n} requests in 5 s", s.log.len());
    }

    /// Serves `bytes` at `/NAME` from now on, in place of what was there.
    pub(crate) fn set_file(&self, name: &str, bytes: Vec<u8>) {
        let mut files = self.0.files.lock().unwrap_or_else(PoisonError::into_inner);
        match files.iter_mut().find(|(n, _)| n == name) {
            Some((_, b)) => *b = bytes,
            None => files.push((name.into(), bytes)),
        }
    }

    /// Every answer from now on waits `d` before it is written.
    pub(crate) fn set_delay(&self, d: Duration) {
        self.0.lock().delay = d;
    }

    /// Requests read and not answered yet.
    pub(crate) fn in_flight(&self) -> usize {
        let s = self.0.lock();
        s.log.len().saturating_sub(s.answered)
    }

    /// Lets every held answer go, now and later.
    pub(crate) fn release(&self) {
        self.0.lock().released = true;
        self.0.changed.notify_all();
    }

    /// Lets the answers held now go; later ones are held again.
    pub(crate) fn pulse(&self) {
        self.0.lock().pulses += 1;
        self.0.changed.notify_all();
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        self.0.lock().stop = true;
        self.0.changed.notify_all();
        // Ends the accept loop.
        let _ = TcpStream::connect(self.0.addr);
    }
}

/// An answer before it is written; `length` is the Content-Length header.
struct Answer {
    status: u16,
    content_range: Option<String>,
    length: Option<u64>,
    etag: Option<&'static str>,
    encoding: Option<&'static str>,
    location: Option<String>,
    body: Vec<u8>,
    hold: Option<u64>,
    stall: bool,
    /// The body after `hold` bytes waits for the server's drop, not for `release`.
    stall_body: bool,
}

/// `bytes=A-B` as `[A, B + 1)`, cut at `size`.
fn asked(value: &str, size: u64) -> Option<(u64, u64)> {
    let (a, b) = value.trim().strip_prefix("bytes=")?.split_once('-')?;
    let (a, b): (u64, u64) = (a.parse().ok()?, b.parse().ok()?);
    Some((a, b.checked_add(1)?.min(size)))
}

/// The image bytes `[a, b)`, zeros past the end.
fn bytes(image: &[u8], a: u64, b: u64) -> Vec<u8> {
    let end = (b as usize).min(image.len());
    let mut v = image.get(a as usize..end).unwrap_or_default().to_vec();
    v.resize((b - a) as usize, 0);
    v
}

fn answer(s: &Shared, path: &str, range: Option<(u64, u64)>, replies: &[Reply]) -> Answer {
    let size = s.image.len() as u64;
    let mut a = Answer {
        status: 404,
        content_range: None,
        length: Some(0),
        etag: None,
        encoding: None,
        location: None,
        body: Vec::new(),
        hold: None,
        stall: false,
        stall_body: false,
    };
    let range = range.filter(|_| !replies.contains(&Reply::NoRange));
    let files = s.files.lock().unwrap_or_else(PoisonError::into_inner);
    let file = files
        .iter()
        .find(|(n, _)| path.strip_prefix('/') == Some(n));
    if let Some((_, body)) = file {
        a.status = 200;
        a.body = body.clone();
    }
    let file = file.is_some();
    drop(files);
    match (path, range) {
        _ if file => {}
        ("/r/img", _) => {
            a.status = 302;
            a.location = Some(format!("http://{}/img", s.addr));
        }
        ("/img", Some((start, end))) if start < end => {
            a.status = 206;
            a.content_range = Some(format!("bytes {start}-{}/{size}", end - 1));
            a.body = bytes(&s.image, start, end);
            a.etag = Some("\"img\"");
        }
        ("/img", Some(_)) => {
            a.status = 416;
            a.content_range = Some(format!("bytes */{size}"));
        }
        ("/img", None) => {
            a.status = 200;
            a.body = s.image.clone();
            a.etag = Some("\"img\"");
        }
        _ => {}
    }
    a.length = Some(a.body.len() as u64);
    let (start, end) = range.unwrap_or((0, size));
    let sized = |a: &mut Answer, n: u64| {
        a.body = bytes(&s.image, start, start + n);
        a.length = Some(n);
    };
    for r in replies {
        match *r {
            Reply::NoRange => {}
            Reply::Status(n) => {
                a.status = n;
                a.content_range = None;
                a.body.clear();
                a.length = Some(0);
            }
            Reply::Short => a.body.truncate(a.body.len() / 2),
            Reply::Misplaced => {
                a.content_range = Some(format!("bytes {}-{}/{size}", start + 512, end + 511));
            }
            Reply::Long => sized(&mut a, end - start + 4096),
            Reply::Length(n) => sized(&mut a, n),
            Reply::NoLength => {}
            Reply::ChangeEtag => a.etag = Some("\"other\""),
            Reply::NoEtag => a.etag = None,
            Reply::Resized => {
                a.content_range = Some(format!("bytes {start}-{}/{}", end - 1, size + 512));
            }
            Reply::Total(t) => {
                a.content_range = Some(format!("bytes {start}-{}/{t}", end - 1));
            }
            Reply::Encoding(e) => a.encoding = Some(e),
            Reply::Stall => a.stall = true,
            Reply::Hold => a.hold = Some(0),
            Reply::HoldAfter(n) => a.hold = Some(n),
            Reply::StallAfter(n) => {
                a.hold = Some(n);
                a.stall_body = true;
            }
        }
    }
    if replies.contains(&Reply::NoLength) {
        a.length = None;
    }
    a
}

fn serve(conn: TcpStream, s: &Shared) {
    if answer_one(conn, s) {
        s.lock().answered += 1;
        s.changed.notify_all();
    }
}

/// Reads one request and answers it; true once the request was logged.
fn answer_one(mut conn: TcpStream, s: &Shared) -> bool {
    let _ = conn.set_read_timeout(Some(Duration::from_secs(5)));
    let Ok(read) = conn.try_clone() else {
        return false;
    };
    let mut lines = BufReader::new(read).lines().map_while(Result::ok);
    // None: the connection that ends the accept loop.
    let Some(first) = lines.next() else {
        return false;
    };
    let mut words = first.split_whitespace();
    let method = words.next().unwrap_or_default().to_string();
    let path = words.next().unwrap_or_default().to_string();
    let size = s.image.len() as u64;
    let (mut range, mut encoding, mut headers) = (None, None, Vec::new());
    for line in lines.take_while(|l| !l.is_empty()) {
        let (name, value) = line.split_once(':').unwrap_or_default();
        headers.push((name.to_ascii_lowercase(), value.trim().to_string()));
        match name.to_ascii_lowercase().as_str() {
            "range" => range = asked(value, size),
            "accept-encoding" => encoding = Some(value.trim().to_string()),
            _ => {}
        }
    }
    let (a, pulse) = {
        let mut st = s.lock();
        let index = st.log.len();
        let replies: Vec<Reply> = s
            .replies
            .iter()
            .filter(|(i, _)| *i == index)
            .map(|(_, r)| *r)
            .collect();
        let a = answer(s, &path, range, &replies);
        st.log.push(Entry {
            method,
            path,
            range,
            encoding,
            status: if a.stall { 0 } else { a.status },
        });
        st.headers.push(headers);
        (a, st.pulses)
    };
    let go = |st: &State| st.released || st.pulses > pulse;
    s.changed.notify_all();
    let delay = s.lock().delay;
    if !delay.is_zero() {
        thread::sleep(delay);
    }
    if a.stall {
        s.wait(|_| false);
        return true;
    }
    let mut head = format!("HTTP/1.1 {} X\r\nConnection: close\r\n", a.status);
    for (name, value) in [
        ("Content-Range", a.content_range),
        ("Content-Length", a.length.map(|n| n.to_string())),
        ("ETag", a.etag.map(String::from)),
        ("Content-Encoding", a.encoding.map(String::from)),
        ("Location", a.location),
    ] {
        if let Some(v) = value {
            head.push_str(&format!("{name}: {v}\r\n"));
        }
    }
    head.push_str("\r\n");
    let first = a
        .hold
        .map_or(a.body.len(), |n| (n as usize).min(a.body.len()));
    if a.hold == Some(0) && !s.wait(go) {
        return true;
    }
    // A client that left makes these fail.
    let _ = conn
        .write_all(head.as_bytes())
        .and_then(|()| conn.write_all(&a.body[..first]))
        .and_then(|()| conn.flush());
    if a.hold.is_some_and(|n| n > 0) {
        if a.stall_body {
            s.wait(|_| false);
            return true;
        }
        if !s.wait(go) {
            return true;
        }
    }
    let _ = conn.write_all(&a.body[first..]);
    true
}
