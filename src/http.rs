// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Disks read over HTTP with Range requests (Node's HttpBase, js/core/block.ts): 256 KiB
//! chunks kept in memory, misses fetched on threads, read-ahead for sequential readers.

use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Display;
use std::io::{self, Read};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::Duration;

use ureq::Body;
use ureq::http::Response;

use crate::disk::{Completions, Disk, F_RO, Log, ReadDone, SECTOR, Ticket};

pub(crate) const CHUNK: u64 = 256 << 10;
/// The chunks of one request at most (4 MiB); also the largest read-ahead window.
pub(crate) const MAX_RUN: u64 = 16;
/// The chunks of a reader's first read-ahead window (1 MiB).
const FIRST_WINDOW: u64 = 4;

#[derive(Clone)]
pub(crate) struct HttpConfig {
    /// For the connect, and for each read from the connection.
    pub timeout: Duration,
    /// The fetch threads of one disk: its requests in flight at most.
    pub threads: usize,
}

impl Default for HttpConfig {
    fn default() -> Self {
        HttpConfig {
            timeout: Duration::from_secs(30),
            threads: 4,
        }
    }
}

/// Follows redirects and hands every status to the caller. No proxy from the environment, as
/// Node's fetch.
pub(crate) fn agent(cfg: &HttpConfig) -> ureq::Agent {
    ureq::Agent::config_builder()
        .proxy(None)
        .timeout_connect(Some(cfg.timeout))
        .timeout_per_read(Some(cfg.timeout))
        .http_status_as_error(false)
        .accept_encoding("identity")
        .build()
        .into()
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct HttpStats {
    /// Requests, the open's too, and the body bytes they brought.
    pub requests: u64,
    pub bytes: u64,
    /// Requests for chunks a read missed, and requests ahead of a sequential reader.
    pub lazy: u64,
    pub ahead: u64,
    pub prefetch_bytes: u64,
    pub background_bytes: u64,
}

/// A read that answered `Later`: forgotten when it is answered, so nothing waits for a retry.
struct Waiter {
    /// The chunks of its range that are not here yet.
    missing: Vec<u64>,
    done: Arc<Completions>,
}

/// One Range request for the chunks `[c0, c1)`.
struct Job {
    c0: u64,
    c1: u64,
    ahead: bool,
}

struct State {
    /// Chunk index -> data, kept for the whole run; the last chunk may be short.
    chunks: HashMap<u64, Arc<[u8]>>,
    /// The chunks of the requests queued or running.
    flying: HashSet<u64>,
    waiters: HashMap<Ticket, Waiter>,
    jobs: VecDeque<Job>,
    closed: bool,
    stats: HttpStats,
    /// The chunk after the last read-ahead window, and that window's size (0: no window yet).
    ahead_end: u64,
    ahead_win: u64,
}

impl State {
    /// Chunk `c` is here or on its way.
    fn coming(&self, c: u64) -> bool {
        self.chunks.contains_key(&c) || self.flying.contains(&c)
    }

    fn queue(&mut self, c0: u64, c1: u64, ahead: bool) {
        self.flying.extend(c0..c1);
        self.jobs.push_back(Job { c0, c1, ahead });
        self.stats.requests += 1;
        if ahead {
            self.stats.ahead += 1;
        } else {
            self.stats.lazy += 1;
        }
    }

    /// Node's #readAhead after a read up to chunk `last` that first missed chunk `miss`: a miss
    /// next to a coming chunk, or a read in the last window's second half, starts a window.
    fn read_ahead(&mut self, miss: Option<u64>, last: u64, count: u64) {
        let (end, half) = (self.ahead_end, self.ahead_win.div_ceil(2));
        let twice = self.ahead_win * 2;
        let (from, win) = match miss {
            // A reader that caught up with the last window gets twice its size.
            Some(m) if m > 0 && self.coming(m - 1) && twice > 0 && m == end => (last + 1, twice),
            Some(m) if m > 0 && self.coming(m - 1) => (last + 1, FIRST_WINDOW),
            None if last < end && last >= end.saturating_sub(half) => (end, twice),
            _ => return,
        };
        let win = win.min(MAX_RUN);
        let mut to = from;
        while to < count && to - from < win && !self.coming(to) {
            to += 1;
        }
        if to > from {
            (self.ahead_end, self.ahead_win) = (to, win);
            self.queue(from, to, true);
        }
    }

    /// Forgets the waiters that `of` picks: each is answered by the caller, oldest first.
    fn take_waiters(&mut self, of: impl Fn(&Waiter) -> bool) -> Vec<(Ticket, Arc<Completions>)> {
        let mut taken: Vec<_> = self
            .waiters
            .extract_if(|_, w| of(w))
            .map(|(t, w)| (t, w.done))
            .collect();
        taken.sort_by_key(|(t, _)| t.0);
        taken
    }

    /// Keeps chunk `c` and takes the waiters it completes.
    fn keep(&mut self, c: u64, data: Arc<[u8]>) -> Vec<(Ticket, Arc<Completions>)> {
        self.flying.remove(&c);
        self.chunks.entry(c).or_insert(data);
        for w in self.waiters.values_mut() {
            w.missing.retain(|&m| m != c);
        }
        self.take_waiters(|w| w.missing.is_empty())
    }
}

struct Inner {
    url: String,
    /// The image's bytes, from the open's Content-Range.
    total: u64,
    /// What every later response is held to (Node's #check): None is nothing, "" the size alone.
    validator: Option<String>,
    agent: ureq::Agent,
    log: Log,
    state: Mutex<State>,
    /// A new job, or the close.
    wake: Condvar,
}

/// `bytes A-B/T` of a Content-Range as (A, B, T); T is None for `*`.
fn content_range(v: &str) -> Option<(u64, u64, Option<u64>)> {
    let v = v.trim();
    let (unit, rest) = v.split_at_checked(5)?;
    let (interval, total) = rest.trim_start().split_once('/')?;
    let (a, b) = interval.split_once('-')?;
    let (a, b): (u64, u64) = (a.parse().ok()?, b.parse().ok()?);
    let total = match total {
        "*" => None,
        t => Some(t.parse().ok()?),
    };
    (unit.eq_ignore_ascii_case("bytes") && a <= b).then_some((a, b, total))
}

fn header<'a>(resp: &'a Response<Body>, name: &str) -> Option<&'a str> {
    resp.headers().get(name)?.to_str().ok()
}

/// The ETag, else the Last-Modified, else "".
fn validator(resp: &Response<Body>) -> &str {
    header(resp, "etag")
        .or_else(|| header(resp, "last-modified"))
        .unwrap_or("")
}

fn not_asked(range: Option<&str>) -> String {
    match range {
        Some(r) => format!("Content-Range {r:?} is not the asked range"),
        None => "no Content-Range".into(),
    }
}

/// Gives the body of the bytes `[start, end)` to `keep` chunk by chunk (false: stop). A body
/// without a length is given only after it ended where asked.
fn read_body(
    mut body: impl Read,
    length: Option<u64>,
    (start, end): (u64, u64),
    mut seen: impl FnMut(u64),
    mut keep: impl FnMut(Arc<[u8]>) -> bool,
) -> Result<(), String> {
    const LONG: &str = "longer than asked";
    const SHORT: &str = "short range read";
    const CLOSED: &str = "the disk was closed";
    match length {
        Some(n) if n > end - start => return Err(LONG.into()),
        Some(n) if n < end - start => return Err(SHORT.into()),
        _ => {}
    }
    let mut held = Vec::new();
    let mut at = start;
    while at < end {
        let mut chunk = vec![0; CHUNK.min(end - at) as usize];
        let mut fill = 0;
        while fill < chunk.len() {
            match body.read(&mut chunk[fill..]) {
                Ok(0) => return Err(SHORT.into()),
                Ok(n) => {
                    fill += n;
                    seen(n as u64);
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) => return Err(e.to_string()),
            }
        }
        at += chunk.len() as u64;
        if length.is_none() {
            held.push(chunk.into());
        } else if !keep(chunk.into()) {
            return Err(CLOSED.into());
        }
    }
    // The body's end; reading it also gives the connection back to the agent.
    loop {
        match body.read(&mut [0]) {
            Ok(0) => break,
            Ok(_) => return Err(LONG.into()),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e.to_string()),
        }
    }
    if held.into_iter().all(keep) {
        Ok(())
    } else {
        Err(CLOSED.into())
    }
}

impl Inner {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// A fetch thread: runs the jobs until the disk is closed.
    fn work(&self) {
        loop {
            let job = {
                let mut s = self.lock();
                loop {
                    if s.closed {
                        return;
                    }
                    if let Some(job) = s.jobs.pop_front() {
                        break job;
                    }
                    s = self.wake.wait(s).unwrap_or_else(PoisonError::into_inner);
                }
            };
            self.fetch(&job);
        }
    }

    /// Runs one request. The chunks a failed one did not bring are no longer on their way: a
    /// read's waiters fail, a read-ahead's are ready and their retries ask again.
    fn fetch(&self, job: &Job) {
        let (start, end) = (job.c0 * CHUNK, job.c1.saturating_mul(CHUNK).min(self.total));
        let kind = if job.ahead { "read-ahead" } else { "range" };
        let what = format!("{kind} {start}-{}", end - 1);
        let Err(why) = self.stream(job.c0, start, end) else {
            return;
        };
        let why = format!("{}: {what}: {why}", self.url);
        let waiters = {
            let mut s = self.lock();
            // A closed disk has nobody to answer.
            if s.closed {
                return;
            }
            // The chunks that did come are neither flying nor missing any more.
            let run = job.c0..job.c1;
            s.flying.retain(|c| !run.contains(c));
            s.take_waiters(|w| w.missing.iter().any(|c| run.contains(c)))
        };
        if job.ahead {
            (self.log)(&format!(
                "[host] {}: {what} failed ({why}); reading lazily",
                self.url
            ));
        }
        for (t, done) in waiters {
            if job.ahead {
                done.ready(t);
            } else {
                done.fail(t, why.clone());
            }
        }
    }

    /// Asks for the bytes `[start, end)`, which start chunk `next`, and keeps each chunk when
    /// it has come whole.
    fn stream(&self, mut next: u64, start: u64, end: u64) -> Result<(), String> {
        let resp = self
            .agent
            .get(&self.url)
            .header("Range", format!("bytes={start}-{}", end - 1))
            .call()
            .map_err(|e| e.to_string())?;
        self.check(&resp, start, end)?;
        let length = resp.body().content_length();
        let seen = |n| self.lock().stats.bytes += n;
        let keep = |chunk| {
            let (ready, open) = {
                let mut s = self.lock();
                (s.keep(next, chunk), !s.closed)
            };
            next += 1;
            if open {
                for (t, done) in ready {
                    done.ready(t);
                }
            }
            open
        };
        read_body(
            resp.into_body().into_reader(),
            length,
            (start, end),
            seen,
            keep,
        )
    }

    /// A later response: 206 for the asked interval, and the image that open saw.
    fn check(&self, resp: &Response<Body>, start: u64, end: u64) -> Result<(), String> {
        let status = resp.status().as_u16();
        if status != 206 {
            return Err(format!("HTTP {status}"));
        }
        let range = header(resp, "content-range");
        let total = match range.and_then(content_range) {
            Some((a, b, total)) if (a, b) == (start, end - 1) => total,
            _ => return Err(not_asked(range)),
        };
        let Some(opened) = &self.validator else {
            return Ok(());
        };
        let v = validator(resp);
        if total == Some(self.total) && (opened.is_empty() || v.is_empty() || v == opened) {
            return Ok(());
        }
        let or_none = |v| if str::is_empty(v) { "no validator" } else { v };
        Err(format!(
            "the image changed since it was opened (size {}, {}; opened as {}, {})",
            total.map_or("?".into(), |t| t.to_string()),
            or_none(v),
            self.total,
            or_none(opened)
        ))
    }
}

/// An image on an HTTP server, read with Range requests; never written.
pub(crate) struct HttpDisk {
    inner: Arc<Inner>,
    head: Arc<[u8]>,
    identity: String,
}

impl HttpDisk {
    /// One request for the first chunk, which also tells the size and the validator. `strict`
    /// holds every later response to them; without it, only when there is a validator.
    pub(crate) fn open(
        url: &str,
        strict: bool,
        cfg: &HttpConfig,
        log: Log,
    ) -> Result<HttpDisk, String> {
        let fail = |why: &dyn Display| format!("{url}: {why}");
        let agent = agent(cfg);
        let resp = agent
            .get(url)
            .header("Range", format!("bytes=0-{}", CHUNK - 1))
            .call()
            .map_err(|e| fail(&e))?;
        let status = resp.status();
        if !status.is_success() {
            return Err(fail(&format_args!("HTTP {}", status.as_u16())));
        }
        let range = header(&resp, "content-range").filter(|_| status.as_u16() == 206);
        let Some((a, b, Some(total))) = range.and_then(content_range) else {
            return Err(fail(&"server does not support Range requests"));
        };
        // A smaller image is all in the first chunk.
        let len = CHUNK.min(total);
        if (a, b.checked_add(1)) != (0, Some(len)) {
            return Err(fail(&not_asked(range)));
        }
        let seen = validator(&resp).to_string();
        let length = resp.body().content_length();
        let (mut head, mut bytes) = (Arc::from([]), 0);
        let keep = |chunk| {
            head = chunk;
            true
        };
        read_body(
            resp.into_body().into_reader(),
            length,
            (0, len),
            |n| bytes += n,
            keep,
        )
        .map_err(|e| fail(&format_args!("range 0-{}: {e}", len - 1)))?;
        let identity = format!("{url} {total} {seen}");
        let inner = Arc::new(Inner {
            url: url.to_string(),
            total,
            validator: (strict || !seen.is_empty()).then_some(seen),
            agent,
            log,
            state: Mutex::new(State {
                chunks: HashMap::from([(0, head.clone())]),
                flying: HashSet::new(),
                waiters: HashMap::new(),
                jobs: VecDeque::new(),
                closed: false,
                stats: HttpStats {
                    requests: 1,
                    bytes,
                    ..HttpStats::default()
                },
                ahead_end: 0,
                ahead_win: 0,
            }),
            wake: Condvar::new(),
        });
        // Made before the threads: its drop ends those that did start.
        let disk = HttpDisk {
            inner,
            head,
            identity,
        };
        for i in 0..cfg.threads.max(1) {
            let inner = disk.inner.clone();
            thread::Builder::new()
                .name(format!("http-fetch-{i}"))
                .spawn(move || inner.work())
                .map_err(|e| fail(&format_args!("cannot start a fetch thread: {e}")))?;
        }
        Ok(disk)
    }

    /// The first bytes of the image, a chunk at most: what the open's request brought.
    #[allow(dead_code)] // for the check of a distro image, which takes no URL yet
    pub(crate) fn head(&self) -> &[u8] {
        &self.head
    }

    /// `URL SIZE VALIDATOR`, Node's name for this base.
    #[allow(dead_code)] // names the base in a snapshot, which this host does not have yet
    pub(crate) fn identity(&self) -> &str {
        &self.identity
    }

    #[allow(dead_code)] // for a --stats disk line, which this host does not have yet
    pub(crate) fn stats(&self) -> HttpStats {
        self.inner.lock().stats.clone()
    }
}

impl Disk for HttpDisk {
    fn size(&self) -> u64 {
        self.inner.total / SECTOR * SECTOR
    }

    fn flags(&self) -> u32 {
        F_RO
    }

    fn read(
        &mut self,
        off: u64,
        buf: &mut [u8],
        t: Ticket,
        done: &Arc<Completions>,
    ) -> io::Result<ReadDone> {
        let end = off
            .checked_add(buf.len() as u64)
            .filter(|&e| e <= self.size())
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "past the end"))?;
        if buf.is_empty() {
            return Ok(ReadDone::Now);
        }
        let (c0, c1) = (off / CHUNK, (end - 1) / CHUNK);
        let mut s = self.inner.lock();
        let queued = s.jobs.len();
        // Chunks not here are waited for; those not on their way go out in runs.
        let (mut missing, mut miss, mut run) = (Vec::new(), None, None);
        for c in c0..=c1 {
            if !s.chunks.contains_key(&c) {
                missing.push(c);
            }
            if s.coming(c) {
                if let Some(first) = run.take() {
                    s.queue(first, c, false);
                }
                continue;
            }
            miss.get_or_insert(c);
            let first = *run.get_or_insert(c);
            if c + 1 - first >= MAX_RUN {
                s.queue(first, c + 1, false);
                run = None;
            }
        }
        if let Some(first) = run {
            s.queue(first, c1 + 1, false);
        }
        s.read_ahead(miss, c1, self.inner.total.div_ceil(CHUNK));
        let wake = s.jobs.len() > queued;
        let now = missing.is_empty();
        if now {
            for c in c0..=c1 {
                let at = c * CHUNK;
                let (a, b) = (off.max(at), end.min(at.saturating_add(CHUNK)));
                let from = &s.chunks[&c][(a - at) as usize..(b - at) as usize];
                buf[(a - off) as usize..(b - off) as usize].copy_from_slice(from);
            }
        } else {
            let done = done.clone();
            s.waiters.insert(t, Waiter { missing, done });
        }
        drop(s);
        if wake {
            self.inner.wake.notify_all();
        }
        Ok(if now { ReadDone::Now } else { ReadDone::Later })
    }

    fn write(&mut self, _off: u64, _data: &[u8]) -> io::Result<()> {
        Err(io::ErrorKind::ReadOnlyFilesystem.into())
    }
}

impl Drop for HttpDisk {
    fn drop(&mut self) {
        self.inner.lock().closed = true;
        self.inner.wake.notify_all();
        // Ends the requests in flight now; their threads end by themselves, and nobody waits.
        self.inner.agent.clone().shutdown();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::console::Control;
    use crate::disk::Overlay;
    use crate::testhttp::{Entry, Reply, Server, img};
    use std::process::Command;
    use std::sync::Weak;
    use std::time::Instant;

    const C: u64 = CHUNK;
    const MIB: usize = 1 << 20;

    /// The answers of one test's reads, and the control they wake.
    struct Done(Arc<Control>, Arc<Completions>);

    impl Done {
        fn new() -> Done {
            let control = Control::new();
            Done(control.clone(), Completions::new(control))
        }

        /// The next completion; fails after 5 s.
        fn wait(&self) -> (Ticket, Result<(), String>) {
            let start = Instant::now();
            loop {
                if let Some(answer) = self.1.take() {
                    return answer;
                }
                let left = Duration::from_secs(5).checked_sub(start.elapsed());
                self.0
                    .wait_idle(Some(left.expect("no completion within 5 s")));
            }
        }
    }

    /// A disk on `url`, and the lines it logs.
    fn open_url(url: &str, strict: bool, cfg: &HttpConfig) -> (HttpDisk, Arc<Mutex<Vec<String>>>) {
        let lines = Arc::new(Mutex::new(Vec::new()));
        let l = lines.clone();
        let log: Log = Arc::new(move |line: &str| l.lock().unwrap().push(line.to_string()));
        (HttpDisk::open(url, strict, cfg, log).unwrap(), lines)
    }

    fn open(s: &Server, strict: bool) -> HttpDisk {
        open_url(&s.url(), strict, &HttpConfig::default()).0
    }

    fn open_err(s: &Server) -> String {
        let log: Log = Arc::new(|_: &str| {});
        let Err(e) = HttpDisk::open(&s.url(), true, &HttpConfig::default(), log) else {
            panic!("opened");
        };
        assert!(e.starts_with(&format!("{}: ", s.url())), "{e}");
        e
    }

    /// One read call.
    fn read(d: &mut dyn Disk, off: u64, n: usize, t: u64, done: &Done) -> (ReadDone, Vec<u8>) {
        let mut buf = vec![0xee; n];
        let r = d.read(off, &mut buf, Ticket(t), &done.1).unwrap();
        (r, buf)
    }

    /// A read through its `Later` answers; panics when one fails.
    fn fetch(d: &mut dyn Disk, off: u64, n: usize, done: &Done) -> Vec<u8> {
        loop {
            let (r, buf) = read(d, off, n, 7, done);
            if r == ReadDone::Now {
                return buf;
            }
            assert_eq!(done.wait(), (Ticket(7), Ok(())));
        }
    }

    /// A read that is `Later` and then fails: why.
    fn failure(d: &mut dyn Disk, off: u64, n: usize, done: &Done) -> String {
        assert_eq!(read(d, off, n, 3, done).0, ReadDone::Later);
        let (t, answer) = done.wait();
        assert_eq!(t, Ticket(3));
        answer.unwrap_err()
    }

    /// Waits until no fetch is queued or running.
    fn settled(d: &HttpDisk) {
        let start = Instant::now();
        while !d.inner.lock().flying.is_empty() {
            assert!(
                start.elapsed() < Duration::from_secs(5),
                "fetches never end"
            );
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    fn here(d: &HttpDisk, c: u64) -> bool {
        d.inner.lock().chunks.contains_key(&c)
    }

    fn slice(s: &Server, off: u64, n: usize) -> &[u8] {
        &s.image()[off as usize..off as usize + n]
    }

    #[test]
    fn open_needs_206_and_a_total_size() {
        let s = Server::new(img(MIB), &[(0, Reply::NoRange)]);
        let e = open_err(&s);
        assert!(
            e.ends_with(": server does not support Range requests"),
            "{e}"
        );
        let s = Server::new(img(MIB), &[(0, Reply::Status(500))]);
        assert_eq!(open_err(&s), format!("{}: HTTP 500", s.url()));
        // 206, but no Content-Range to tell the total.
        let s = Server::new(img(MIB), &[(0, Reply::Status(206))]);
        let e = open_err(&s);
        assert!(
            e.ends_with(": server does not support Range requests"),
            "{e}"
        );
    }

    #[test]
    fn open_keeps_chunk_0_and_the_identity() {
        let s = Server::new(img(MIB), &[]);
        let mut d = open(&s, true);
        let get = Entry {
            method: "GET".into(),
            path: "/img".into(),
            range: Some((0, 262144)),
            encoding: Some("identity".into()),
            status: 206,
        };
        assert_eq!(s.log(), [get]);
        let done = Done::new();
        let (r, buf) = read(&mut d, 0, 4096, 0, &done);
        assert_eq!(r, ReadDone::Now);
        assert_eq!(buf, slice(&s, 0, 4096));
        assert_eq!(d.identity(), format!("{} 1048576 \"img\"", s.url()));
        assert_eq!(d.head(), slice(&s, 0, C as usize));
        assert_eq!((d.size(), d.flags()), (1 << 20, F_RO));
        assert!(d.write(0, &[0; 512]).is_err());
        let want = HttpStats {
            requests: 1,
            bytes: C,
            ..HttpStats::default()
        };
        assert_eq!(d.stats(), want);
        assert_eq!(s.log().len(), 1);
    }

    #[test]
    fn a_small_image_is_one_short_chunk() {
        // 1000 bytes: the server answers bytes 0-999/1000, and the disk has one whole sector.
        let s = Server::new(img(1000), &[]);
        let mut d = open(&s, true);
        assert_eq!(d.size(), 512);
        assert_eq!(d.head(), s.image());
        assert_eq!(fetch(&mut d, 0, 512, &Done::new()), slice(&s, 0, 512));
        assert_eq!(d.identity(), format!("{} 1000 \"img\"", s.url()));
    }

    #[test]
    fn the_first_body_must_have_the_asked_length() {
        let cases: [(&[Reply], &str); 6] = [
            (&[Reply::Short], "range 0-262143: "),
            (
                &[Reply::Short, Reply::NoLength],
                "range 0-262143: short range read",
            ),
            (
                &[Reply::Length(C - 512)],
                "range 0-262143: short range read",
            ),
            (&[Reply::Long], "range 0-262143: longer than asked"),
            (
                &[Reply::Long, Reply::NoLength],
                "range 0-262143: longer than asked",
            ),
            (&[Reply::Misplaced], "Content-Range"),
        ];
        for (replies, why) in cases {
            let replies: Vec<_> = replies.iter().map(|r| (0, *r)).collect();
            let s = Server::new(img(MIB), &replies);
            let e = open_err(&s);
            assert!(e.contains(why), "{replies:?}: {e}");
        }
    }

    #[test]
    fn a_miss_is_later_then_ready_and_right() {
        let s = Server::new(img(2 * MIB), &[]);
        let mut d = open(&s, true);
        let done = Done::new();
        let (r, buf) = read(&mut d, 3 * C, 4096, 5, &done);
        // A read that waits leaves its buffer alone.
        assert_eq!((r, buf), (ReadDone::Later, vec![0xee; 4096]));
        assert_eq!(done.wait(), (Ticket(5), Ok(())));
        assert!(d.inner.lock().waiters.is_empty());
        let (r, buf) = read(&mut d, 3 * C, 4096, 5, &done);
        assert_eq!(r, ReadDone::Now);
        assert_eq!(buf, slice(&s, 3 * C, 4096));
        assert_eq!(s.ranges(), [(0, C), (3 * C, 4 * C)]);
        let want = HttpStats {
            requests: 2,
            bytes: 2 * C,
            lazy: 1,
            ..HttpStats::default()
        };
        assert_eq!(d.stats(), want);
        assert!(!done.1.any(), "one answer for one wait");
    }

    #[test]
    fn misses_are_merged_into_runs_of_4_mib() {
        let s = Server::new(img(8 * MIB), &[]);
        let mut d = open(&s, true);
        // Chunks 2..=25, and chunk 1 is not here: no read-ahead.
        let got = fetch(&mut d, 2 * C, 24 * C as usize, &Done::new());
        assert!(got == slice(&s, 2 * C, 24 * C as usize));
        let mut ranges = s.ranges();
        ranges.sort();
        assert_eq!(ranges, [(0, C), (2 * C, 18 * C), (18 * C, 26 * C)]);
        let st = d.stats();
        assert_eq!((st.requests, st.lazy, st.ahead), (3, 2, 0));
    }

    #[test]
    fn a_read_waits_for_chunks_in_flight_without_asking_again() {
        let s = Server::new(img(2 * MIB), &[(1, Reply::Hold)]);
        let mut d = open(&s, true);
        let done = Done::new();
        assert_eq!(read(&mut d, 3 * C, 4096, 1, &done).0, ReadDone::Later);
        assert_eq!(read(&mut d, 3 * C + 8192, 512, 2, &done).0, ReadDone::Later);
        s.release();
        let mut tickets = [done.wait(), done.wait()].map(|(t, r)| (t.0, r));
        tickets.sort();
        assert_eq!(tickets, [(1, Ok(())), (2, Ok(()))]);
        assert_eq!(s.ranges(), [(0, C), (3 * C, 4 * C)]);
        assert_eq!(d.stats().lazy, 1);
    }

    #[test]
    fn read_ahead_windows_grow_to_4_mib() {
        let s = Server::new(img(16 * MIB), &[]);
        let mut d = open(&s, true);
        let done = Done::new();
        let step = 128 << 10;
        for off in (C..12 * MIB as u64).step_by(step) {
            let got = fetch(&mut d, off, step, &done);
            assert!(got == slice(&s, off, step), "bytes at {off}");
        }
        settled(&d);
        // 11.75 MiB: 47 chunks. Without read-ahead every chunk is a request of its own.
        let st = d.stats();
        assert!(st.ahead >= 3, "{st:?}");
        assert!(st.lazy <= 3, "{st:?}");
        let ranges = s.ranges();
        let largest = ranges[1..].iter().map(|(a, e)| (e - a) / C).max();
        assert_eq!(largest, Some(16), "{ranges:?}");
        assert!(ranges.iter().all(|&(_, e)| e <= 16 * MIB as u64));
        assert_eq!(st.bytes, ranges.iter().map(|(a, e)| e - a).sum::<u64>());
        // No chunk was asked for twice.
        let mut sorted = ranges.clone();
        sorted.sort();
        assert!(sorted.windows(2).all(|w| w[0].1 <= w[1].0), "{sorted:?}");
        assert_eq!(st.requests, ranges.len() as u64);
        assert_eq!(st.requests, 1 + st.lazy + st.ahead);
    }

    #[test]
    fn a_window_stops_at_the_end_of_the_image() {
        // 6 chunks and a half: the window after chunk 5 is the half chunk alone.
        let s = Server::new(img(6 * C as usize + 131072), &[]);
        let mut d = open(&s, true);
        let done = Done::new();
        fetch(&mut d, 4 * C, 4096, &done);
        let got = fetch(&mut d, 5 * C, 4096, &done);
        assert_eq!(got, slice(&s, 5 * C, 4096));
        settled(&d);
        let mut ranges = s.ranges();
        ranges.sort();
        let end = 6 * C + 131072;
        assert_eq!(
            ranges,
            [(0, C), (4 * C, 5 * C), (5 * C, 6 * C), (6 * C, end)]
        );
        let st = d.stats();
        assert_eq!((st.lazy, st.ahead, st.bytes), (2, 1, 3 * C + 131072));
        assert_eq!(read(&mut d, end - 512, 512, 0, &done).0, ReadDone::Now);
    }

    #[test]
    fn scattered_reads_fetch_only_their_chunks() {
        let s = Server::new(img(16 * MIB), &[]);
        let mut d = open(&s, false);
        let done = Done::new();
        for c in [9, 3, 30, 17, 50] {
            let got = fetch(&mut d, c * C + 512, 4096, &done);
            assert_eq!(got, slice(&s, c * C + 512, 4096));
        }
        let st = d.stats();
        assert_eq!((st.lazy, st.ahead, st.requests), (5, 0, 6));
    }

    #[test]
    fn a_misplaced_interval_fails_the_request() {
        let s = Server::new(img(2 * MIB), &[(1, Reply::Misplaced)]);
        let mut d = open(&s, true);
        let done = Done::new();
        let why = failure(&mut d, 3 * C, 4096, &done);
        let want = format!(
            "{}: range 786432-1048575: Content-Range \"bytes 786944-1049087/2097152\" is not the asked range",
            s.url()
        );
        assert_eq!(why, want);
        assert!(!here(&d, 3) && d.inner.lock().waiters.is_empty());
        assert_eq!(fetch(&mut d, 3 * C, 4096, &done), slice(&s, 3 * C, 4096));
    }

    #[test]
    fn a_status_that_is_not_206_fails_the_request() {
        let s = Server::new(
            img(2 * MIB),
            &[(1, Reply::Status(503)), (2, Reply::NoRange)],
        );
        let mut d = open(&s, true);
        let done = Done::new();
        let why = failure(&mut d, 3 * C, 4096, &done);
        assert_eq!(why, format!("{}: range 786432-1048575: HTTP 503", s.url()));
        let why = failure(&mut d, 3 * C, 4096, &done);
        assert_eq!(why, format!("{}: range 786432-1048575: HTTP 200", s.url()));
        assert!(!here(&d, 3));
    }

    #[test]
    fn a_connection_closed_mid_body_fails_the_request() {
        let s = Server::new(img(2 * MIB), &[(1, Reply::Short)]);
        let mut d = open(&s, true);
        let done = Done::new();
        let why = failure(&mut d, 3 * C, 4096, &done);
        let prefix = format!("{}: range 786432-1048575: ", s.url());
        assert!(why.starts_with(&prefix), "{why}");
        assert!(!here(&d, 3) && d.inner.lock().waiters.is_empty());
        // The chunk is asked for again.
        assert_eq!(read(&mut d, 3 * C, 4096, 4, &done).0, ReadDone::Later);
        assert_eq!(done.wait(), (Ticket(4), Ok(())));
        assert_eq!(fetch(&mut d, 3 * C, 4096, &done), slice(&s, 3 * C, 4096));
        assert_eq!(s.ranges().len(), 3);
    }

    #[test]
    fn a_run_cut_between_chunks_keeps_its_whole_chunks() {
        // Chunks 3 and 4 in one run; the connection closes after chunk 3.
        let s = Server::new(img(2 * MIB), &[(1, Reply::Short)]);
        let mut d = open(&s, true);
        let done = Done::new();
        failure(&mut d, 3 * C, 2 * C as usize, &done);
        assert!(here(&d, 3) && !here(&d, 4));
        assert!(d.inner.lock().flying.is_empty());
        let (r, buf) = read(&mut d, 3 * C, 4096, 0, &done);
        assert_eq!((r, &buf[..]), (ReadDone::Now, slice(&s, 3 * C, 4096)));
    }

    #[test]
    fn a_body_longer_than_asked_fails_the_request() {
        // Chunks 3 and 4 in one run. Without a Content-Length only the end of the body says
        // how long it is, and by then chunk 3 has come whole.
        for replies in [&[Reply::Long][..], &[Reply::Long, Reply::NoLength]] {
            let replies: Vec<_> = replies.iter().map(|r| (1, *r)).collect();
            let s = Server::new(img(2 * MIB), &replies);
            let mut d = open(&s, true);
            let done = Done::new();
            let why = failure(&mut d, 3 * C, 2 * C as usize, &done);
            let want = format!("{}: range 786432-1310719: longer than asked", s.url());
            assert_eq!(why, want, "{replies:?}");
            assert!(!here(&d, 3) && !here(&d, 4), "{replies:?}");
            let st = d.inner.lock();
            assert_eq!((st.chunks.len(), st.flying.len()), (1, 0), "{replies:?}");
        }
    }

    #[test]
    fn a_body_shorter_than_asked_fails_the_request() {
        for replies in [
            &[Reply::Length(2 * C - 512)][..],
            &[Reply::Short, Reply::NoLength],
        ] {
            let replies: Vec<_> = replies.iter().map(|r| (1, *r)).collect();
            let s = Server::new(img(2 * MIB), &replies);
            let mut d = open(&s, true);
            let done = Done::new();
            let why = failure(&mut d, 3 * C, 2 * C as usize, &done);
            let want = format!("{}: range 786432-1310719: short range read", s.url());
            assert_eq!(why, want, "{replies:?}");
            // Chunk 3 came whole, but a body of unknown length is kept only when it ends right.
            assert_eq!(d.inner.lock().chunks.len(), 1, "{replies:?}");
        }
    }

    #[test]
    fn a_body_without_a_length_is_kept_when_it_ends_where_asked() {
        let s = Server::new(img(2 * MIB), &[(1, Reply::NoLength)]);
        let mut d = open(&s, true);
        let got = fetch(&mut d, 3 * C, 2 * C as usize, &Done::new());
        assert!(got == slice(&s, 3 * C, 2 * C as usize));
        assert_eq!(d.stats().bytes, 3 * C);
    }

    #[test]
    fn a_changed_image_fails_a_strict_disk() {
        for (reply, strict) in [
            (Reply::ChangeEtag, true),
            (Reply::Resized, true),
            // Not strict, but open saw a validator.
            (Reply::ChangeEtag, false),
            (Reply::Resized, false),
        ] {
            let s = Server::new(img(2 * MIB), &[(1, reply)]);
            let mut d = open(&s, strict);
            let why = failure(&mut d, 3 * C, 4096, &Done::new());
            assert!(
                why.contains("range 786432-1048575: the image changed since it was opened (size "),
                "{reply:?} {strict}: {why}"
            );
            assert!(!here(&d, 3));
        }
        let s = Server::new(img(2 * MIB), &[(1, Reply::ChangeEtag)]);
        let mut d = open(&s, true);
        let why = failure(&mut d, 3 * C, 4096, &Done::new());
        let want = format!(
            "{}: range 786432-1048575: the image changed since it was opened (size 2097152, \"other\"; opened as 2097152, \"img\")",
            s.url()
        );
        assert_eq!(why, want);
    }

    #[test]
    fn a_response_without_a_validator_passes() {
        let s = Server::new(img(2 * MIB), &[(1, Reply::NoEtag)]);
        let mut d = open(&s, true);
        assert_eq!(
            fetch(&mut d, 3 * C, 4096, &Done::new()),
            slice(&s, 3 * C, 4096)
        );
    }

    #[test]
    fn a_disk_opened_without_a_validator_checks_none_unless_strict() {
        let replies = [
            (0, Reply::NoEtag),
            (1, Reply::ChangeEtag),
            (2, Reply::Resized),
        ];
        let s = Server::new(img(2 * MIB), &replies);
        let mut d = open(&s, false);
        assert_eq!(d.identity(), format!("{} 2097152 ", s.url()));
        let done = Done::new();
        assert_eq!(fetch(&mut d, 3 * C, 4096, &done), slice(&s, 3 * C, 4096));
        assert_eq!(fetch(&mut d, 5 * C, 4096, &done), slice(&s, 5 * C, 4096));
        // Strict: the size is held, and there is no validator to hold.
        let s = Server::new(img(2 * MIB), &replies);
        let mut d = open(&s, true);
        assert_eq!(fetch(&mut d, 3 * C, 4096, &done), slice(&s, 3 * C, 4096));
        let why = failure(&mut d, 5 * C, 4096, &done);
        assert!(
            why.ends_with("(size 2097664, \"img\"; opened as 2097152, no validator)"),
            "{why}"
        );
    }

    #[test]
    fn a_stalled_server_fails_after_the_timeout() {
        let s = Server::new(img(2 * MIB), &[(1, Reply::Stall)]);
        let cfg = HttpConfig {
            timeout: Duration::from_millis(300),
            ..HttpConfig::default()
        };
        let (mut d, _) = open_url(&s.url(), true, &cfg);
        let start = Instant::now();
        let why = failure(&mut d, 3 * C, 4096, &Done::new());
        let took = start.elapsed();
        assert!(why.contains("range 786432-1048575: "), "{why}");
        assert!(
            took >= Duration::from_millis(300) && took < Duration::from_secs(2),
            "{took:?}"
        );
    }

    #[test]
    fn redirects_keep_the_range() {
        let s = Server::new(img(2 * MIB), &[]);
        let (mut d, _) = open_url(&s.redirect_url(), true, &HttpConfig::default());
        assert_eq!(
            d.identity(),
            format!("{} 2097152 \"img\"", s.redirect_url())
        );
        let got = fetch(&mut d, 3 * C, 4096, &Done::new());
        assert_eq!(got, slice(&s, 3 * C, 4096));
        let seen: Vec<_> = s
            .log()
            .into_iter()
            .map(|e| (e.path, e.range, e.status))
            .collect();
        let (first, miss) = (Some((0, C)), Some((3 * C, 4 * C)));
        let want = [
            ("/r/img".to_string(), first, 302),
            ("/img".to_string(), first, 206),
            ("/r/img".to_string(), miss, 302),
            ("/img".to_string(), miss, 206),
        ];
        assert_eq!(seen, want);
        // A request is one the disk made, not one the server saw.
        assert_eq!(d.stats().requests, 2);
    }

    #[test]
    fn an_overlay_over_http_keeps_writes_in_memory() {
        let s = Server::new(img(2 * MIB), &[]);
        let mut d = Overlay::new(Box::new(open(&s, false)));
        let done = Done::new();
        // Chunk 1 is not here, and the write does not need it.
        d.write(C + 512, &[0xa5; 512]).unwrap();
        assert_eq!(s.log().len(), 1);
        let (r, _) = read(&mut d, C, 4096, 9, &done);
        assert_eq!(r, ReadDone::Later);
        assert_eq!(done.wait(), (Ticket(9), Ok(())));
        let (r, buf) = read(&mut d, C, 4096, 9, &done);
        assert_eq!(r, ReadDone::Now);
        let mut want = slice(&s, C, 4096).to_vec();
        want[512..1024].fill(0xa5);
        assert_eq!(buf, want);
        assert!(s.log().iter().all(|e| e.method == "GET"), "{:?}", s.log());
    }

    #[test]
    fn a_waiter_is_forgotten_when_it_is_answered_not_at_the_retry() {
        let s = Server::new(img(2 * C as usize), &[(1, Reply::Hold)]);
        let http = open(&s, false);
        let inner = http.inner.clone();
        let mut d = Overlay::new(Box::new(http));
        let done = Done::new();
        assert_eq!(read(&mut d, C, 4096, 9, &done).0, ReadDone::Later);
        assert_eq!(inner.lock().waiters.len(), 1);
        // The guest writes the whole range before the answer: the retry never asks the base.
        d.write(C, &[0xa5; 4096]).unwrap();
        s.release();
        assert_eq!(done.wait(), (Ticket(9), Ok(())));
        assert!(inner.lock().waiters.is_empty());
        let (r, buf) = read(&mut d, C, 4096, 9, &done);
        assert_eq!((r, buf), (ReadDone::Now, vec![0xa5; 4096]));
        assert!(inner.lock().waiters.is_empty() && !done.1.any());
        assert_eq!(s.log().len(), 2);
    }

    /// A disk whose chunks 1..6 are here and whose last window ends at chunk 6; the next
    /// request (index 3) is the read-ahead of chunks 6..14, which the read of chunk 4 starts.
    fn before_the_second_window(s: &Server, done: &Done) -> (HttpDisk, Arc<Mutex<Vec<String>>>) {
        let (mut d, lines) = open_url(&s.url(), false, &HttpConfig::default());
        fetch(&mut d, C, 4096, done);
        settled(&d);
        assert_eq!(s.ranges().len(), 3);
        assert_eq!(read(&mut d, 4 * C, 4096, 0, done).0, ReadDone::Now);
        (d, lines)
    }

    #[test]
    fn a_failed_read_ahead_leaves_its_chunks_to_lazy_reads() {
        let s = Server::new(img(8 * MIB), &[(3, Reply::Hold), (3, Reply::Status(500))]);
        let done = Done::new();
        let (mut d, lines) = before_the_second_window(&s, &done);
        // Chunk 6 is on its way with the window.
        assert_eq!(read(&mut d, 6 * C, 4096, 1, &done).0, ReadDone::Later);
        s.seen(4);
        s.release();
        // Ready, not failed: the retry asks for the chunk itself.
        assert_eq!(done.wait(), (Ticket(1), Ok(())));
        assert!(d.inner.lock().waiters.is_empty());
        assert_eq!(fetch(&mut d, 6 * C, 4096, &done), slice(&s, 6 * C, 4096));
        settled(&d);
        let url = s.url();
        let line = format!(
            "[host] {url}: read-ahead 1572864-3670015 failed ({url}: read-ahead 1572864-3670015: HTTP 500); reading lazily"
        );
        assert_eq!(*lines.lock().unwrap(), [line]);
        assert!(s.ranges().contains(&(6 * C, 7 * C)), "{:?}", s.ranges());
        // A lazy read fails loudly.
        let s = Server::new(img(8 * MIB), &[(1, Reply::Status(500))]);
        let (mut d, lines) = open_url(&s.url(), false, &HttpConfig::default());
        let why = failure(&mut d, 6 * C, 4096, &done);
        assert!(why.ends_with("HTTP 500"), "{why}");
        assert!(lines.lock().unwrap().is_empty());
    }

    #[test]
    fn chunks_arrive_streamed_so_a_read_waits_only_for_its_own() {
        let s = Server::new(img(8 * MIB), &[(3, Reply::HoldAfter(C))]);
        let done = Done::new();
        let (mut d, _) = before_the_second_window(&s, &done);
        s.seen(4);
        assert_eq!(s.ranges().last(), Some(&(6 * C, 14 * C)));
        // Chunk 6 comes while the rest of its request is held.
        assert_eq!(fetch(&mut d, 6 * C, 4096, &done), slice(&s, 6 * C, 4096));
        assert_eq!(read(&mut d, 7 * C, 4096, 2, &done).0, ReadDone::Later);
        assert!(!done.1.any());
        s.release();
        assert_eq!(done.wait(), (Ticket(2), Ok(())));
        assert_eq!(fetch(&mut d, 7 * C, 4096, &done), slice(&s, 7 * C, 4096));
        assert_eq!(s.ranges().len(), 4);
    }

    #[test]
    fn dropping_the_disk_ends_its_fetch_threads() {
        let s = Server::new(img(2 * MIB), &[(1, Reply::Stall)]);
        let mut d = open(&s, true);
        let done = Done::new();
        assert_eq!(read(&mut d, 3 * C, 4096, 1, &done).0, ReadDone::Later);
        s.seen(2);
        let inner: Weak<Inner> = Arc::downgrade(&d.inner);
        let start = Instant::now();
        drop(d);
        assert!(start.elapsed() < Duration::from_millis(500), "drop waited");
        // Every thread has let go, the one in the stalled request too (the timeout is 30 s).
        while inner.strong_count() > 0 {
            assert!(start.elapsed() < Duration::from_secs(2), "threads live on");
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(!done.1.any(), "a closed disk answers nobody");
    }

    #[test]
    fn a_proxy_in_the_environment_is_not_used() {
        // The variables are set in a child process: the tests of this one share theirs.
        if let Ok(url) = std::env::var("UNKERNEL_TEST_DIRECT_URL") {
            open_url(&url, true, &HttpConfig::default());
            return;
        }
        let (direct, proxy) = (Server::new(img(4096), &[]), Server::new(Vec::new(), &[]));
        let names = ["ALL_PROXY", "HTTPS_PROXY", "HTTP_PROXY"];
        let lower = names.map(|n| n.to_lowercase());
        let out = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "http::tests::a_proxy_in_the_environment_is_not_used",
            ])
            .env("UNKERNEL_TEST_DIRECT_URL", direct.url())
            .envs(names.iter().map(|n| (n, proxy.origin())))
            .envs(lower.iter().map(|n| (n, proxy.origin())))
            .env_remove("NO_PROXY")
            .env_remove("no_proxy")
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success() && text.contains("1 passed"), "{text}");
        assert_eq!(direct.ranges(), [(0, 4096)]);
        assert!(proxy.log().is_empty(), "{:?}", proxy.log());
        assert!(agent(&HttpConfig::default()).config().proxy().is_none());
    }

    #[test]
    fn an_https_url_fails_cleanly_on_a_server_without_tls() {
        let s = Server::new(img(4096), &[]);
        let url = s.url().replace("http://", "https://");
        let log: Log = Arc::new(|_: &str| {});
        let Err(e) = HttpDisk::open(&url, true, &HttpConfig::default(), log) else {
            panic!("opened");
        };
        assert!(e.starts_with(&format!("{url}: ")), "{e}");
    }

    #[test]
    fn content_range_is_read_strictly() {
        assert_eq!(content_range("bytes 0-99/1000"), Some((0, 99, Some(1000))));
        assert_eq!(content_range(" Bytes  5-5/* "), Some((5, 5, None)));
        for bad in [
            "",
            "bytes",
            "bytes 0-99",
            "bytes */1000",
            "bytes 99-0/1000",
            "bytes 0-99/x",
            "bytes -1-99/1000",
            "bytes 0-99999999999999999999/1000",
            "items 0-99/1000",
            "bytes 0 - 99/1000",
        ] {
            assert_eq!(content_range(bad), None, "{bad}");
        }
    }
}
