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
use crate::images;
use crate::snapshot::DiskState;

pub(crate) const CHUNK: u64 = 256 << 10;
/// The chunks of a lazy run and of a read-ahead window at most (4 MiB); not a bound of the
/// prefetch, the whole-image GET or a piece of the warm set.
pub(crate) const MAX_RUN: u64 = 16;
/// The bytes of one piece of the warm set.
const PIECE: u64 = MAX_RUN * CHUNK;
/// The chunks of a reader's first read-ahead window (1 MiB).
const FIRST_WINDOW: u64 = 4;
/// The largest header prefetch that is fetched: the server chose it, and the real images ask
/// for 4 MiB at most.
const MAX_PREFETCH: u64 = 64 << 20;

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

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// Chunks a read missed, and chunks ahead of a sequential reader.
    Lazy,
    Ahead,
    /// The distro header's prefetch: a range, or one GET of the whole image without a Range.
    Prefetch,
    Whole,
    /// A piece of the warm set.
    Warm,
}

/// One request for the chunks `[c0, c1)`. Lazy and ahead runs bring only chunks not coming
/// yet; the other kinds may span chunks that are here or in another request.
struct Job {
    id: u64,
    c0: u64,
    c1: u64,
    kind: Kind,
}

struct State {
    /// Chunk index -> data, kept for the whole run; the last chunk may be short.
    chunks: HashMap<u64, Arc<[u8]>>,
    /// The chunks of the requests queued or running -> the job that brings each.
    flying: HashMap<u64, u64>,
    next_job: u64,
    waiters: HashMap<Ticket, Waiter>,
    jobs: VecDeque<Job>,
    closed: bool,
    stats: HttpStats,
    /// The chunk after the last read-ahead window, and that window's size (0: no window yet).
    ahead_end: u64,
    ahead_win: u64,
    /// The header's prefetch is queued or running.
    prefetching: bool,
    warm: Warm,
}

/// The warm set of a distro header (Node's background tier), in bytes.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Warm {
    /// None, or over.
    Off,
    /// `[from, to)` waits for a read in it (`go`) and for the prefetch to settle.
    Waiting { from: u64, to: u64, go: bool },
    /// A piece is queued or running; the next one starts at `next`.
    Piece { next: u64, to: u64 },
}

impl State {
    /// Chunk `c` is here or on its way.
    fn coming(&self, c: u64) -> bool {
        self.chunks.contains_key(&c) || self.flying.contains_key(&c)
    }

    /// The chunks of `[c0, c1)` that are not coming yet become the new job's.
    fn queue(&mut self, c0: u64, c1: u64, kind: Kind) {
        let id = self.next_job;
        self.next_job += 1;
        for c in c0..c1 {
            if !self.coming(c) {
                self.flying.insert(c, id);
            }
        }
        self.jobs.push_back(Job { id, c0, c1, kind });
        self.stats.requests += 1;
        match kind {
            Kind::Lazy => self.stats.lazy += 1,
            Kind::Ahead => self.stats.ahead += 1,
            _ => {}
        }
    }

    /// Node's #stream: the chunks of the bytes `[start, end)` from the first to the last one
    /// not coming; None when all are.
    fn trim(&self, start: u64, end: u64) -> Option<(u64, u64)> {
        let (mut c0, mut c1) = (start / CHUNK, end.div_ceil(CHUNK));
        while c0 < c1 && self.coming(c0) {
            c0 += 1;
        }
        while c1 > c0 && self.coming(c1 - 1) {
            c1 -= 1;
        }
        (c0 < c1).then_some((c0, c1))
    }

    /// The distro header's prefetch `[0, prefetch)` (none over `MAX_PREFETCH`) and warm set
    /// `[prefetch, background)`.
    fn plan(&mut self, prefetch: u64, background: u64, total: u64) {
        let job = if prefetch > MAX_PREFETCH {
            None
        } else if prefetch == total {
            Some((0, total.div_ceil(CHUNK), Kind::Whole))
        } else {
            self.trim(0, prefetch)
                .map(|(c0, c1)| (c0, c1, Kind::Prefetch))
        };
        if let Some((c0, c1, kind)) = job {
            self.queue(c0, c1, kind);
            self.prefetching = true;
        }
        if background > prefetch {
            let (from, to) = (prefetch, background);
            self.warm = Warm::Waiting {
                from,
                to,
                go: false,
            };
        }
    }

    /// A read of the chunks `c0..=c1`: the first in the warm set starts it, at once when the
    /// prefetch has settled.
    fn touch(&mut self, c0: u64, c1: u64) {
        if let Warm::Waiting {
            from,
            to,
            go: false,
        } = self.warm
            && c1 >= from / CHUNK
            && c0 < to.div_ceil(CHUNK)
        {
            if self.prefetching {
                self.warm = Warm::Waiting { from, to, go: true };
            } else {
                self.piece(from, to);
            }
        }
    }

    /// Queues the warm set's next piece that has chunks to bring, from byte `at` on.
    fn piece(&mut self, mut at: u64, to: u64) {
        self.warm = Warm::Off;
        while at < to {
            let end = to.min(at.saturating_add(PIECE));
            if let Some((c0, c1)) = self.trim(at, end) {
                self.queue(c0, c1, Kind::Warm);
                self.warm = Warm::Piece { next: end, to };
                return;
            }
            at = end;
        }
    }

    /// After a job: a settled prefetch starts a warm set that a read asked for; a piece that
    /// came starts the next, one that failed ends the warm set.
    fn after(&mut self, kind: Kind, came: bool) {
        match (kind, self.warm) {
            (Kind::Prefetch | Kind::Whole, warm) => {
                self.prefetching = false;
                if let Warm::Waiting { from, to, go: true } = warm {
                    self.piece(from, to);
                }
            }
            (Kind::Warm, Warm::Piece { next, to }) if came => self.piece(next, to),
            (Kind::Warm, _) => self.warm = Warm::Off,
            _ => {}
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
            self.queue(from, to, Kind::Ahead);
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

/// A body the server encoded (gzip, ...) is not the image's bytes; `identity` is none.
fn encoded(resp: &Response<Body>) -> Result<(), String> {
    match resp.headers().get("content-encoding") {
        Some(v) if !v.as_bytes().trim_ascii().eq_ignore_ascii_case(b"identity") => {
            let v = String::from_utf8_lossy(v.as_bytes());
            Err(format!("the server encoded the body ({v})"))
        }
        _ => Ok(()),
    }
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

    /// Runs one request. The chunks of its own that a failed one did not bring are no longer on
    /// their way: a read's waiters fail, the others' are ready and their retries ask again.
    fn fetch(&self, job: &Job) {
        let (start, end) = (job.c0 * CHUNK, job.c1.saturating_mul(CHUNK).min(self.total));
        let result = self.stream(job, start, end);
        let waiters = {
            let mut s = self.lock();
            // A closed disk has nobody to answer.
            if s.closed {
                return;
            }
            let lost: HashSet<u64> = s
                .flying
                .extract_if(|_, id| *id == job.id)
                .map(|(c, _)| c)
                .collect();
            let waiters = s.take_waiters(|w| w.missing.iter().any(|c| lost.contains(c)));
            // A job it queues needs no wake: this thread takes a job next.
            s.after(job.kind, result.is_ok());
            waiters
        };
        let Err(why) = result else {
            // A chunk of its own that it did not bring: the retry asks for it again.
            for (t, done) in waiters {
                done.ready(t);
            }
            return;
        };
        let (url, last) = (&self.url, end - 1);
        let line = match job.kind {
            Kind::Lazy => None,
            Kind::Ahead => Some(format!(
                "read-ahead {start}-{last} failed ({url}: read-ahead {start}-{last}: {why})"
            )),
            Kind::Prefetch | Kind::Whole => Some(format!("prefetch failed ({why})")),
            Kind::Warm => Some(format!("background fetch failed ({why})")),
        };
        if let Some(line) = line {
            (self.log)(&format!("[host] {url}: {line}; reading lazily"));
        }
        for (t, done) in waiters {
            if job.kind == Kind::Lazy {
                done.fail(t, format!("{url}: range {start}-{last}: {why}"));
            } else {
                done.ready(t);
            }
        }
    }

    /// Asks for the bytes `[start, end)` of `job` (all of the image without a Range for
    /// `Kind::Whole`) and keeps each chunk when it has come whole.
    fn stream(&self, job: &Job, start: u64, end: u64) -> Result<(), String> {
        let get = self.agent.get(&self.url);
        let whole = job.kind == Kind::Whole;
        let get = if whole {
            get
        } else {
            get.header("Range", format!("bytes={start}-{}", end - 1))
        };
        let resp = get.call().map_err(|e| e.to_string())?;
        // The prefetch and the warm set always hold the image to what open saw (Node's #stream).
        let opened = match job.kind {
            Kind::Lazy | Kind::Ahead => self.validator.as_deref(),
            _ => Some(self.validator.as_deref().unwrap_or("")),
        };
        self.check(&resp, (!whole).then_some((start, end)), opened)?;
        let length = resp.body().content_length();
        let seen = |n| {
            let st = &mut self.lock().stats;
            st.bytes += n;
            match job.kind {
                Kind::Prefetch | Kind::Whole => st.prefetch_bytes += n,
                Kind::Warm => st.background_bytes += n,
                Kind::Lazy | Kind::Ahead => {}
            }
        };
        let mut next = job.c0;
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

    /// A later response: 206 for the `asked` bytes, or 200 for the whole image (None), of the
    /// image that open saw as `opened` (None: not held).
    fn check(
        &self,
        resp: &Response<Body>,
        asked: Option<(u64, u64)>,
        opened: Option<&str>,
    ) -> Result<(), String> {
        let status = resp.status().as_u16();
        if matches!(status, 200 | 206) {
            encoded(resp)?;
        }
        let total = match asked {
            // A body of unknown length is held to its end by read_body.
            None if status == 200 => Some(resp.body().content_length().unwrap_or(self.total)),
            Some((start, end)) if status == 206 => {
                let range = header(resp, "content-range");
                match range.and_then(content_range) {
                    Some((a, b, total)) if (a, b) == (start, end - 1) => total,
                    _ => return Err(not_asked(range)),
                }
            }
            _ => return Err(format!("HTTP {status}")),
        };
        let Some(opened) = opened else {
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
    #[allow(dead_code)] // used by the snapshot wiring
    identity: String,
}

impl HttpDisk {
    /// One request for the first chunk, which also tells the size, the validator and the
    /// distro header, whose prefetch then starts. `strict` holds every later response to the
    /// size and the validator; without it, only when there is a validator.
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
        if matches!(status.as_u16(), 200 | 206) {
            encoded(&resp).map_err(|e| fail(&e))?;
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
        let mut state = State {
            chunks: HashMap::from([(0, head.clone())]),
            flying: HashMap::new(),
            next_job: 0,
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
            prefetching: false,
            warm: Warm::Off,
        };
        if let Some(h) = images::distro_header(&head, total) {
            if h.prefetch > MAX_PREFETCH {
                let mib = h.prefetch.div_ceil(1 << 20);
                log(&format!(
                    "[host] {url}: header prefetch {mib} MiB is over 64 MiB; reading lazily"
                ));
            }
            state.plan(h.prefetch, h.background, total);
        }
        let inner = Arc::new(Inner {
            url: url.to_string(),
            total,
            validator: (strict || !seen.is_empty()).then_some(seen),
            agent,
            log,
            state: Mutex::new(state),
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
    pub(crate) fn head(&self) -> &[u8] {
        &self.head
    }

    /// `URL SIZE VALIDATOR`, Node's name for this base.
    #[allow(dead_code)] // used by the snapshot wiring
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

    fn snapshot_state(&self) -> Result<DiskState, String> {
        Ok(DiskState {
            name: self.identity.clone(),
            identity: format!("base {}", self.identity),
            generation: 0,
            stamp: None,
        })
    }

    fn snapshot_seal(&mut self) -> Result<DiskState, String> {
        self.snapshot_state()
    }

    fn base_identity(&self) -> Option<String> {
        Some(self.identity.clone())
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
        // Before the read's own runs: a read in a warm set's first piece waits for it.
        s.touch(c0, c1);
        // Chunks not here are waited for; those not on their way go out in runs.
        let (mut missing, mut miss, mut run) = (Vec::new(), None, None);
        for c in c0..=c1 {
            if !s.chunks.contains_key(&c) {
                missing.push(c);
            }
            if s.coming(c) {
                if let Some(first) = run.take() {
                    s.queue(first, c, Kind::Lazy);
                }
                continue;
            }
            miss.get_or_insert(c);
            let first = *run.get_or_insert(c);
            if c + 1 - first >= MAX_RUN {
                s.queue(first, c + 1, Kind::Lazy);
                run = None;
            }
        }
        if let Some(first) = run {
            s.queue(first, c1 + 1, Kind::Lazy);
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
    use crate::images::tests::kwdistro;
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

    /// Waits until no fetch is queued or running, the prefetch and the warm set's pieces too.
    fn settled(d: &HttpDisk) {
        let start = Instant::now();
        let busy = |s: &State| {
            !s.flying.is_empty() || s.prefetching || matches!(s.warm, Warm::Piece { .. })
        };
        while busy(&d.inner.lock()) {
            assert!(
                start.elapsed() < Duration::from_secs(5),
                "fetches never end"
            );
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    /// The lines logged, once there is one: a fetch thread logs after it lets go of the lock.
    fn logged(lines: &Mutex<Vec<String>>) -> Vec<String> {
        let start = Instant::now();
        loop {
            let got = lines.lock().unwrap().clone();
            if !got.is_empty() {
                return got;
            }
            assert!(start.elapsed() < Duration::from_secs(5), "nothing logged");
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    /// `img(n)` with a distro header that asks for the prefetch `[0, prefetch)` and the warm
    /// set up to `background`.
    fn distro_img(n: usize, prefetch: u64, background: u64) -> Vec<u8> {
        let mut image = img(n);
        image[..256].copy_from_slice(&kwdistro(136, n as u64, prefetch, background));
        image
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
        let id = d.identity().to_string();
        let want = DiskState {
            name: id.clone(),
            identity: format!("base {id}"),
            generation: 0,
            stamp: None,
        };
        assert_eq!(d.snapshot_state(), Ok(want));
        assert_eq!(d.base_identity(), Some(id));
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
    fn a_body_the_server_encoded_is_refused() {
        let gzip = Reply::Encoding("gzip");
        // At the open, before the length is looked at.
        for replies in [&[(0, gzip)][..], &[(0, gzip), (0, Reply::Long)]] {
            let s = Server::new(img(2 * MIB), replies);
            let want = format!("{}: the server encoded the body (gzip)", s.url());
            assert_eq!(open_err(&s), want, "{replies:?}");
        }
        // A lazy read, and the whole-image prefetch.
        let s = Server::new(img(2 * MIB), &[(1, gzip)]);
        let mut d = open(&s, true);
        let why = failure(&mut d, 3 * C, 4096, &Done::new());
        let want = format!(
            "{}: range 786432-1048575: the server encoded the body (gzip)",
            s.url()
        );
        assert_eq!(why, want);
        assert!(!here(&d, 3));
        let s = Server::new(
            distro_img(4 * MIB, 16 * C, 0),
            &[(1, Reply::Encoding("br"))],
        );
        let (d, lines) = open_url(&s.url(), true, &HttpConfig::default());
        settled(&d);
        let line = format!(
            "[host] {}: prefetch failed (the server encoded the body (br)); reading lazily",
            s.url()
        );
        assert_eq!(logged(&lines), [line]);
        assert_eq!(d.inner.lock().chunks.len(), 1);
        // identity is no encoding.
        let id = Reply::Encoding("identity");
        let s = Server::new(img(2 * MIB), &[(0, id), (1, id)]);
        let mut d = open(&s, true);
        assert_eq!(
            fetch(&mut d, 3 * C, 4096, &Done::new()),
            slice(&s, 3 * C, 4096)
        );
    }

    #[test]
    fn a_job_that_succeeds_answers_the_waiters_of_chunks_it_did_not_bring() {
        // Job 99 was to bring chunks 3 and 5; it brings 3, and the read that waits for 5 is
        // answered (its retry asks again), not forgotten.
        let s = Server::new(img(2 * MIB), &[]);
        let d = open(&s, true);
        let done = Done::new();
        {
            let mut st = d.inner.lock();
            st.flying.extend([(3, 99), (5, 99)]);
            let waiter = Waiter {
                missing: vec![5],
                done: done.1.clone(),
            };
            st.waiters.insert(Ticket(4), waiter);
        }
        let job = Job {
            id: 99,
            c0: 3,
            c1: 4,
            kind: Kind::Lazy,
        };
        d.inner.fetch(&job);
        assert_eq!(done.1.take(), Some((Ticket(4), Ok(()))));
        let st = d.inner.lock();
        assert!(st.waiters.is_empty() && st.flying.is_empty());
        assert!(st.chunks.contains_key(&3));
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
    fn a_whole_image_prefetch_is_one_get_and_no_range_after() {
        let s = Server::new(distro_img(4 * MIB, 16 * C, 0), &[]);
        let mut d = open(&s, true);
        settled(&d);
        let entry = |range, status| Entry {
            method: "GET".into(),
            path: "/img".into(),
            range,
            encoding: Some("identity".into()),
            status,
        };
        assert_eq!(s.log(), [entry(Some((0, C)), 206), entry(None, 200)]);
        // Chunk 0 is still the probe's.
        assert!(Arc::ptr_eq(&d.inner.lock().chunks[&0], &d.head));
        let done = Done::new();
        for off in (0..16 * C).step_by(C as usize / 2) {
            let (r, buf) = read(&mut d, off, 4096, 0, &done);
            assert_eq!(
                (r, &buf[..]),
                (ReadDone::Now, slice(&s, off, 4096)),
                "{off}"
            );
        }
        assert_eq!(s.log().len(), 2);
        let want = HttpStats {
            requests: 2,
            bytes: 17 * C,
            prefetch_bytes: 16 * C,
            ..HttpStats::default()
        };
        assert_eq!(d.stats(), want);
    }

    #[test]
    fn reads_inside_the_prefetch_wait_for_it() {
        let s = Server::new(distro_img(8 * MIB, 8 * C, 0), &[(1, Reply::Hold)]);
        let mut d = open(&s, true);
        s.seen(2);
        assert_eq!(s.ranges(), [(0, C), (C, 8 * C)]);
        let done = Done::new();
        assert_eq!(read(&mut d, 4 * C, 4096, 1, &done).0, ReadDone::Later);
        assert!(d.inner.lock().jobs.is_empty() && !done.1.any());
        s.release();
        assert_eq!(done.wait(), (Ticket(1), Ok(())));
        let (r, buf) = read(&mut d, 4 * C, 4096, 1, &done);
        assert_eq!((r, &buf[..]), (ReadDone::Now, slice(&s, 4 * C, 4096)));
        settled(&d);
        assert_eq!(s.log().len(), 2);
        let st = d.stats();
        assert_eq!((st.lazy, st.ahead, st.prefetch_bytes), (0, 0, 7 * C));
    }

    #[test]
    fn the_warm_set_waits_for_a_read_in_it() {
        // Requests: the probe, the prefetch, a read past the warm set, then the two pieces.
        let s = Server::new(distro_img(16 * MIB, 4 * C, 36 * C), &[(3, Reply::Hold)]);
        let mut d = open(&s, true);
        settled(&d);
        assert_eq!(s.ranges(), [(0, C), (C, 4 * C)]);
        let done = Done::new();
        // Reads in the prefetch or past the warm set do not start it.
        assert_eq!(read(&mut d, 4096, 4096, 0, &done).0, ReadDone::Now);
        assert_eq!(fetch(&mut d, 48 * C, 4096, &done), slice(&s, 48 * C, 4096));
        settled(&d);
        assert_eq!(s.ranges(), [(0, C), (C, 4 * C), (48 * C, 49 * C)]);
        // A read in it waits for the first piece, and the second waits for the first.
        assert_eq!(read(&mut d, 8 * C, 4096, 1, &done).0, ReadDone::Later);
        s.seen(4);
        assert_eq!(s.ranges()[3..], [(4 * C, 20 * C)]);
        assert!(d.inner.lock().jobs.is_empty());
        s.release();
        assert_eq!(done.wait(), (Ticket(1), Ok(())));
        settled(&d);
        assert_eq!(s.ranges()[3..], [(4 * C, 20 * C), (20 * C, 36 * C)]);
        for off in [4 * C, 20 * C - 100, 36 * C - 4096] {
            let (r, buf) = read(&mut d, off, 4096, 2, &done);
            assert_eq!(
                (r, &buf[..]),
                (ReadDone::Now, slice(&s, off, 4096)),
                "{off}"
            );
        }
        assert_eq!(s.log().len(), 5);
        let st = d.stats();
        assert_eq!((st.lazy, st.ahead, st.background_bytes), (1, 0, 32 * C));
    }

    #[test]
    fn a_warm_set_read_during_the_prefetch_starts_it_after() {
        // Node's test: chunk 4 comes lazily, chunks 5..9 ahead of it, and the piece skips them.
        let s = Server::new(distro_img(8 * MIB, 4 * C, 16 * C), &[(1, Reply::Hold)]);
        let mut d = open(&s, true);
        s.seen(2);
        let done = Done::new();
        assert_eq!(fetch(&mut d, 4 * C, 4096, &done), slice(&s, 4 * C, 4096));
        s.seen(4);
        let mut ranges = s.ranges()[2..].to_vec();
        ranges.sort();
        assert_eq!(ranges, [(4 * C, 5 * C), (5 * C, 9 * C)]);
        let warm = d.inner.lock().warm;
        let (from, to) = (4 * C, 16 * C);
        assert_eq!(warm, Warm::Waiting { from, to, go: true });
        s.release();
        settled(&d);
        assert_eq!(s.ranges()[4..], [(9 * C, 16 * C)]);
        assert_eq!(d.stats().background_bytes, 7 * C);
        assert_eq!(read(&mut d, 16 * C - 4096, 4096, 0, &done).0, ReadDone::Now);
    }

    #[test]
    fn a_prefetch_over_64_mib_is_not_fetched() {
        // The header claims 2^62 bytes: its prefetch is the whole image (one GET without a
        // Range), or 65 MiB of it.
        const HUGE: u64 = 1 << 62;
        for (prefetch, mib) in [(HUGE, 1_u64 << 42), (65 << 20, 65)] {
            let mut image = img(MIB);
            image[..256].copy_from_slice(&kwdistro(136, HUGE, prefetch, 0));
            let replies: Vec<_> = (0..3).map(|i| (i, Reply::Total(HUGE))).collect();
            let s = Server::new(image, &replies);
            let (mut d, lines) = open_url(&s.url(), true, &HttpConfig::default());
            assert_eq!(d.size(), HUGE);
            let url = s.url();
            let line =
                format!("[host] {url}: header prefetch {mib} MiB is over 64 MiB; reading lazily");
            assert_eq!(*lines.lock().unwrap(), [line]);
            settled(&d);
            assert_eq!(s.log().len(), 1, "{:?}", s.log());
            let got = fetch(&mut d, 3 * C, 4096, &Done::new());
            assert_eq!(got, slice(&s, 3 * C, 4096));
            assert_eq!(s.ranges(), [(0, C), (3 * C, 4 * C)]);
            let st = d.inner.lock();
            assert!(st.waiters.is_empty() && st.flying.is_empty());
        }
    }

    #[test]
    fn a_failed_prefetch_leaves_reads_lazy() {
        // A range prefetch, and one GET of the whole image.
        for (n, prefetch, asked) in [(8 * MIB, 8 * C, Some((C, 8 * C))), (4 * MIB, 16 * C, None)] {
            let replies = [(1, Reply::Hold), (1, Reply::Status(500))];
            let s = Server::new(distro_img(n, prefetch, 0), &replies);
            let (mut d, lines) = open_url(&s.url(), true, &HttpConfig::default());
            s.seen(2);
            assert_eq!(s.log()[1].range, asked);
            let done = Done::new();
            assert_eq!(read(&mut d, 4 * C, 4096, 1, &done).0, ReadDone::Later);
            s.release();
            // Ready, not failed: the retry asks for the chunk itself.
            assert_eq!(done.wait(), (Ticket(1), Ok(())));
            assert!(d.inner.lock().waiters.is_empty());
            assert_eq!(fetch(&mut d, 4 * C, 4096, &done), slice(&s, 4 * C, 4096));
            settled(&d);
            let url = s.url();
            let line = format!("[host] {url}: prefetch failed (HTTP 500); reading lazily");
            assert_eq!(logged(&lines), [line]);
            assert_eq!(s.ranges().last(), Some(&(4 * C, 5 * C)));
            assert_eq!(s.log().len(), 3);
        }
    }

    #[test]
    fn the_whole_image_get_is_held_to_the_image_open_saw() {
        let changed = "the image changed since it was opened (size";
        let cases: [(&[(usize, Reply)], String); 5] = [
            (
                &[(1, Reply::ChangeEtag)],
                format!("{changed} 4194304, \"other\"; opened as 4194304, \"img\")"),
            ),
            (
                &[(1, Reply::Long)],
                format!("{changed} 4198400, \"img\"; opened as 4194304, \"img\")"),
            ),
            (
                &[(1, Reply::Long), (1, Reply::NoLength)],
                "longer than asked".into(),
            ),
            (&[(1, Reply::Status(206))], "HTTP 206".into()),
            // Not strict, and open saw no validator: the size is still held.
            (
                &[(0, Reply::NoEtag), (1, Reply::NoEtag), (1, Reply::Long)],
                format!("{changed} 4198400, no validator; opened as 4194304, no validator)"),
            ),
        ];
        for (replies, why) in cases {
            let s = Server::new(distro_img(4 * MIB, 16 * C, 0), replies);
            let (d, lines) = open_url(&s.url(), false, &HttpConfig::default());
            settled(&d);
            let line = format!(
                "[host] {}: prefetch failed ({why}); reading lazily",
                s.url()
            );
            assert_eq!(logged(&lines), [line], "{replies:?}");
            // Only the probe's chunk is here.
            assert_eq!(d.inner.lock().chunks.len(), 1, "{replies:?}");
        }
    }

    #[test]
    fn a_failed_piece_ends_the_warm_set() {
        let replies = [(2, Reply::Hold), (2, Reply::Status(500))];
        let s = Server::new(distro_img(16 * MIB, 4 * C, 36 * C), &replies);
        let (mut d, lines) = open_url(&s.url(), true, &HttpConfig::default());
        settled(&d);
        let done = Done::new();
        assert_eq!(read(&mut d, 8 * C, 4096, 1, &done).0, ReadDone::Later);
        s.seen(3);
        s.release();
        assert_eq!(done.wait(), (Ticket(1), Ok(())));
        settled(&d);
        let url = s.url();
        let line = format!("[host] {url}: background fetch failed (HTTP 500); reading lazily");
        assert_eq!(logged(&lines), [line]);
        // No second piece: the rest of the warm set is read lazily.
        assert_eq!(fetch(&mut d, 8 * C, 4096, &done), slice(&s, 8 * C, 4096));
        assert_eq!(fetch(&mut d, 24 * C, 4096, &done), slice(&s, 24 * C, 4096));
        let want = [(4 * C, 20 * C), (8 * C, 9 * C), (24 * C, 25 * C)];
        assert_eq!(s.ranges()[2..], want);
    }

    #[test]
    fn a_failed_piece_leaves_the_chunks_of_other_requests_on_their_way() {
        // The prefetch is held, chunk 8's own request never answers, the piece around it fails.
        let replies = [(1, Reply::Hold), (2, Reply::Stall), (3, Reply::Status(500))];
        let s = Server::new(distro_img(16 * MIB, 4 * C, 36 * C), &replies);
        let (mut d, lines) = open_url(&s.url(), true, &HttpConfig::default());
        s.seen(2);
        let done = Done::new();
        assert_eq!(read(&mut d, 8 * C, 4096, 1, &done).0, ReadDone::Later);
        s.seen(3);
        s.release();
        assert_eq!(logged(&lines).len(), 1);
        assert_eq!(s.ranges()[3..], [(4 * C, 20 * C)]);
        // The read still waits for chunk 8, which its own request brings.
        let st = d.inner.lock();
        assert_eq!(st.flying.keys().collect::<Vec<_>>(), [&8]);
        assert_eq!(st.waiters.len(), 1);
        drop(st);
        assert!(!done.1.any());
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
        assert!(start.elapsed() < Duration::from_secs(5), "drop waited");
        // Every thread has let go, the one in the stalled request too (the timeout is 30 s).
        while inner.strong_count() > 0 {
            assert!(start.elapsed() < Duration::from_secs(10), "threads live on");
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(!done.1.any(), "a closed disk answers nobody");
    }

    /// xorshift64*: the stress test's seeded numbers.
    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
        }
    }

    /// A read that answered `Later`: disk, offset, length.
    type Asked = (usize, u64, usize);

    /// Reads at random places, some on an overlay with writes between them, against servers
    /// whose answers are, by request, right, a 500, cut mid-body, or held (whole or after a
    /// chunk and a half) until the next pulse.
    fn stress(seed: u64) {
        const N: u64 = 64;
        const READS: usize = 300;
        let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let image = distro_img((N * C) as usize, 4 * C, 24 * C);
        let faults = |rng: &mut Rng| -> Vec<(usize, Reply)> {
            let pick = |i, r: &mut Rng| match r.below(8) {
                0 => Some((i, Reply::Status(500))),
                1 => Some((i, Reply::Short)),
                2 => Some((i, Reply::Hold)),
                3 => Some((i, Reply::HoldAfter(C + C / 2))),
                _ => None,
            };
            (1..4000).filter_map(|i| pick(i, rng)).collect()
        };
        let servers = [faults(&mut rng), faults(&mut rng)].map(|f| Server::new(image.clone(), &f));
        let (a, b) = (open(&servers[0], true), open(&servers[1], false));
        let inners = [a.inner.clone(), b.inner.clone()];
        let mut disks: [Box<dyn Disk>; 2] = [Box::new(a), Box::new(Overlay::new(Box::new(b)))];
        // What each disk holds: the image, and on the overlay the writes over it.
        let mut want = [image.clone(), image.clone()];
        let pulse = || servers.iter().for_each(Server::pulse);
        let done = Done::new();
        let mut waiting: HashMap<Ticket, Asked> = HashMap::new();
        let (mut ticket, mut reads, mut last_end, mut later, mut failed) = (0, 0, 0, 0, 0);
        let mut quiet = Instant::now();
        let start = |r: &mut Rng, last_end: u64| match r.below(4) {
            0 => r.below(N) * C,
            1 if last_end < N * C => last_end,
            _ => r.below(N * C / SECTOR) * SECTOR,
        };
        while reads < READS || !waiting.is_empty() {
            // Each answer is for a read that waits, and its retry is made as reap makes it.
            while let Some((t, answer)) = done.1.take() {
                quiet = Instant::now();
                let r = waiting.remove(&t);
                let (disk, off, n) =
                    r.unwrap_or_else(|| panic!("seed {seed}: {t:?} answered twice"));
                if answer.is_err() {
                    failed += 1;
                    continue;
                }
                let mut buf = vec![0xee; n];
                match disks[disk].read(off, &mut buf, t, &done.1).unwrap() {
                    ReadDone::Now => {
                        let ok = buf == want[disk][off as usize..][..n];
                        assert!(
                            ok,
                            "seed {seed}: the retry of {t:?} at {off} on disk {disk}"
                        );
                    }
                    ReadDone::Later => {
                        later += 1;
                        assert!(waiting.insert(t, (disk, off, n)).is_none());
                    }
                }
            }
            if reads == READS {
                // Only answers are left: let the held ones go.
                pulse();
                done.0.wait_idle(Some(Duration::from_millis(10)));
                let idle = quiet.elapsed();
                assert!(
                    idle < Duration::from_secs(30),
                    "seed {seed}: no answer in 30 s"
                );
                continue;
            }
            if rng.below(16) == 0 {
                pulse();
            }
            let disk = rng.below(2) as usize;
            let off = start(&mut rng, last_end);
            let n = ((1 + rng.below(3 * C / SECTOR)) * SECTOR).min(N * C - off);
            if disk == 1 && rng.below(4) == 0 {
                let data: Vec<u8> = (0..n).map(|_| rng.below(256) as u8).collect();
                disks[1].write(off, &data).unwrap();
                want[1][off as usize..][..n as usize].copy_from_slice(&data);
                continue;
            }
            reads += 1;
            last_end = off + n;
            let t = Ticket(ticket);
            ticket += 1;
            let mut buf = vec![0xee; n as usize];
            match disks[disk].read(off, &mut buf, t, &done.1).unwrap() {
                ReadDone::Now => {
                    let ok = buf == want[disk][off as usize..][..n as usize];
                    assert!(ok, "seed {seed}: read {t:?} at {off} on disk {disk}");
                }
                ReadDone::Later => {
                    later += 1;
                    assert!(waiting.insert(t, (disk, off, n as usize)).is_none());
                }
            }
        }
        // Read-ahead, the prefetch and the warm set may still be on their way.
        let start = Instant::now();
        let busy = |s: &State| !(s.flying.is_empty() && s.jobs.is_empty() && s.waiters.is_empty());
        while inners.iter().any(|i| busy(&i.lock())) {
            pulse();
            assert!(
                start.elapsed() < Duration::from_secs(30),
                "seed {seed}: fetches never end"
            );
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(
            !done.1.any(),
            "seed {seed}: an answer for a read that waits for none"
        );
        for i in &inners {
            let s = i.lock();
            assert!(s.waiters.is_empty() && s.flying.is_empty(), "seed {seed}");
            for (&c, data) in &s.chunks {
                let at = (c * C) as usize;
                assert!(
                    data[..] == image[at..][..data.len()],
                    "seed {seed}: chunk {c}"
                );
            }
        }
        let requests: usize = servers.iter().map(|s| s.log().len()).sum();
        eprintln!(
            "[test] seed {seed}: {reads} reads, {later} later, {failed} failed, {requests} requests"
        );
    }

    #[test]
    fn random_reads_against_a_faulty_server_get_one_right_answer_each() {
        for seed in 1..=8 {
            stress(seed);
        }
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
