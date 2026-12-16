// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Node's policyBackend (js/core/net-policy.ts): a backend wrapper that asks an embedder's policy
//! before each guest connection, UDP flow or DNS lookup leaves, with the server name sniffed from
//! the first bytes on chosen ports (a TLS ClientHello's SNI, an HTTP/1.x request's Host). Verdicts
//! run on a pool of `net-policy` threads, never on the network thread.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;
use std::net::{Ipv4Addr, SocketAddrV4};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use crate::cpu::panic_text;
use crate::disk::Log;
use crate::netdirect::{UDP_QUEUE, UDP_QUEUE_BYTES};
use crate::netloop::{EventSink, LoopBackend, lock};
use crate::netstack::{Backend, ConnId, Event, FlowId, LookupError, NetError, QueryId, escape};

/// Threads that run verdicts.
pub(crate) const POLICY_THREADS: usize = 4;
/// Addresses whose looked-up name is remembered (the most recent ones).
pub(crate) const MAX_NAMES: usize = 4096;
/// TLS records carry at most 2^14 bytes of plaintext (RFC 8446 5.1); some slack for old stacks.
const MAX_RECORD: usize = 16384 + 2048;
/// The longest sniffed name.
const MAX_HOST: usize = 253;

/// What the first bytes of a sniffed port are parsed as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SniffProtocol {
    Tls,
    Http,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Transport {
    Tcp,
    Udp,
    /// A guest's DNS lookup (not Node's): the name is in `dns_name`, `host` is 0.0.0.0, `port` 0.
    Dns,
}

/// One guest connection, UDP flow or DNS lookup, as the policy sees it.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct PolicyInfo {
    pub transport: Transport,
    /// The address the guest chose (Wisp's are placeholders in 198.18.0.0/15); 0.0.0.0 for a
    /// connection by name (a routed name's other port).
    pub host: Ipv4Addr,
    pub port: u16,
    /// The name the guest last looked up through this backend that gave `host` (lower case), or
    /// the name of a connection by name.
    pub dns_name: Option<String>,
    /// What the sniffed bytes were; None when not sniffed or not recognised.
    pub protocol: Option<SniffProtocol>,
    /// The ClientHello's SNI or the request's Host without its port: lower case, no trailing dot.
    pub name: Option<String>,
}

impl PolicyInfo {
    /// Nothing looked up or sniffed; a policy's tests set the rest.
    pub fn new(transport: Transport, host: Ipv4Addr, port: u16) -> PolicyInfo {
        PolicyInfo {
            transport,
            host,
            port,
            dns_name: None,
            protocol: None,
            name: None,
        }
    }
}

/// `Refuse` is a reset on a sniffed port, a refused connect on another, ICMP port unreachable
/// for UDP, NXDOMAIN for a lookup; `Connect` sends the connection there instead (a part left out
/// keeps the guest's), and lets a lookup go on.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Verdict {
    Allow,
    Refuse,
    Connect {
        host: Option<String>,
        port: Option<u16>,
    },
}

/// Runs on a `net-policy` thread for each connection, flow and lookup; a panic refuses. The
/// machine keeps it: one that calls the machine holds a `WeakMachine`.
pub type PolicyFn = Arc<dyn Fn(&PolicyInfo) -> Verdict + Send + Sync>;

/// Node's policyBackend options with its policy.
#[derive(Clone)]
pub struct NamePolicy {
    pub decide: PolicyFn,
    /// The ports whose first bytes are sniffed, and as what.
    pub sniff: Vec<(u16, SniffProtocol)>,
    /// Bytes held while sniffing before the policy is asked without a name.
    pub max_bytes: usize,
    /// From connect to a whole ClientHello or request head, before it is asked without a name.
    pub timeout: Duration,
    /// Connect to the sniffed name instead of the guest's address (unless the verdict routes
    /// elsewhere): a rule by name needs it, and binds the connection's first request only.
    pub connect_by_name: bool,
}

impl NamePolicy {
    /// Node's defaults: 443 as TLS and 80 as HTTP, 32 KiB, 10 s, by address.
    pub fn new(decide: impl Fn(&PolicyInfo) -> Verdict + Send + Sync + 'static) -> NamePolicy {
        NamePolicy {
            decide: Arc::new(decide),
            sniff: vec![(443, SniffProtocol::Tls), (80, SniffProtocol::Http)],
            max_bytes: 32 * 1024,
            timeout: Duration::from_secs(10),
            connect_by_name: false,
        }
    }
}

impl fmt::Debug for NamePolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NamePolicy")
            .field("sniff", &self.sniff)
            .field("max_bytes", &self.max_bytes)
            .field("timeout", &self.timeout)
            .field("connect_by_name", &self.connect_by_name)
            .finish_non_exhaustive()
    }
}

impl PartialEq for NamePolicy {
    fn eq(&self, o: &NamePolicy) -> bool {
        Arc::ptr_eq(&self.decide, &o.decide)
            && self.sniff == o.sniff
            && self.max_bytes == o.max_bytes
            && self.timeout == o.timeout
            && self.connect_by_name == o.connect_by_name
    }
}

/// What sniffing found: `protocol` None when the bytes are not that protocol.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Sniffed {
    pub protocol: Option<SniffProtocol>,
    pub name: Option<String>,
}

/// Node's normHost: lower case, one trailing dot dropped, `^[a-z0-9_-]+(\.[a-z0-9_-]+)*$` within
/// 253 bytes.
fn norm_host(s: &[u8]) -> Option<String> {
    let s = s.strip_suffix(b".").unwrap_or(s);
    let ok = |c: &u8| c.is_ascii_alphanumeric() || *c == b'_' || *c == b'-';
    let label = |l: &[u8]| !l.is_empty() && l.iter().all(ok);
    if s.len() > MAX_HOST || !s.split(|&c| c == b'.').all(label) {
        return None;
    }
    Some(
        s.iter()
            .map(|c| char::from(c.to_ascii_lowercase()))
            .collect(),
    )
}

fn be16(b: &[u8], i: usize) -> usize {
    usize::from(b[i]) << 8 | usize::from(b[i + 1])
}

/// The SNI host_name of a ClientHello body (after the handshake header).
fn client_hello_name(h: &[u8]) -> Option<String> {
    // legacy_version and random, legacy_session_id, cipher_suites, legacy_compression_methods
    let mut p = 2 + 32;
    if p + 1 > h.len() {
        return None;
    }
    p += 1 + usize::from(h[p]);
    if p + 2 > h.len() {
        return None;
    }
    p += 2 + be16(h, p);
    if p + 1 > h.len() {
        return None;
    }
    p += 1 + usize::from(h[p]);
    if p + 2 > h.len() {
        return None;
    }
    let end = h.len().min(p + 2 + be16(h, p));
    p += 2;
    while p + 4 <= end {
        let (ty, len) = (be16(h, p), be16(h, p + 2));
        p += 4;
        if p + len > end {
            return None;
        }
        if ty == 0 {
            // server_name: a list of (type, name)
            if len < 2 {
                return None;
            }
            let list_end = (p + len).min(p + 2 + be16(h, p));
            let mut q = p + 2;
            while q + 3 <= list_end {
                let (kind, n) = (h[q], be16(h, q + 1));
                q += 3;
                if q + n > list_end {
                    return None;
                }
                if kind == 0 {
                    return norm_host(&h[q..q + n]);
                }
                q += n;
            }
            return None;
        }
        p += len;
    }
    None
}

/// A TLS ClientHello at the start of a stream: None while more bytes are needed. It may span
/// records and need not end one.
pub fn sniff_tls(b: &[u8]) -> Option<Sniffed> {
    let tls = Sniffed {
        protocol: Some(SniffProtocol::Tls),
        name: None,
    };
    let mut hs = Vec::new();
    let (mut off, mut other) = (0, false);
    // Handshake records (type 22, version 3.x) up to the first other one (a ChangeCipherSpec or
    // early data may follow the ClientHello).
    while off < b.len() {
        let avail = b.len() - off;
        let len = (avail >= 5).then(|| be16(b, off + 3));
        let odd = len.is_some_and(|l| l == 0 || l > MAX_RECORD);
        if b[off] != 22 || (avail > 1 && b[off + 1] != 3) || odd {
            if off == 0 {
                return Some(Sniffed::default());
            }
            other = true;
            break;
        }
        let Some(len) = len else { break };
        hs.extend_from_slice(&b[off + 5..b.len().min(off + 5 + len)]);
        off += 5 + len;
    }
    let more = other.then(|| tls.clone());
    if hs.len() < 4 {
        return more;
    }
    if hs[0] != 1 {
        // A handshake that is not a ClientHello.
        return Some(tls);
    }
    let msg = usize::from(hs[1]) << 16 | be16(&hs, 2);
    if hs.len() < 4 + msg {
        return more;
    }
    let name = client_hello_name(&hs[4..4 + msg]);
    Some(Sniffed { name, ..tls })
}

/// JavaScript's `\s` over Latin-1.
fn js_space(c: u8) -> bool {
    matches!(c, b'\t' | b'\n' | 0x0b | 0x0c | b'\r' | b' ' | 0xa0)
}

fn upper_run(b: &[u8]) -> usize {
    b.iter().take_while(|c| c.is_ascii_uppercase()).count()
}

fn strip_cr(l: &[u8]) -> &[u8] {
    l.strip_suffix(b"\r").unwrap_or(l)
}

/// Node's REQUEST_PREFIX, `^[A-Z]{0,20}(?: \S*(?: \S*)?)?\r?$`: a request line not ended yet.
fn request_prefix(t: &[u8]) -> bool {
    let n = upper_run(t);
    if n > 20 {
        return false;
    }
    let rest = strip_cr(&t[n..]);
    let Some(rest) = rest.strip_prefix(b" ") else {
        return rest.is_empty();
    };
    match rest.iter().position(|&c| js_space(c)) {
        None => true,
        Some(i) => rest[i] == b' ' && !rest[i + 1..].iter().any(|&c| js_space(c)),
    }
}

/// Node's REQUEST_LINE, `^[A-Z]{1,20} \S+ HTTP\/1\.[01]$`.
fn request_line(l: &[u8]) -> bool {
    let n = upper_run(l);
    let Some(rest) = l[n..].strip_prefix(b" ").filter(|_| (1..=20).contains(&n)) else {
        return false;
    };
    let t = rest.iter().take_while(|&&c| !js_space(c)).count();
    t > 0 && matches!(&rest[t..], b" HTTP/1.0" | b" HTTP/1.1")
}

/// The value of a Host line, `/^host:[ \t]*(.*?)[ \t]*$/i`.
fn host_value(l: &[u8]) -> Option<&[u8]> {
    let v = l
        .get(5..)
        .filter(|_| l[..5].eq_ignore_ascii_case(b"host:"))?;
    // `.` stops at a line break.
    if v.contains(&b'\r') {
        return None;
    }
    let blank = |c: &u8| *c == b' ' || *c == b'\t';
    let start = v.iter().position(|c| !blank(c)).unwrap_or(v.len());
    let end = v.iter().rposition(|c| !blank(c)).map_or(start, |i| i + 1);
    Some(&v[start..end])
}

/// Its name: inside brackets (JavaScript's slice(1, indexOf("]"))), else without `:PORT`.
fn host_name(v: &[u8]) -> &[u8] {
    if v.first() == Some(&b'[') {
        let end = v.iter().position(|&c| c == b']').unwrap_or(v.len() - 1);
        return v.get(1..end).unwrap_or_default();
    }
    match v.iter().rposition(|&c| c == b':') {
        Some(i) if v[i + 1..].iter().all(u8::is_ascii_digit) => &v[..i],
        _ => v,
    }
}

/// An HTTP/1.x request head at the start of a stream: None while more bytes are needed.
pub fn sniff_http(b: &[u8]) -> Option<Sniffed> {
    let Some(last) = b.iter().rposition(|&c| c == b'\n') else {
        return (!request_prefix(b)).then(Sniffed::default);
    };
    // The lines a newline ended.
    let mut lines = b[..last].split(|&c| c == b'\n');
    if !lines.next().is_some_and(|l| request_line(strip_cr(l))) {
        return Some(Sniffed::default());
    }
    let protocol = Some(SniffProtocol::Http);
    for line in lines.map(strip_cr) {
        if line.is_empty() {
            // The end of the head, no Host.
            return Some(Sniffed {
                protocol,
                name: None,
            });
        }
        if let Some(v) = host_value(line) {
            let name = norm_host(host_name(v));
            return Some(Sniffed { protocol, name });
        }
    }
    None
}

// --- The backend ---------------------------------------------------------------------

/// What a verdict is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Key {
    Conn(ConnId),
    Flow(FlowId),
    Lookup(QueryId),
}

/// Where an allowed connection goes.
#[derive(Clone, Debug, PartialEq)]
enum Target {
    Addr(SocketAddrV4),
    Name(String, u16),
}

impl Target {
    fn on(self, port: u16) -> Target {
        match self {
            Target::Addr(a) => Target::Addr(SocketAddrV4::new(*a.ip(), port)),
            Target::Name(h, _) => Target::Name(h, port),
        }
    }
}

/// Node's states: holding bytes for a name, waiting for the verdict or the inner connect, open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Sniff,
    Wait,
    Open,
}

/// One guest connection; dropped from the map when no event may follow (Node's dead).
struct Gated {
    state: State,
    /// A sniffed port's protocol: the connection was accepted at once.
    early: Option<SniffProtocol>,
    info: PolicyInfo,
    dest: Target,
    held: Vec<u8>,
    /// Where each held write ends in `held`.
    cuts: Vec<usize>,
    ended: bool,
    paused: bool,
    deadline: Option<Instant>,
    /// The inner backend has the connection.
    connecting: bool,
}

impl Gated {
    /// The sniff so far; `last` (the cap, the timeout, the FIN) always answers.
    fn sniffed(&self, max: usize, last: bool) -> Option<Sniffed> {
        let proto = self.early?;
        let b = &self.held[..self.held.len().min(max)];
        let s = match proto {
            SniffProtocol::Tls => sniff_tls(b),
            SniffProtocol::Http => sniff_http(b),
        };
        if s.is_some() || !(last || self.held.len() >= max) {
            return s;
        }
        let protocol = (!self.held.is_empty()).then_some(proto);
        Some(Sniffed {
            protocol,
            name: None,
        })
    }

    /// Its connection by name's name.
    fn by_name(&self) -> Option<&str> {
        match &self.dest {
            Target::Name(h, _) => Some(h),
            Target::Addr(_) => None,
        }
    }
}

/// One guest UDP flow; its datagrams wait for the verdict.
struct GatedFlow {
    info: PolicyInfo,
    to: SocketAddrV4,
    open: bool,
    queue: Vec<Vec<u8>>,
    queued: usize,
}

/// Node's describe(): `tcp H:P (NAME)`; a lookup is `dns NAME`.
fn describe(i: &PolicyInfo, by_name: Option<&str>) -> String {
    let t = match i.transport {
        Transport::Tcp => "tcp",
        Transport::Udp => "udp",
        Transport::Dns => {
            let name = i.dns_name.as_deref().unwrap_or_default();
            return format!("dns {}", escape(name.as_bytes()));
        }
    };
    let host = by_name.map_or_else(|| i.host.to_string(), str::to_string);
    let name = i.name.as_ref().map(|n| format!(" ({n})"));
    format!("{t} {host}:{}{}", i.port, name.unwrap_or_default())
}

fn refused() -> Option<NetError> {
    Some(NetError {
        refused: true,
        text: "connection refused by policy".into(),
    })
}

/// The name last looked up for each address, for the `MAX_NAMES` most recent addresses.
#[derive(Default)]
struct Names {
    by_addr: HashMap<Ipv4Addr, (String, u64)>,
    order: BTreeMap<u64, Ipv4Addr>,
    tick: u64,
}

impl Names {
    fn get(&self, a: Ipv4Addr) -> Option<String> {
        self.by_addr.get(&a).map(|(n, _)| n.clone())
    }

    /// Each address forgets its old name, also for a name that is not kept (not Node's).
    fn learn(&mut self, name: &str, ips: &[Ipv4Addr]) {
        let n = norm_host(name.as_bytes());
        for &ip in ips {
            if n.as_ref().is_some_and(|n| ip.to_string() == *n) {
                continue;
            }
            if let Some((_, t)) = self.by_addr.remove(&ip) {
                self.order.remove(&t);
            }
            let Some(n) = &n else {
                continue;
            };
            self.tick += 1;
            self.by_addr.insert(ip, (n.clone(), self.tick));
            self.order.insert(self.tick, ip);
            if self.by_addr.len() > MAX_NAMES
                && let Some((_, old)) = self.order.pop_first()
            {
                self.by_addr.remove(&old);
            }
        }
    }
}

struct Job {
    key: Key,
    info: PolicyInfo,
    /// `describe` of it, for the log line of a panic.
    label: String,
}

#[derive(Default)]
struct Queue {
    jobs: VecDeque<Job>,
    threads: usize,
    idle: usize,
    closed: bool,
}

/// Up to `POLICY_THREADS` `net-policy` threads, started as jobs come: each takes a job, runs the
/// policy and leaves the verdict in `answers` for the loop.
struct Pool {
    queue: Mutex<Queue>,
    more: Condvar,
    decide: PolicyFn,
    answers: Mutex<Vec<(Key, Verdict)>>,
    /// Wakes the loop.
    sink: EventSink,
    log: Log,
}

impl Pool {
    fn submit(self: &Arc<Pool>, job: Job) {
        let mut q = lock(&self.queue);
        q.jobs.push_back(job);
        if q.jobs.len() > q.idle && q.threads < POLICY_THREADS {
            let pool = self.clone();
            let spawned = thread::Builder::new()
                .name("net-policy".into())
                .spawn(move || pool.run());
            match spawned {
                Ok(_) => q.threads += 1,
                // With no thread at all nothing would answer: refuse what waits.
                Err(e) if q.threads == 0 => {
                    (self.log)(&format!("[net] policy: cannot start a thread: {e}"));
                    let jobs = q.jobs.drain(..).map(|j| (j.key, Verdict::Refuse));
                    lock(&self.answers).extend(jobs);
                    self.sink.wake();
                }
                Err(_) => {}
            }
        }
        drop(q);
        self.more.notify_one();
    }

    fn run(&self) {
        let mut q = lock(&self.queue);
        loop {
            if q.closed {
                q.threads -= 1;
                return;
            }
            let Some(job) = q.jobs.pop_front() else {
                q.idle += 1;
                q = self.more.wait(q).unwrap_or_else(PoisonError::into_inner);
                q.idle -= 1;
                continue;
            };
            drop(q);
            let v = match catch_unwind(AssertUnwindSafe(|| (self.decide)(&job.info))) {
                Ok(v) => v,
                Err(p) => {
                    let why = panic_text(&*p);
                    (self.log)(&format!("[net] policy for {} failed: {why}", job.label));
                    Verdict::Refuse
                }
            };
            lock(&self.answers).push((job.key, v));
            self.sink.wake();
            q = lock(&self.queue);
        }
    }

    /// Idle threads end; a busy one ends after its verdict, which is dropped.
    fn close(&self) {
        let mut q = lock(&self.queue);
        q.closed = true;
        q.jobs.clear();
        drop(q);
        self.more.notify_all();
    }
}

/// The name policy around an inner backend (Node's policyBackend).
pub(crate) struct PolicyBackend {
    inner: Box<dyn LoopBackend>,
    /// Where `inner` pushes its events.
    inner_events: EventSink,
    sink: EventSink,
    sniff: Vec<(u16, SniffProtocol)>,
    max_bytes: usize,
    timeout: Duration,
    by_name: bool,
    pool: Arc<Pool>,
    conns: HashMap<ConnId, Gated>,
    flows: HashMap<FlowId, GatedFlow>,
    /// Sniffing connections by deadline.
    sniffing: BTreeSet<(Instant, ConnId)>,
    /// The names of lookups waiting for a verdict or the inner answer.
    lookups: BTreeMap<QueryId, String>,
    names: Names,
    log: Log,
}

impl PolicyBackend {
    /// `inner` pushes its events to `inner_events` (a detached sink); this one's go to `sink`.
    pub(crate) fn new(
        inner: Box<dyn LoopBackend>,
        inner_events: EventSink,
        policy: NamePolicy,
        sink: EventSink,
        log: Log,
    ) -> PolicyBackend {
        let pool = Arc::new(Pool {
            queue: Mutex::default(),
            more: Condvar::new(),
            decide: policy.decide,
            answers: Mutex::default(),
            sink: sink.clone(),
            log: log.clone(),
        });
        PolicyBackend {
            inner,
            inner_events,
            sink,
            sniff: policy.sniff,
            max_bytes: policy.max_bytes,
            timeout: policy.timeout,
            by_name: policy.connect_by_name,
            pool,
            conns: HashMap::new(),
            flows: HashMap::new(),
            sniffing: BTreeSet::new(),
            lookups: BTreeMap::new(),
            names: Names::default(),
            log,
        }
    }

    fn info(&self, transport: Transport, to: SocketAddrV4) -> PolicyInfo {
        PolicyInfo {
            transport,
            host: *to.ip(),
            port: to.port(),
            dns_name: self.names.get(*to.ip()),
            protocol: None,
            name: None,
        }
    }

    /// Node's gated(): a sniffed port is accepted at once and its bytes held; another port is
    /// decided now.
    fn gate(&mut self, id: ConnId, info: PolicyInfo, dest: Target) {
        let early = self.sniff.iter().rev().find(|(p, _)| *p == info.port);
        let early = early.map(|&(_, proto)| proto);
        let deadline = early.and_then(|_| Instant::now().checked_add(self.timeout));
        let state = if early.is_some() {
            State::Sniff
        } else {
            State::Wait
        };
        let g = Gated {
            state,
            early,
            info,
            dest,
            held: Vec::new(),
            cuts: Vec::new(),
            ended: false,
            paused: false,
            deadline,
            connecting: false,
        };
        self.conns.insert(id, g);
        if early.is_none() {
            return self.decide(id, Sniffed::default());
        }
        if let Some(d) = deadline {
            self.sniffing.insert((d, id));
        }
        self.sink.push(Event::Connected(id));
    }

    /// Node's decide(): the policy is asked on the pool.
    fn decide(&mut self, id: ConnId, s: Sniffed) {
        let Some(g) = self.conns.get_mut(&id) else {
            return;
        };
        if let Some(d) = g.deadline.take() {
            self.sniffing.remove(&(d, id));
        }
        g.state = State::Wait;
        if s.protocol.is_some() {
            g.info.protocol = s.protocol;
        }
        if s.name.is_some() {
            g.info.name = s.name;
        }
        let label = describe(&g.info, g.by_name());
        let info = g.info.clone();
        let key = Key::Conn(id);
        self.pool.submit(Job { key, info, label });
    }

    /// Node's target(): where an allowed connection goes; None refuses.
    fn target(&self, g: &Gated, v: Verdict) -> Option<Target> {
        let default = match &g.info.name {
            Some(n) if self.by_name => Target::Name(n.clone(), g.info.port),
            _ => g.dest.clone(),
        };
        match v {
            Verdict::Refuse => None,
            Verdict::Allow => Some(default),
            Verdict::Connect { host, port } => {
                let port = port.unwrap_or(g.info.port);
                Some(match host {
                    Some(h) => Target::Name(h, port),
                    None => default.on(port),
                })
            }
        }
    }

    fn conn_verdict(&mut self, id: ConnId, v: Verdict) {
        let waiting = |g: &&Gated| g.state == State::Wait && !g.connecting;
        let Some(g) = self.conns.get(&id).filter(waiting) else {
            return;
        };
        let Some(t) = self.target(g, v) else {
            self.conns.remove(&id);
            return self.sink.push(Event::Closed(id, refused()));
        };
        // A placeholder may stand for another name by now: connect by the name that was judged.
        let t = match (t, &g.info.dns_name) {
            (Target::Addr(a), Some(n)) if self.is_name_address(*a.ip()) => {
                Target::Name(n.clone(), a.port())
            }
            (t, _) => t,
        };
        if let Some(g) = self.conns.get_mut(&id) {
            g.connecting = true;
        }
        match t {
            Target::Addr(a) => self.inner.connect(id, a),
            Target::Name(h, port) => self.inner.connect_host(id, &h, port),
        }
    }

    /// Node's opened(): the inner connection is up; it gets the held bytes and the end.
    fn opened(&mut self, id: ConnId) {
        let Some(g) = self.conns.get_mut(&id) else {
            return;
        };
        g.state = State::Open;
        let (held, cuts) = (std::mem::take(&mut g.held), std::mem::take(&mut g.cuts));
        let (paused, ended, early) = (g.paused, g.ended, g.early);
        if paused {
            self.inner.pause(id);
        }
        let mut from = 0;
        for to in cuts {
            self.inner.write(id, &held[from..to]);
            from = to;
        }
        if ended {
            self.inner.end(id);
        }
        match early {
            None => self.sink.push(Event::Connected(id)),
            // The held bytes left this layer's buffer.
            Some(_) if !held.is_empty() => self.sink.push(Event::Drained(id)),
            Some(_) => {}
        }
    }

    fn flow_verdict(&mut self, id: FlowId, v: Verdict) {
        let Some(f) = self.flows.get(&id).filter(|f| !f.open) else {
            return;
        };
        let to = match v {
            Verdict::Refuse => None,
            Verdict::Allow => Some(f.to),
            Verdict::Connect { host, port } => {
                let port = port.unwrap_or(f.to.port());
                match host.map(|h| (h.parse::<Ipv4Addr>(), h)) {
                    None => Some(SocketAddrV4::new(*f.to.ip(), port)),
                    Some((Ok(a), _)) => Some(SocketAddrV4::new(a, port)),
                    Some((Err(_), h)) => {
                        let what = describe(&f.info, None);
                        let line = format!(
                            "[net] policy for {what}: a udp flow cannot go to {h} by name; refused"
                        );
                        (self.log)(&line);
                        None
                    }
                }
            }
        };
        let Some(to) = to else {
            self.flows.remove(&id);
            return self.sink.push(Event::FlowClosed(id, refused()));
        };
        let Some(f) = self.flows.get_mut(&id) else {
            return;
        };
        f.open = true;
        f.queued = 0;
        let queue = std::mem::take(&mut f.queue);
        self.inner.udp_open(id, to);
        for d in queue {
            self.inner.udp_send(id, &d);
        }
    }

    /// A refused lookup is NXDOMAIN; any other verdict lets it go on.
    fn lookup_verdict(&mut self, id: QueryId, v: Verdict) {
        let name = match v {
            Verdict::Refuse => None,
            _ => self.lookups.get(&id).cloned(),
        };
        match name {
            Some(name) => self.inner.lookup(id, &name),
            None => {
                self.lookups.remove(&id);
                let nx = Err(LookupError::NotFound);
                self.sink.push(Event::Lookup(id, nx));
            }
        }
    }

    /// An inner event: names are learnt, a gated connection's events pass once it is open.
    fn inner_event(&mut self, ev: Event) {
        let open = |f: &GatedFlow| f.open;
        match ev {
            Event::Lookup(id, res) => {
                let name = self.lookups.remove(&id);
                if let (Some(name), Ok(ips)) = (name, &res) {
                    self.names.learn(&name, ips);
                }
                self.sink.push(Event::Lookup(id, res));
            }
            Event::Datagram(id, _) if self.flows.get(&id).is_some_and(open) => self.sink.push(ev),
            Event::FlowClosed(id, _) if self.flows.get(&id).is_some_and(open) => {
                self.flows.remove(&id);
                self.sink.push(ev);
            }
            Event::Datagram(..) | Event::FlowClosed(..) => {}
            Event::Connected(id)
            | Event::Data(id, _)
            | Event::End(id)
            | Event::Drained(id)
            | Event::Closed(id, _) => self.conn_event(id, ev),
        }
    }

    fn conn_event(&mut self, id: ConnId, ev: Event) {
        let Some(g) = self.conns.get(&id) else {
            return;
        };
        let (state, connecting, early) = (g.state, g.connecting, g.early.is_some());
        match (state, ev) {
            (State::Open, ev @ Event::Closed(..)) => {
                self.conns.remove(&id);
                self.sink.push(ev);
            }
            (State::Open, ev) => self.sink.push(ev),
            (State::Wait, Event::Connected(_)) if connecting => self.opened(id),
            (State::Wait, Event::Closed(_, err)) if connecting => {
                // Accepted already: a failed connect must reach the guest as a reset.
                let err = match err {
                    None if early => Some(NetError {
                        refused: true,
                        text: "connection refused".into(),
                    }),
                    err => err,
                };
                self.conns.remove(&id);
                self.sink.push(Event::Closed(id, err));
            }
            _ => {}
        }
    }
}

impl Drop for PolicyBackend {
    fn drop(&mut self) {
        self.pool.close();
    }
}

impl Backend for PolicyBackend {
    fn connect(&mut self, id: ConnId, to: SocketAddrV4) {
        let info = self.info(Transport::Tcp, to);
        self.gate(id, info, Target::Addr(to));
    }

    /// A name (a routed name's other port) has no address: `host` is 0.0.0.0, `dns_name` it. A
    /// literal is asked as its address and stays by name, so the inner backend checks it.
    fn connect_host(&mut self, id: ConnId, host: &str, port: u16) {
        if let Ok(a) = host.parse::<Ipv4Addr>() {
            let info = self.info(Transport::Tcp, SocketAddrV4::new(a, port));
            return self.gate(id, info, Target::Name(host.to_string(), port));
        }
        let name = norm_host(host.as_bytes()).unwrap_or_else(|| host.to_ascii_lowercase());
        let info = PolicyInfo {
            dns_name: Some(name),
            ..self.info(
                Transport::Tcp,
                SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, port),
            )
        };
        self.gate(id, info, Target::Name(host.to_string(), port));
    }

    fn fail_connect(&mut self, id: ConnId, err: NetError) {
        self.destroy(id);
        self.sink.push(Event::Closed(id, Some(err)));
    }

    fn answers_name(&self, name: &str) -> bool {
        self.inner.answers_name(name)
    }

    fn write(&mut self, id: ConnId, data: &[u8]) {
        let max = self.max_bytes;
        let Some(g) = self.conns.get_mut(&id) else {
            return;
        };
        if g.state == State::Open {
            return self.inner.write(id, data);
        }
        if data.is_empty() {
            return;
        }
        g.held.extend_from_slice(data);
        g.cuts.push(g.held.len());
        if g.state == State::Sniff
            && let Some(s) = g.sniffed(max, false)
        {
            self.decide(id, s);
        }
    }

    fn end(&mut self, id: ConnId) {
        let max = self.max_bytes;
        let Some(g) = self.conns.get_mut(&id) else {
            return;
        };
        if g.state == State::Open {
            return self.inner.end(id);
        }
        g.ended = true;
        if g.state == State::Sniff {
            let s = g.sniffed(max, true).unwrap_or_default();
            self.decide(id, s);
        }
    }

    fn destroy(&mut self, id: ConnId) {
        let Some(g) = self.conns.remove(&id) else {
            return;
        };
        if let Some(d) = g.deadline {
            self.sniffing.remove(&(d, id));
        }
        if g.connecting {
            self.inner.destroy(id);
        }
    }

    fn pause(&mut self, id: ConnId) {
        if let Some(g) = self.conns.get_mut(&id) {
            g.paused = true;
            if g.state == State::Open {
                self.inner.pause(id);
            }
        }
    }

    fn resume(&mut self, id: ConnId) {
        if let Some(g) = self.conns.get_mut(&id) {
            g.paused = false;
            if g.state == State::Open {
                self.inner.resume(id);
            }
        }
    }

    /// The held bytes, then the inner connection's.
    fn buffered(&self, id: ConnId) -> usize {
        self.conns.get(&id).map_or(0, |g| match g.state {
            State::Open => self.inner.buffered(id),
            _ => g.held.len(),
        })
    }

    fn has_udp(&self) -> bool {
        self.inner.has_udp()
    }

    fn udp_open(&mut self, id: FlowId, to: SocketAddrV4) {
        let info = self.info(Transport::Udp, to);
        let label = describe(&info, None);
        let f = GatedFlow {
            info: info.clone(),
            to,
            open: false,
            queue: Vec::new(),
            queued: 0,
        };
        self.flows.insert(id, f);
        let key = Key::Flow(id);
        self.pool.submit(Job { key, info, label });
    }

    fn udp_send(&mut self, id: FlowId, data: &[u8]) {
        let Some(f) = self.flows.get_mut(&id) else {
            return;
        };
        if f.open {
            return self.inner.udp_send(id, data);
        }
        if f.queue.len() < UDP_QUEUE && f.queued + data.len() <= UDP_QUEUE_BYTES {
            f.queued += data.len();
            f.queue.push(data.to_vec());
        }
    }

    fn udp_close(&mut self, id: FlowId) {
        if self.flows.remove(&id).is_some_and(|f| f.open) {
            self.inner.udp_close(id);
        }
    }

    /// Asked as a `Dns` transport; the inner backend sees only an allowed name.
    fn lookup(&mut self, id: QueryId, name: &str) {
        self.lookups.insert(id, name.to_string());
        if self.lookups.len() > MAX_NAMES {
            self.lookups.pop_first();
        }
        let dns_name = norm_host(name.as_bytes()).unwrap_or_else(|| name.to_ascii_lowercase());
        let info = PolicyInfo {
            dns_name: Some(dns_name),
            ..PolicyInfo::new(Transport::Dns, Ipv4Addr::UNSPECIFIED, 0)
        };
        let label = describe(&info, None);
        let key = Key::Lookup(id);
        self.pool.submit(Job { key, info, label });
    }

    fn is_name_address(&self, a: Ipv4Addr) -> bool {
        self.inner.is_name_address(a)
    }

    fn close_all(&mut self) {
        self.conns.clear();
        self.flows.clear();
        self.sniffing.clear();
        self.lookups.clear();
        self.pool.close();
        self.inner.close_all();
    }
}

impl LoopBackend for PolicyBackend {
    fn ready(&mut self, ev: &mio::event::Event) {
        self.inner.ready(ev);
    }

    /// The verdicts the pool left.
    fn woken(&mut self) {
        self.inner.woken();
        let answers = std::mem::take(&mut *lock(&self.pool.answers));
        for (key, v) in answers {
            match key {
                Key::Conn(id) => self.conn_verdict(id, v),
                Key::Flow(id) => self.flow_verdict(id, v),
                Key::Lookup(id) => self.lookup_verdict(id, v),
            }
        }
    }

    /// The inner backend's events, until it has none; what they make it send comes too.
    fn pass_on(&mut self) {
        loop {
            self.inner.pass_on();
            let evs = self.inner_events.take();
            if evs.is_empty() {
                return;
            }
            for ev in evs {
                self.inner_event(ev);
            }
        }
    }

    fn next_deadline(&self) -> Option<Instant> {
        let sniff = self.sniffing.first().map(|&(d, _)| d);
        [self.inner.next_deadline(), sniff]
            .into_iter()
            .flatten()
            .min()
    }

    /// The inner backend's timers, then the sniffs that timed out.
    fn tick(&mut self, now: Instant) {
        self.inner.tick(now);
        while let Some(&(d, id)) = self.sniffing.first()
            && d <= now
        {
            self.sniffing.pop_first();
            let max = self.max_bytes;
            let s = self.conns.get(&id).and_then(|g| g.sniffed(max, true));
            self.decide(id, s.unwrap_or_default());
        }
    }

    #[cfg(test)]
    fn sockets(&self) -> usize {
        self.inner.sockets()
    }
}

#[cfg(test)]
mod tests {
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    use std::sync::{Condvar, Mutex};
    use std::thread;

    use super::*;
    use crate::net::{Net, NetBackendKind};
    use crate::netdirect::{DirectBackend, DirectConfig};
    use crate::netloop::{Probe, lock, make_backend};
    use crate::netpolicy::Policy;
    use crate::netroutes::{FetchRoute, RouteResponse};
    use crate::netstack::{DNS, Event, GATEWAY, LookupError};
    use crate::nettest::{BackendHarness, Guest, LoopHarness, MSS_WS, dns_query, tcp, udp};
    use crate::netwisp::{WispBackend, WispConfig};
    use crate::testwisp::{Mode, WispServer};

    const HELLO: &[u8] = include_bytes!("netsni/fixtures/clienthello-node.bin");
    const LIMIT: Duration = Duration::from_secs(5);
    const C1: ConnId = ConnId(1);
    const C2: ConnId = ConnId(2);
    const F1: FlowId = FlowId(1);
    const F2: FlowId = FlowId(2);
    const F3: FlowId = FlowId(3);
    const SYN: u8 = 2;
    const RST: u8 = 4;
    const ACK: u8 = 16;
    const MSS: [u8; 4] = [2, 4, 0x05, 0xb4];
    use SniffProtocol::{Http, Tls};
    use Verdict::{Allow, Refuse};

    fn sniffed(protocol: Option<SniffProtocol>, name: Option<&str>) -> Option<Sniffed> {
        Some(Sniffed {
            protocol,
            name: name.map(str::to_string),
        })
    }

    fn at(a: [u8; 4], port: u16) -> SocketAddrV4 {
        SocketAddrV4::new(Ipv4Addr::from(a), port)
    }

    /// What the policy is asked for a TCP connection to `a:port` with nothing sniffed.
    fn info(a: [u8; 4], port: u16) -> PolicyInfo {
        PolicyInfo {
            transport: Transport::Tcp,
            host: Ipv4Addr::from(a),
            port,
            dns_name: None,
            protocol: None,
            name: None,
        }
    }

    fn named(i: PolicyInfo, protocol: SniffProtocol, name: Option<&str>) -> PolicyInfo {
        PolicyInfo {
            protocol: Some(protocol),
            name: name.map(str::to_string),
            ..i
        }
    }

    fn refused_by_policy() -> Option<NetError> {
        Some(NetError {
            refused: true,
            text: "connection refused by policy".into(),
        })
    }

    fn be16(b: &[u8], i: usize) -> usize {
        usize::from(b[i]) << 8 | usize::from(b[i + 1])
    }

    /// Node's reRecord: the hello's handshake message in records of at most `size` bytes.
    fn re_record(hello: &[u8], size: usize) -> Vec<u8> {
        let mut out = Vec::new();
        for part in hello[5..].chunks(size) {
            out.extend_from_slice(&[22, 3, 1]);
            out.extend_from_slice(&(part.len() as u16).to_be_bytes());
            out.extend_from_slice(part);
        }
        out
    }

    /// The one-record hello without its server_name extension, every length fixed.
    fn without_sni(hello: &[u8]) -> Vec<u8> {
        let msg = &hello[9..];
        let mut p = 34;
        p += 1 + usize::from(msg[p]);
        p += 2 + be16(msg, p);
        p += 1 + usize::from(msg[p]);
        let end = p + 2 + be16(msg, p);
        let mut exts = Vec::new();
        let mut q = p + 2;
        while q < end {
            let (ty, len) = (be16(msg, q), be16(msg, q + 2));
            if ty != 0 {
                exts.extend_from_slice(&msg[q..q + 4 + len]);
            }
            q += 4 + len;
        }
        let mut body = msg[..p].to_vec();
        body.extend_from_slice(&(exts.len() as u16).to_be_bytes());
        body.extend_from_slice(&exts);
        let mut hs = vec![1];
        hs.extend_from_slice(&(body.len() as u32).to_be_bytes()[1..]);
        hs.extend_from_slice(&body);
        let mut rec = hello[..3].to_vec();
        rec.extend_from_slice(&(hs.len() as u16).to_be_bytes());
        rec.extend_from_slice(&hs);
        rec
    }

    /// The first flight of rustls's client for `name`.
    fn client_hello(name: &str) -> Vec<u8> {
        let provider = crate::netwisp::ring_provider();
        let cfg = rustls::ClientConfig::builder_with_provider(provider)
            .with_protocol_versions(rustls::ALL_VERSIONS)
            .unwrap()
            .with_root_certificates(rustls::RootCertStore::empty())
            .with_no_client_auth();
        let name = rustls::pki_types::ServerName::try_from(name.to_string()).unwrap();
        let mut c = rustls::ClientConnection::new(Arc::new(cfg), name).unwrap();
        let mut out = Vec::new();
        c.write_tls(&mut out).unwrap();
        out
    }

    #[test]
    fn sniff_tls_finds_nodes_real_clienthello_sni() {
        let h = HELLO;
        assert!(
            h.len() > 1460,
            "a ClientHello of {} bytes spans segments",
            h.len()
        );
        let sni = sniffed(Some(Tls), Some("example.org"));
        assert_eq!(sniff_tls(h), sni);
        for n in 0..h.len() {
            assert_eq!(sniff_tls(&h[..n]), None, "{n} bytes");
        }
        assert_eq!(sniff_tls(&re_record(h, 512)), sni, "across TLS records");
        let mut ccs = h.to_vec();
        ccs.extend_from_slice(&[20, 3, 3, 0, 1, 1]);
        assert_eq!(sniff_tls(&ccs), sni, "a ChangeCipherSpec after it");
        let mut upper = h.to_vec();
        upper[200..211].copy_from_slice(b"Example.ORG");
        assert_eq!(sniff_tls(&upper), sni, "lower case");
        let bare = without_sni(h);
        assert!(bare.len() < h.len());
        assert_eq!(
            sniff_tls(&bare),
            sniffed(Some(Tls), None),
            "no SNI: no name"
        );
        assert_eq!(sniff_tls(b"GET / HTTP/1.1\r\n"), sniffed(None, None));
        assert_eq!(sniff_tls(b"SSH-2.0-OpenSSH_9.9\r\n"), sniffed(None, None));
        let not_hello = [22, 3, 1, 0, 4, 2, 0, 0, 0];
        assert_eq!(
            sniff_tls(&not_hello),
            sniffed(Some(Tls), None),
            "not a ClientHello"
        );
        let rustls = client_hello("echo.test");
        assert_eq!(sniff_tls(&rustls), sniffed(Some(Tls), Some("echo.test")));
    }

    #[test]
    fn sniff_http_takes_the_host_without_its_port() {
        let http = |n: Option<&str>| sniffed(Some(Http), n);
        let head = b"GET / HTTP/1.1\r\nHost: Example.ORG:8080\r\n\r\n";
        assert_eq!(sniff_http(head), http(Some("example.org")));
        let head = b"GET /x HTTP/1.1\r\nUser-Agent: a\r\nHost: Example.COM:8080\r\n\r\n";
        assert_eq!(sniff_http(head), http(Some("example.com")));
        let head = b"POST / HTTP/1.0\r\nhost:a.test\r\n";
        assert_eq!(
            sniff_http(head),
            http(Some("a.test")),
            "decided at the Host line"
        );
        assert_eq!(sniff_http(b"GET / HT"), None);
        assert_eq!(sniff_http(b"GET / HTTP/1.1\r\nAccept: */*\r\n"), None);
        assert_eq!(sniff_http(b"GET / HTTP/1.0\r\n\r\n"), http(None), "no Host");
        let head = b"GET / HTTP/1.1\r\nUser-Agent: a\r\n\r\n";
        assert_eq!(sniff_http(head), http(None), "a head with no Host");
        let head = b"GET / HTTP/1.1\r\nHost: [::1]:80\r\n";
        assert_eq!(sniff_http(head), http(None), "an IPv6 literal is no name");
        assert_eq!(sniff_http(b"SSH-2.0-x\r\n"), sniffed(None, None));
        assert_eq!(sniff_http(&[22, 3, 1, 0, 5]), sniffed(None, None));
        assert_eq!(sniff_http(b"\x16\x03"), sniffed(None, None));
    }

    // --- Node's fake inner backend and the guest's view ------------------------------

    #[derive(Debug, Default)]
    struct FakeConn {
        id: Option<ConnId>,
        to: String,
        written: Vec<Vec<u8>>,
        ended: bool,
        destroyed: bool,
        paused: bool,
        buffered: usize,
    }

    #[derive(Debug, Default)]
    struct FakeFlow {
        id: Option<FlowId>,
        to: String,
        sent: Vec<Vec<u8>>,
        closed: bool,
    }

    #[derive(Default)]
    struct Seen {
        conns: Vec<FakeConn>,
        flows: Vec<FakeFlow>,
        lookups: Vec<String>,
        closed: bool,
    }

    impl Seen {
        fn conn(&mut self, id: ConnId) -> Option<&mut FakeConn> {
            self.conns.iter_mut().find(|c| c.id == Some(id))
        }

        fn flow(&mut self, id: FlowId) -> Option<&mut FakeFlow> {
            self.flows.iter_mut().find(|f| f.id == Some(id))
        }
    }

    /// Node's fakeInner: records each call; `auto` answers a connect with `Connected` at once;
    /// `DNS.test` is 198.18.0.7, every other name 192.0.2.1.
    struct Fake {
        seen: Arc<Mutex<Seen>>,
        sink: EventSink,
        auto: bool,
        udp: bool,
    }

    impl Fake {
        fn open(&mut self, id: ConnId, to: String) {
            let c = FakeConn {
                id: Some(id),
                to,
                ..FakeConn::default()
            };
            lock(&self.seen).conns.push(c);
            if self.auto {
                self.sink.push(Event::Connected(id));
            }
        }
    }

    impl Backend for Fake {
        fn connect(&mut self, id: ConnId, to: SocketAddrV4) {
            self.open(id, to.to_string());
        }

        fn connect_host(&mut self, id: ConnId, host: &str, port: u16) {
            self.open(id, format!("{host}:{port}"));
        }

        fn fail_connect(&mut self, id: ConnId, err: NetError) {
            self.sink.push(Event::Closed(id, Some(err)));
        }

        fn write(&mut self, id: ConnId, data: &[u8]) {
            if let Some(c) = lock(&self.seen).conn(id) {
                c.written.push(data.to_vec());
            }
        }

        fn end(&mut self, id: ConnId) {
            if let Some(c) = lock(&self.seen).conn(id) {
                c.ended = true;
            }
        }

        fn destroy(&mut self, id: ConnId) {
            if let Some(c) = lock(&self.seen).conn(id) {
                c.destroyed = true;
            }
        }

        fn pause(&mut self, id: ConnId) {
            if let Some(c) = lock(&self.seen).conn(id) {
                c.paused = true;
            }
        }

        fn resume(&mut self, id: ConnId) {
            if let Some(c) = lock(&self.seen).conn(id) {
                c.paused = false;
            }
        }

        fn buffered(&self, id: ConnId) -> usize {
            lock(&self.seen).conn(id).map_or(0, |c| c.buffered)
        }

        fn has_udp(&self) -> bool {
            self.udp
        }

        fn udp_open(&mut self, id: FlowId, to: SocketAddrV4) {
            let f = FakeFlow {
                id: Some(id),
                to: to.to_string(),
                ..FakeFlow::default()
            };
            lock(&self.seen).flows.push(f);
        }

        fn udp_send(&mut self, id: FlowId, data: &[u8]) {
            if let Some(f) = lock(&self.seen).flow(id) {
                f.sent.push(data.to_vec());
            }
        }

        fn udp_close(&mut self, id: FlowId) {
            if let Some(f) = lock(&self.seen).flow(id) {
                f.closed = true;
            }
        }

        fn lookup(&mut self, id: QueryId, name: &str) {
            lock(&self.seen).lookups.push(name.to_string());
            let a = if name.eq_ignore_ascii_case("dns.test") {
                Ipv4Addr::new(198, 18, 0, 7)
            } else {
                Ipv4Addr::new(192, 0, 2, 1)
            };
            self.sink.push(Event::Lookup(id, Ok(vec![a])));
        }

        fn close_all(&mut self) {
            lock(&self.seen).closed = true;
        }
    }

    impl LoopBackend for Fake {}

    /// One connection as the stack sees it: its events by Node's names, its data, its close.
    #[derive(Debug, Default, PartialEq)]
    struct View {
        log: Vec<&'static str>,
        data: Vec<u8>,
        closed: Option<Option<NetError>>,
    }

    fn view(got: &[Event], id: ConnId) -> View {
        let mut v = View::default();
        for ev in got {
            match ev {
                Event::Connected(i) if *i == id => v.log.push("connect"),
                Event::Data(i, d) if *i == id => v.data.extend_from_slice(d),
                Event::End(i) if *i == id => v.log.push("end"),
                Event::Drained(i) if *i == id => v.log.push("drain"),
                Event::Closed(i, e) if *i == id => {
                    v.log.push("close");
                    v.closed = Some(e.clone());
                }
                _ => {}
            }
        }
        v
    }

    type Asked = Arc<Mutex<Vec<PolicyInfo>>>;
    type Lines = Arc<Mutex<Vec<String>>>;

    /// `policy` with its calls recorded.
    fn recorded(policy: NamePolicy, asked: &Asked) -> NamePolicy {
        let (a, decide) = (asked.clone(), policy.decide.clone());
        NamePolicy {
            decide: Arc::new(move |i: &PolicyInfo| {
                lock(&a).push(i.clone());
                decide(i)
            }),
            ..policy
        }
    }

    fn collector() -> (Log, Lines) {
        let lines = Lines::default();
        let l = lines.clone();
        let log: Log = Arc::new(move |s: &str| lock(&l).push(s.to_string()));
        (log, lines)
    }

    struct Rig {
        h: BackendHarness<PolicyBackend>,
        seen: Arc<Mutex<Seen>>,
        /// The fake inner backend's sink: the test pushes its events there.
        inner: EventSink,
        asked: Asked,
        lines: Lines,
        /// Every event the policy backend sent so far.
        got: Vec<Event>,
    }

    /// `policy` around the fake inner backend.
    fn rig_with(policy: NamePolicy, auto: bool, udp: bool) -> Rig {
        let seen = Arc::new(Mutex::new(Seen::default()));
        let asked = Asked::default();
        let (log, lines) = collector();
        let policy = recorded(policy, &asked);
        let cell = Arc::new(Mutex::new(None));
        let (c, s) = (cell.clone(), seen.clone());
        let h = BackendHarness::new(move |_, sink| {
            let events = sink.detached();
            *lock(&c) = Some(events.clone());
            let inner = Box::new(Fake {
                seen: s,
                sink: events.clone(),
                auto,
                udp,
            });
            PolicyBackend::new(inner, events, policy, sink, log)
        });
        let inner = lock(&cell).take().unwrap();
        Rig {
            h,
            seen,
            inner,
            asked,
            lines,
            got: Vec::new(),
        }
    }

    fn rig(decide: impl Fn(&PolicyInfo) -> Verdict + Send + Sync + 'static) -> Rig {
        rig_with(NamePolicy::new(decide), true, true)
    }

    impl Rig {
        /// Turns the backend for `d`; the events it sent are kept.
        fn run(&mut self, d: Duration) {
            self.got.extend(self.h.run_for(d));
        }

        fn turn(&mut self) {
            self.run(Duration::from_millis(2));
        }

        fn until(&mut self, what: &str, f: impl Fn(&Rig) -> bool) {
            let t = Instant::now();
            while !f(self) {
                assert!(
                    t.elapsed() < LIMIT,
                    "{what}: not within {LIMIT:?}: {:?}",
                    self.got
                );
                self.turn();
            }
        }

        fn asked(&self) -> Vec<PolicyInfo> {
            lock(&self.asked).clone()
        }

        fn lines(&self) -> Vec<String> {
            lock(&self.lines).clone()
        }

        fn view(&self, id: ConnId) -> View {
            view(&self.got, id)
        }

        fn conns(&self) -> usize {
            lock(&self.seen).conns.len()
        }

        fn flows(&self) -> usize {
            lock(&self.seen).flows.len()
        }

        fn to(&self) -> Vec<String> {
            lock(&self.seen)
                .conns
                .iter()
                .map(|c| c.to.clone())
                .collect()
        }

        fn writes(&self, i: usize) -> usize {
            lock(&self.seen).conns[i].written.len()
        }

        fn written(&self, i: usize) -> Vec<u8> {
            lock(&self.seen).conns[i].written.concat()
        }

        fn closed(&self, id: FlowId) -> bool {
            let c = |e: &Event| matches!(e, Event::FlowClosed(f, _) if *f == id);
            self.got.iter().any(c)
        }
    }

    /// A verdict the test hands over later.
    #[derive(Clone, Default)]
    struct Latch(Arc<(Mutex<Option<Verdict>>, Condvar)>);

    impl Latch {
        fn wait(&self) -> Verdict {
            let (m, cv) = &*self.0;
            let v = cv.wait_while(lock(m), |v| v.is_none()).unwrap();
            v.clone().unwrap()
        }

        fn release(&self, v: Verdict) {
            *lock(&self.0.0) = Some(v);
            self.0.1.notify_all();
        }
    }

    #[test]
    fn a_sniffed_port_accepts_at_once_and_replays_the_held_bytes() {
        let h = re_record(HELLO, 700);
        let mut r = rig(|_| Allow);
        r.h.be.connect(C1, at([93, 184, 215, 14], 443));
        r.turn();
        let v = r.view(C1);
        assert_eq!(
            v.log,
            ["connect"],
            "SYN answered before the inner backend is asked"
        );
        assert_eq!(r.conns(), 0);
        for piece in h.chunks(100) {
            assert!(
                r.asked().is_empty(),
                "no verdict before the whole ClientHello"
            );
            r.h.be.write(C1, piece);
        }
        assert_eq!(
            r.h.be.buffered(C1),
            h.len(),
            "held bytes count against the window"
        );
        r.until("the inner connect", |r| r.conns() == 1);
        let want = named(info([93, 184, 215, 14], 443), Tls, Some("example.org"));
        assert_eq!(r.asked(), [want]);
        assert_eq!(
            r.to(),
            ["93.184.215.14:443"],
            "the guest's address, by default"
        );
        r.until("the replay", |r| r.writes(0) > 0);
        assert_eq!(r.written(0), h);
        assert_eq!(r.h.be.buffered(C1), 0);
        assert_eq!(r.view(C1).log, ["connect", "drain"]);
        r.h.be.write(C1, b"more");
        let last = lock(&r.seen).conns[0].written.last().cloned();
        assert_eq!(last.as_deref(), Some(&b"more"[..]), "then straight through");
        r.inner.push(Event::Data(C1, b"hi".to_vec()));
        r.inner.push(Event::Closed(C1, None));
        r.until("the close", |r| r.view(C1).closed.is_some());
        let v = r.view(C1);
        assert_eq!((v.data.as_slice(), v.closed), (&b"hi"[..], Some(None)));
    }

    #[test]
    fn bytes_that_are_not_tls_ask_at_once_and_port_80_sniffs_the_host() {
        let mut r = rig(|_| Allow);
        r.h.be.connect(C1, at([192, 0, 2, 1], 443));
        r.turn();
        r.h.be.write(C1, b"hello\n");
        r.until("the inner connect", |r| r.conns() == 1);
        assert_eq!(r.asked()[0], info([192, 0, 2, 1], 443));
        r.until("the replay", |r| r.writes(0) == 1);
        assert_eq!(r.written(0), b"hello\n");

        r.h.be.connect(C2, at([192, 0, 2, 1], 80));
        r.turn();
        r.h.be.write(C2, b"GET / HTTP/1.1\r\nHo");
        r.h.be
            .write(C2, b"st: www.Example.com\r\nAccept: */*\r\n\r\n");
        r.until("the second connect", |r| r.conns() == 2);
        let want = named(info([192, 0, 2, 1], 80), Http, Some("www.example.com"));
        assert_eq!(r.asked()[1], want);
    }

    #[test]
    fn deny_resets_and_redirect_or_connect_by_name_choose_the_target() {
        let example = |i: &PolicyInfo| i.name.as_deref() == Some("example.org");
        let mut deny = rig(move |i| if example(i) { Refuse } else { Allow });
        deny.h.be.connect(C1, at([192, 0, 2, 1], 443));
        deny.turn();
        deny.h.be.write(C1, HELLO);
        deny.until("the reset", |r| r.view(C1).closed.is_some());
        let v = deny.view(C1);
        assert_eq!(v.log, ["connect", "close"]);
        assert_eq!(v.closed, Some(refused_by_policy()));
        assert_eq!(deny.conns(), 0, "never connected");

        let mirror = Verdict::Connect {
            host: Some("mirror.test".into()),
            port: Some(8443),
        };
        let route = rig(move |i| if example(i) { mirror.clone() } else { Allow });
        let by_name = NamePolicy {
            connect_by_name: true,
            ..NamePolicy::new(|_| Allow)
        };
        let keep = NamePolicy {
            connect_by_name: true,
            ..NamePolicy::new(|i| Verdict::Connect {
                host: Some(i.host.to_string()),
                port: None,
            })
        };
        let rigs = [
            route,
            rig_with(by_name, true, true),
            rig_with(keep, true, true),
        ];
        let mut targets = Vec::new();
        for mut r in rigs {
            r.h.be.connect(C1, at([192, 0, 2, 1], 443));
            r.turn();
            r.h.be.write(C1, HELLO);
            r.until("the inner connect", |r| r.conns() == 1);
            targets.extend(r.to());
        }
        assert_eq!(
            targets,
            ["mirror.test:8443", "example.org:443", "192.0.2.1:443"]
        );
    }

    #[test]
    fn a_panicking_policy_refuses_with_nodes_line_and_a_slow_one_is_waited_for() {
        let mut p = rig(|_| panic!("boom"));
        p.h.be.connect(C1, at([192, 0, 2, 1], 443));
        p.turn();
        p.h.be.write(C1, HELLO);
        p.until("the reset", |r| r.view(C1).closed.is_some());
        assert_eq!(p.view(C1).closed, Some(refused_by_policy()));
        let line = "[net] policy for tcp 192.0.2.1:443 (example.org) failed: boom";
        assert_eq!(p.lines(), [line]);
        p.h.be.connect(C2, at([192, 0, 2, 1], 22));
        p.until("the refusal", |r| r.view(C2).closed.is_some());
        assert_eq!(p.view(C2).log, ["close"]);
        assert_eq!(p.conns(), 0);

        let mut slow = rig(|_| {
            thread::sleep(Duration::from_millis(30));
            Allow
        });
        slow.h.be.connect(C1, at([192, 0, 2, 1], 22));
        slow.until("the inner connect", |r| r.conns() == 1);
        slow.until("the connect", |r| r.view(C1).log == ["connect"]);
    }

    #[test]
    fn the_cap_the_timeout_and_fin_ask_without_a_name() {
        let capped = NamePolicy {
            max_bytes: 600,
            ..NamePolicy::new(|_| Allow)
        };
        let mut c = rig_with(capped, true, true);
        c.h.be.connect(C1, at([192, 0, 2, 1], 443));
        c.turn();
        c.h.be.write(C1, &HELLO[..500]);
        c.turn();
        assert!(c.asked().is_empty());
        c.h.be.write(C1, &HELLO[500..1000]);
        c.until("the verdict", |r| r.asked().len() == 1);
        let mut tls = info([192, 0, 2, 1], 443);
        tls.protocol = Some(Tls);
        assert_eq!(c.asked()[0], tls);
        c.until("the replay", |r| r.conns() == 1 && r.writes(0) == 2);
        c.h.be.write(C1, &HELLO[1000..]);
        assert_eq!(c.written(0), HELLO, "nothing lost past the cap");

        let timed = NamePolicy {
            timeout: Duration::from_millis(20),
            ..NamePolicy::new(|_| Allow)
        };
        let mut t = rig_with(timed, true, true);
        t.h.be.connect(C1, at([192, 0, 2, 1], 443));
        t.until("the verdict", |r| r.asked().len() == 1);
        let no_bytes = info([192, 0, 2, 1], 443);
        assert_eq!(t.asked()[0], no_bytes, "no bytes: no protocol");
        t.until("the inner connect", |r| r.conns() == 1);
        t.turn();
        assert_eq!(t.view(C1).log, ["connect"]);

        let mut f = rig(|_| Allow);
        f.h.be.connect(C1, at([192, 0, 2, 1], 80));
        f.turn();
        f.h.be.write(C1, b"GET / HTTP/1.1\r\n");
        f.h.be.end(C1);
        f.until("the inner connect", |r| r.conns() == 1);
        let mut http = info([192, 0, 2, 1], 80);
        http.protocol = Some(Http);
        assert_eq!(f.asked()[0], http);
        f.until("the end", |r| lock(&r.seen).conns[0].ended);
        assert_eq!(
            f.written(0),
            b"GET / HTTP/1.1\r\n",
            "replayed, then the FIN"
        );
    }

    #[test]
    fn a_guest_close_before_the_verdict_makes_no_call_or_no_connect() {
        let timed = NamePolicy {
            timeout: Duration::from_millis(20),
            ..NamePolicy::new(|_| Allow)
        };
        let mut a = rig_with(timed, true, true);
        a.h.be.connect(C1, at([192, 0, 2, 1], 443));
        a.turn();
        a.h.be.write(C1, &HELLO[..100]);
        a.h.be.destroy(C1);
        a.run(Duration::from_millis(40));
        assert!(a.asked().is_empty(), "the timer was cancelled");

        let latch = Latch::default();
        let l = latch.clone();
        let mut p = rig(move |_| l.wait());
        p.h.be.connect(C1, at([192, 0, 2, 1], 443));
        p.turn();
        p.h.be.write(C1, HELLO);
        p.until("the policy asked", |r| r.asked().len() == 1);
        p.h.be.destroy(C1);
        latch.release(Allow);
        p.run(Duration::from_millis(20));
        assert_eq!(p.conns(), 0, "never connected");

        let mut s = rig_with(NamePolicy::new(|_| Allow), false, true);
        s.h.be.connect(C1, at([192, 0, 2, 1], 443));
        s.turn();
        s.h.be.write(C1, HELLO);
        s.until("the inner connect", |r| r.conns() == 1);
        s.h.be.destroy(C1);
        assert!(
            lock(&s.seen).conns[0].destroyed,
            "a connect in progress is dropped"
        );
        s.inner.push(Event::Connected(C1));
        s.turn();
        assert_eq!(s.writes(0), 0);
        let logs = [a.view(C1).log, p.view(C1).log, s.view(C1).log];
        assert_eq!(logs, [["connect"], ["connect"], ["connect"]]);
    }

    #[test]
    fn an_inner_connect_failure_after_the_early_accept_is_a_reset() {
        let mut r = rig_with(NamePolicy::new(|_| Allow), false, true);
        r.h.be.connect(C1, at([192, 0, 2, 1], 443));
        r.h.be.connect(C2, at([192, 0, 2, 1], 443));
        r.turn();
        r.h.be.write(C1, HELLO);
        r.h.be.write(C2, HELLO);
        r.until("both inner connects", |r| r.conns() == 2);
        let refused = NetError {
            refused: true,
            text: "connection refused".into(),
        };
        r.inner.push(Event::Closed(C1, Some(refused.clone())));
        r.inner.push(Event::Closed(C2, None));
        r.until("both closes", |r| r.view(C2).closed.is_some());
        assert_eq!(r.view(C1).log, ["connect", "close"]);
        assert_eq!(r.view(C1).closed, Some(Some(refused)));
        let reset = matches!(r.view(C2).closed, Some(Some(_)));
        assert!(
            reset,
            "an error, so the stack resets instead of ending cleanly"
        );
    }

    #[test]
    fn other_ports_are_decided_at_connect_and_deny_is_a_refusal() {
        let policy = NamePolicy::new(|i| if i.port == 25 { Refuse } else { Allow });
        let mut r = rig_with(policy, false, true);
        r.h.be.lookup(QueryId(1), "DNS.test");
        let dns = Ipv4Addr::new(198, 18, 0, 7);
        let answer = Event::Lookup(QueryId(1), Ok(vec![dns]));
        r.until("the lookup", |r| r.got.contains(&answer));
        r.h.be.connect(C1, SocketAddrV4::new(dns, 22));
        r.until("the inner connect", |r| r.conns() == 1);
        let want = PolicyInfo {
            dns_name: Some("dns.test".into()),
            ..info([198, 18, 0, 7], 22)
        };
        assert_eq!(r.asked()[0].transport, Transport::Dns, "the lookup first");
        assert_eq!(r.asked()[1], want);
        assert!(r.view(C1).log.is_empty(), "not accepted early");
        r.inner.push(Event::Connected(C1));
        r.turn();
        assert_eq!(r.view(C1).log, ["connect"]);
        r.h.be.connect(C2, at([192, 0, 2, 1], 25));
        r.until("the refusal", |r| r.view(C2).closed.is_some());
        assert_eq!(r.view(C2).log, ["close"]);
        assert_eq!(r.view(C2).closed, Some(refused_by_policy()));
        assert_eq!(r.conns(), 1);

        let none = NamePolicy {
            sniff: Vec::new(),
            ..NamePolicy::new(|_| Allow)
        };
        let mut n = rig_with(none, false, true);
        n.h.be.connect(C1, at([192, 0, 2, 1], 443));
        n.until("443 decided at connect", |r| r.conns() == 1);
        assert!(n.view(C1).log.is_empty());
    }

    #[test]
    fn pause_end_and_backpressure_while_held_apply_once_up() {
        let mut r = rig_with(NamePolicy::new(|_| Allow), false, true);
        r.h.be.connect(C1, at([192, 0, 2, 1], 443));
        r.turn();
        r.h.be.write(C1, HELLO);
        r.h.be.write(C1, b"early data");
        r.h.be.end(C1);
        r.h.be.pause(C1);
        r.until("the inner connect", |r| r.conns() == 1);
        assert_eq!(r.h.be.buffered(C1), HELLO.len() + 10);
        assert_eq!(r.writes(0), 0, "nothing written before the inner Connected");
        lock(&r.seen).conns[0].buffered = 1234;
        r.inner.push(Event::Connected(C1));
        r.turn();
        {
            let s = lock(&r.seen);
            assert!(
                s.conns[0].paused && s.conns[0].ended,
                "pause and end applied"
            );
        }
        assert_eq!(r.written(0).len(), HELLO.len() + 10);
        let b = r.h.be.buffered(C1);
        assert_eq!(b, 1234, "the inner connection's buffer from now on");
        r.h.be.resume(C1);
        assert!(!lock(&r.seen).conns[0].paused);
        r.inner.push(Event::Drained(C1));
        r.inner.push(Event::End(C1));
        r.turn();
        assert_eq!(r.view(C1).log, ["connect", "drain", "drain", "end"]);
    }

    #[test]
    fn udp_is_decided_without_a_name_and_deny_is_port_unreachable() {
        let nine = Verdict::Connect {
            host: Some("9.9.9.9".into()),
            port: None,
        };
        let mut r = rig(move |i| match i.port {
            443 => Refuse,
            53 => nine.clone(),
            _ => Allow,
        });
        assert!(r.h.be.has_udp());
        r.h.be.udp_open(F1, at([192, 0, 2, 1], 123));
        r.h.be.udp_send(F1, b"a");
        r.h.be.udp_send(F1, b"b");
        r.until("the inner flow", |r| r.flows() == 1);
        assert_eq!(lock(&r.seen).flows[0].sent, [b"a", b"b"]);
        r.inner.push(Event::Datagram(F1, b"r".to_vec()));
        let back = Event::Datagram(F1, b"r".to_vec());
        r.until("the answer", |r| r.got.contains(&back));
        r.h.be.udp_open(F2, at([192, 0, 2, 1], 53));
        r.until("the second flow", |r| r.flows() == 2);
        assert_eq!(lock(&r.seen).flows[1].to, "9.9.9.9:53");
        r.h.be.udp_open(F3, at([192, 0, 2, 1], 443));
        r.until("the refusal", |r| r.closed(F3));
        assert!(r.got.contains(&Event::FlowClosed(F3, refused_by_policy())));
        assert_eq!(r.flows(), 2);
        assert_eq!(r.asked()[0].transport, Transport::Udp);
        r.h.be.udp_close(F1);
        assert!(lock(&r.seen).flows[0].closed);
        r.h.be.close_all();
        assert!(lock(&r.seen).closed, "close_all closes the inner backend");
        let no_udp = rig_with(NamePolicy::new(|_| Allow), true, false);
        assert!(!no_udp.h.be.has_udp(), "no inner udp, no udp");

        // Through the stack: a refused flow is ICMP port unreachable, without a line.
        let mut h = LoopHarness::with_backend(Policy::open(), |_, sink, log| {
            let events = sink.detached();
            let inner = Box::new(Fake {
                seen: Arc::default(),
                sink: events.clone(),
                auto: true,
                udp: true,
            });
            let p = NamePolicy::new(|_| Refuse);
            let b: Box<dyn LoopBackend> = Box::new(PolicyBackend::new(inner, events, p, sink, log));
            Ok(b)
        });
        h.send(udp(5353, Ipv4Addr::new(192, 0, 2, 1), 443, b"x"));
        let got = h.until(|f| !f.is_empty(), LIMIT);
        assert_eq!((got[0].icmp_type, got[0].f[35]), (Some(3), 3), "{got:?}");
        assert!(h.lines().is_empty(), "{:?}", h.lines());
    }

    fn lookups(r: &Rig) -> usize {
        let lookup = |e: &&Event| matches!(e, Event::Lookup(..));
        r.got.iter().filter(lookup).count()
    }

    #[test]
    fn a_lookup_is_asked_and_a_refusal_is_nxdomain() {
        let api = |i: &PolicyInfo| i.dns_name.as_deref() == Some("api.example.test");
        let mut r = rig(move |i| if api(i) { Allow } else { Refuse });
        r.h.be.lookup(QueryId(1), "Secret.Attacker.test");
        r.h.be.lookup(QueryId(2), "api.example.test");
        r.until("two answers", |r| lookups(r) == 2);
        let nx = Event::Lookup(QueryId(1), Err(LookupError::NotFound));
        assert!(r.got.contains(&nx), "{:?}", r.got);
        let a = Ipv4Addr::new(192, 0, 2, 1);
        assert!(r.got.contains(&Event::Lookup(QueryId(2), Ok(vec![a]))));
        let seen = lock(&r.seen).lookups.clone();
        assert_eq!(seen, ["api.example.test"], "the refused name never left");
        let mut names: Vec<_> = r.asked().into_iter().map(|i| i.dns_name).collect();
        names.sort();
        let want = ["api.example.test", "secret.attacker.test"].map(|n| Some(n.to_string()));
        assert_eq!(names, want);
        let secret = PolicyInfo {
            dns_name: Some("secret.attacker.test".into()),
            ..PolicyInfo::new(Transport::Dns, Ipv4Addr::UNSPECIFIED, 0)
        };
        assert!(r.asked().contains(&secret), "{:?}", r.asked());
    }

    #[test]
    fn a_lookup_verdict_that_connects_lets_it_go_on_and_a_panic_refuses() {
        let mut r = rig(|i| match i.dns_name.as_deref() {
            Some("boom.test") => panic!("boom"),
            _ => Verdict::Connect {
                host: Some("proxy.test".into()),
                port: None,
            },
        });
        r.h.be.lookup(QueryId(1), "a.test");
        r.h.be.lookup(QueryId(2), "boom.test");
        r.until("two answers", |r| lookups(r) == 2);
        let a = Ipv4Addr::new(192, 0, 2, 1);
        assert!(r.got.contains(&Event::Lookup(QueryId(1), Ok(vec![a]))));
        let nx = Event::Lookup(QueryId(2), Err(LookupError::NotFound));
        assert!(r.got.contains(&nx), "{:?}", r.got);
        assert_eq!(lock(&r.seen).lookups, ["a.test"]);
        assert_eq!(r.lines(), ["[net] policy for dns boom.test failed: boom"]);
    }

    #[test]
    fn a_lookups_log_line_escapes_the_guests_name() {
        let mut r = rig(|_| panic!("boom"));
        r.h.be.lookup(QueryId(1), "a\n[host] forged\x1b.test");
        r.until("the answer", |r| lookups(r) == 1);
        let line = "[net] policy for dns a\\x0a[host] forged\\x1b.test failed: boom";
        assert_eq!(r.lines(), [line]);
    }

    #[test]
    fn through_the_stack_a_refused_lookup_is_nxdomain() {
        let seen = Arc::new(Mutex::new(Seen::default()));
        let s = seen.clone();
        let mut h = LoopHarness::with_backend(Policy::open(), move |_, sink, log| {
            let events = sink.detached();
            let inner = Box::new(Fake {
                seen: s,
                sink: events.clone(),
                auto: true,
                udp: true,
            });
            let p = NamePolicy::new(|_| Refuse);
            let b: Box<dyn LoopBackend> = Box::new(PolicyBackend::new(inner, events, p, sink, log));
            Ok(b)
        });
        h.send(udp(5353, DNS, 53, &dns_query("data.attacker.test", 1, 7)));
        let got = h.until(|f| !f.is_empty(), LIMIT);
        assert_eq!(got[0].payload[3] & 15, 3, "NXDOMAIN: {got:?}");
        assert!(lock(&seen).lookups.is_empty());
    }

    /// A server on 127.0.0.1 without TLS: it keeps what it gets and answers "ok" once `want`
    /// bytes came; `accepted` counts its connections.
    fn raw_server(want: usize) -> (u16, Arc<Mutex<Vec<u8>>>, Arc<AtomicUsize>) {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = l.local_addr().unwrap().port();
        let got = Arc::new(Mutex::new(Vec::new()));
        let accepted = Arc::new(AtomicUsize::new(0));
        let (g, a) = (got.clone(), accepted.clone());
        thread::spawn(move || {
            for s in l.incoming() {
                let Ok(mut s) = s else { continue };
                a.fetch_add(1, SeqCst);
                let g = g.clone();
                thread::spawn(move || {
                    let mut b = vec![0; 65536];
                    while let Ok(n @ 1..) = s.read(&mut b) {
                        let mut all = lock(&g);
                        all.extend_from_slice(&b[..n]);
                        if all.len() >= want {
                            let _ = s.write_all(b"ok");
                        }
                    }
                });
            }
        });
        (port, got, accepted)
    }

    #[test]
    fn through_the_stack_and_the_direct_backend() {
        let (port, got, accepted) = raw_server(HELLO.len());
        let asked = Asked::default();
        let stack = |policy: NamePolicy| {
            let policy = NamePolicy {
                sniff: vec![(port, Tls)],
                ..recorded(policy, &asked)
            };
            LoopHarness::with_backend(Policy::open(), move |registry, sink, log| {
                let events = sink.detached();
                let direct = DirectBackend::new(registry, events.clone(), DirectConfig::default());
                let inner = Box::new(direct);
                let b: Box<dyn LoopBackend> =
                    Box::new(PolicyBackend::new(inner, events, policy, sink, log));
                Ok(b)
            })
        };
        let example = |i: &PolicyInfo| i.name.as_deref() == Some("example.org");
        let mut h = stack(NamePolicy::new(
            move |i| if example(i) { Allow } else { Refuse },
        ));
        // Guest::connect checks that the first frame is the SYN-ACK.
        let mut g = Guest::connect(&mut h, 40100, (GATEWAY, port), &MSS);
        assert_eq!(
            accepted.load(SeqCst),
            0,
            "accepted before the inner connect"
        );
        g.data = HELLO.to_vec();
        for seg in HELLO.chunks(1000) {
            h.send(g.segment(g.nxt, ACK, seg));
            g.nxt = g.nxt.wrapping_add(seg.len() as u32);
        }
        g.drive(&mut h, LIMIT, |g| g.got == b"ok");
        assert_eq!(*lock(&got), HELLO, "the hello reached the server intact");
        assert_eq!(lock(&asked)[0].name.as_deref(), Some("example.org"));

        // The same with a policy that refuses.
        let mut h = stack(NamePolicy::new(|_| Refuse));
        h.send(tcp(40101, GATEWAY, port, 1000, 0, SYN, &[], &MSS));
        let sa = h.until(|f| !f.is_empty(), LIMIT);
        assert_eq!(sa[0].flags, Some(SYN | ACK));
        let rcv = sa[0].seq.unwrap().wrapping_add(1);
        h.send(tcp(
            40101,
            GATEWAY,
            port,
            1001,
            rcv,
            ACK,
            &HELLO[..1000],
            &[],
        ));
        h.send(tcp(
            40101,
            GATEWAY,
            port,
            2001,
            rcv,
            ACK,
            &HELLO[1000..],
            &[],
        ));
        let rst = |f: &[crate::nettest::Parsed]| f.iter().any(|r| r.flags.unwrap_or(0) & RST != 0);
        h.until(rst, LIMIT);
        assert_eq!(
            lock(&got).len(),
            HELLO.len(),
            "nothing more reached the server"
        );
        assert_eq!(accepted.load(SeqCst), 1, "the refused one never connected");
        let line = format!("[net] tcp 10.0.2.2:{port}: connection refused by policy");
        assert_eq!(h.lines(), [line]);
    }

    /// The sandbox's shape: the closed policy, connect by name, a name policy that allows all;
    /// the guest connects to a public address on `port` and sends `Host: HOST`.
    fn sniffed_host_to(port: u16, host: &str) -> LoopHarness {
        let net = Net {
            policy: Policy::closed(),
            name_policy: Some(NamePolicy {
                connect_by_name: true,
                sniff: vec![(port, Http)],
                ..NamePolicy::new(|_| Allow)
            }),
            ..Net::cli(NetBackendKind::Direct, None)
        };
        let mut h = LoopHarness::with_backend(net.policy.clone(), move |registry, sink, log| {
            make_backend(&net, registry, sink, log)
        });
        let public = Ipv4Addr::new(93, 184, 215, 14);
        h.send(tcp(40300, public, port, 1000, 0, SYN, &[], &MSS));
        let sa = h.until(|f| !f.is_empty(), LIMIT);
        assert_eq!(sa[0].flags, Some(SYN | ACK), "accepted at once");
        let rcv = sa[0].seq.unwrap().wrapping_add(1);
        let head = format!("GET / HTTP/1.1\r\nHost: {host}\r\n\r\n");
        let data = tcp(40300, public, port, 1001, rcv, ACK, head.as_bytes(), &[]);
        h.send(data);
        let rst = |f: &[crate::nettest::Parsed]| f.iter().any(|r| r.flags.unwrap_or(0) & RST != 0);
        h.until(rst, LIMIT);
        h
    }

    #[test]
    fn a_sniffed_loopback_address_meets_the_address_policy() {
        let (port, got, accepted) = raw_server(1);
        let h = sniffed_host_to(port, "127.0.0.1");
        assert_eq!(accepted.load(SeqCst), 0, "{:?}", lock(&got));
        let line = format!(
            "[net] tcp 93.184.215.14:{port}: 127.0.0.1: 127.0.0.1 denied by the network policy"
        );
        assert_eq!(h.lines(), [line]);
    }

    #[test]
    fn a_sniffed_metadata_address_is_refused_before_any_connect() {
        let h = sniffed_host_to(80, "169.254.169.254");
        let why = "169.254.169.254: 169.254.169.254 denied by the network policy";
        assert_eq!(h.lines(), [format!("[net] tcp 93.184.215.14:80: {why}")]);
    }

    #[test]
    fn a_routed_literals_other_port_meets_the_address_policy_past_the_policy() {
        let (port, got, accepted) = raw_server(1);
        let base = FetchRoute::Base("http://x.test/".into());
        let net = Net {
            policy: Policy::closed(),
            routes: vec![("127.0.0.1".into(), base)],
            name_policy: Some(NamePolicy::new(|_| Allow)),
            ..Net::cli(NetBackendKind::Direct, None)
        };
        let mut h = LoopHarness::with_backend(net.policy.clone(), move |registry, sink, log| {
            make_backend(&net, registry, sink, log)
        });
        let route = Ipv4Addr::new(198, 51, 100, 1);
        h.send(tcp(40400, route, port, 1000, 0, SYN, &[], &MSS));
        let sa = h.until(|f| !f.is_empty(), LIMIT);
        assert_eq!(sa[0].flags.unwrap() & RST, RST, "{sa:?}");
        assert_eq!(accepted.load(SeqCst), 0, "{:?}", lock(&got));
        let why = "127.0.0.1: 127.0.0.1 denied by the network policy";
        let line = format!("[net] tcp connect 198.51.100.1:{port}: {why}");
        assert_eq!(h.lines(), [line]);
    }

    /// The backend's answer for `name`.
    fn lookup(h: &mut BackendHarness<PolicyBackend>, q: QueryId, name: &str) -> Ipv4Addr {
        h.be.lookup(q, name);
        let got = h.until(|e| !e.is_empty(), LIMIT);
        match got.as_slice() {
            [Event::Lookup(id, Ok(a))] if *id == q && a.len() == 1 => a[0],
            other => panic!("{name}: {other:?}"),
        }
    }

    #[test]
    fn over_wisp_the_policy_sees_the_placeholder_its_name_and_the_sni() {
        let srv = WispServer::start(Mode::Echo);
        let asked = Asked::default();
        let policy = NamePolicy {
            connect_by_name: true,
            ..recorded(NamePolicy::new(|_| Allow), &asked)
        };
        let (log, _lines) = collector();
        let url = srv.url.clone();
        let mut h = BackendHarness::new(move |_, sink| {
            let events = sink.detached();
            let wisp = WispBackend::new(&url, events.clone(), log.clone(), WispConfig::default());
            PolicyBackend::new(Box::new(wisp), events, policy, sink, log)
        });
        let placeholder = |a: Ipv4Addr| a.octets()[0] == 198 && a.octets()[1] & 0xfe == 18;
        // Node's case: a hello for echo.test to other.test's address comes back from the server.
        let other = lookup(&mut h, QueryId(1), "other.test");
        assert!(placeholder(other), "{other}");
        h.be.connect(C1, SocketAddrV4::new(other, 443));
        let hello = client_hello("echo.test");
        h.be.write(C1, &hello);
        let echoed = h.until(|e| view(e, C1).data.len() >= hello.len(), LIMIT);
        assert_eq!(view(&echoed, C1).data, hello);
        // Node's fixture (SNI example.org) to example.org's address.
        let example = lookup(&mut h, QueryId(2), "example.org");
        assert!(placeholder(example), "{example}");
        h.be.connect(C2, SocketAddrV4::new(example, 443));
        h.be.write(C2, HELLO);
        h.until(|e| view(e, C2).closed.is_some(), LIMIT);
        let lookup = |n: &str| PolicyInfo {
            dns_name: Some(n.into()),
            ..PolicyInfo::new(Transport::Dns, Ipv4Addr::UNSPECIFIED, 0)
        };
        let want = [
            lookup("other.test"),
            PolicyInfo {
                dns_name: Some("other.test".into()),
                ..named(info(other.octets(), 443), Tls, Some("echo.test"))
            },
            lookup("example.org"),
            PolicyInfo {
                dns_name: Some("example.org".into()),
                ..named(info(example.octets(), 443), Tls, Some("example.org"))
            },
        ];
        assert_eq!(*lock(&asked), want);
        let hosts = srv.hosts();
        assert_eq!(
            hosts,
            ["echo.test:443", "example.org:443"],
            "the names, not the addresses"
        );
    }

    /// Allows every lookup, and a connection only by the looked-up name allowed.test.
    fn by_looked_up_name(i: &PolicyInfo) -> Verdict {
        let allowed = i.dns_name.as_deref() == Some("allowed.test");
        if i.transport == Transport::Dns || allowed {
            Allow
        } else {
            Refuse
        }
    }

    #[test]
    fn a_name_that_does_not_normalize_still_replaces_the_old_one() {
        let mut r = rig(by_looked_up_name);
        r.h.be.lookup(QueryId(1), "allowed.test");
        // A literal stands for itself: the address keeps its name.
        r.h.be.lookup(QueryId(2), "192.0.2.1");
        r.until("two answers", |r| lookups(r) == 2);
        r.h.be.connect(C1, at([192, 0, 2, 1], 22));
        r.until("the allowed connect", |r| r.conns() == 1);
        // Fake answers 192.0.2.1 for this name too, which norm_host refuses.
        r.h.be.lookup(QueryId(3), "x1!.t");
        r.until("the third answer", |r| lookups(r) == 3);
        r.h.be.connect(C2, at([192, 0, 2, 1], 22));
        r.until("the refusal", |r| r.view(C2).closed.is_some());
        let tcp = |i: &PolicyInfo| i.transport == Transport::Tcp;
        let names: Vec<_> = r
            .asked()
            .into_iter()
            .filter(tcp)
            .map(|i| i.dns_name)
            .collect();
        assert_eq!(names, [Some("allowed.test".to_string()), None]);
        assert_eq!(r.view(C2).closed, Some(refused_by_policy()));
        assert_eq!(r.conns(), 1);
    }

    #[test]
    fn over_wisp_a_reused_placeholder_loses_its_old_name() {
        let srv = WispServer::start(Mode::Echo);
        let asked = Asked::default();
        let policy = recorded(NamePolicy::new(by_looked_up_name), &asked);
        let (log, _lines) = collector();
        let url = srv.url.clone();
        let mut h = BackendHarness::new(move |_, sink| {
            let events = sink.detached();
            let wisp = WispBackend::new(&url, events.clone(), log.clone(), WispConfig::default());
            PolicyBackend::new(Box::new(wisp), events, policy, sink, log)
        });
        let p = lookup(&mut h, QueryId(1), "allowed.test");
        // Wisp's table holds 2^17 - 1 names: these take every slot, the last one P's. In batches
        // of 256, as the stack sends them.
        let names = (0..(1u32 << 17) - 1).map(|i| format!("x{i}!.t"));
        let names: Vec<String> = names.collect();
        let mut q = 1;
        for batch in names.chunks(256) {
            for n in batch {
                q += 1;
                h.be.lookup(QueryId(q), n);
            }
            h.until(|e| e.len() == batch.len(), LIMIT);
        }
        h.be.connect(C1, SocketAddrV4::new(p, 22));
        h.until(|e| view(e, C1).closed.is_some(), LIMIT);
        let is_tcp = |i: &&PolicyInfo| i.transport == Transport::Tcp;
        let tcp: Vec<_> = lock(&asked).iter().filter(is_tcp).cloned().collect();
        assert_eq!(tcp.len(), 1);
        assert_eq!(tcp[0].dns_name, None, "P stands for another name now");
        let last = format!("{}:22", names.last().unwrap());
        assert!(!srv.hosts().contains(&last), "{:?}", srv.hosts());
    }

    #[test]
    fn over_wisp_a_connection_goes_to_the_name_it_was_judged_by() {
        let srv = WispServer::start(Mode::Echo);
        // The TCP verdict waits, so a lookup asked after the SYN is applied before it.
        let policy = NamePolicy::new(|i: &PolicyInfo| {
            if i.transport == Transport::Tcp {
                thread::sleep(Duration::from_millis(200));
            }
            by_looked_up_name(i)
        });
        let (log, _lines) = collector();
        let url = srv.url.clone();
        let mut h = BackendHarness::new(move |_, sink| {
            let events = sink.detached();
            let wisp = WispBackend::new(&url, events.clone(), log.clone(), WispConfig::default());
            PolicyBackend::new(Box::new(wisp), events, policy, sink, log)
        });
        let p = lookup(&mut h, QueryId(1), "allowed.test");
        // Every other slot of Wisp's 2^17 - 1, so P is the least recent one and still allowed.test.
        let names: Vec<String> = (0..(1u32 << 17) - 2).map(|i| format!("x{i}!.t")).collect();
        let mut q = 1;
        for batch in names.chunks(256) {
            for n in batch {
                q += 1;
                h.be.lookup(QueryId(q), n);
            }
            h.until(|e| e.len() == batch.len(), LIMIT);
        }
        h.be.connect(C1, SocketAddrV4::new(p, 22));
        h.be.lookup(QueryId(q + 1), "evil!.t");
        let answered = |e: &Event| matches!(e, Event::Lookup(id, _) if *id == QueryId(q + 1));
        let done = |e: &[Event]| e.iter().any(answered) && !view(e, C1).log.is_empty();
        let got = h.until(done, LIMIT);
        assert_eq!(view(&got, C1).log, ["connect"]);
        let t = Instant::now();
        while srv.hosts().is_empty() {
            assert!(t.elapsed() < LIMIT, "no CONNECT reached the server");
            h.run_for(Duration::from_millis(10));
        }
        assert_eq!(srv.hosts(), ["allowed.test:22"]);
    }

    #[test]
    fn a_stuck_policy_holds_only_its_own_connection() {
        let latch = Latch::default();
        let l = latch.clone();
        let mut r = rig(move |i| if i.port == 1 { l.wait() } else { Allow });
        r.h.be.connect(C1, at([192, 0, 2, 1], 1));
        r.until("the stuck verdict", |r| r.asked().len() == 1);
        let t = Instant::now();
        for n in 2..5 {
            r.h.be.connect(ConnId(n), at([192, 0, 2, 1], 20 + n as u16));
        }
        r.until("three connects", |r| r.conns() == 3);
        assert!(t.elapsed() < Duration::from_secs(1), "{:?}", t.elapsed());
        assert!(r.view(C1).log.is_empty(), "the stuck one waits");
        latch.release(Refuse);
        r.until("the stuck one's refusal", |r| r.view(C1).closed.is_some());
    }

    #[test]
    fn a_udp_verdict_with_a_name_refuses_the_flow_with_one_line() {
        let mut r = rig(|_| Verdict::Connect {
            host: Some("dns.example".into()),
            port: None,
        });
        r.h.be.udp_open(F1, at([192, 0, 2, 1], 53));
        r.h.be.udp_send(F1, b"q");
        r.until("the refusal", |r| r.closed(F1));
        assert!(r.got.contains(&Event::FlowClosed(F1, refused_by_policy())));
        assert_eq!(r.flows(), 0, "the inner backend never saw it");
        let line = "[net] policy for udp 192.0.2.1:53: a udp flow cannot go to dns.example by name; refused";
        assert_eq!(r.lines(), [line]);
    }

    #[test]
    fn routes_are_answered_before_the_policy() {
        let asked = Asked::default();
        let policy = recorded(NamePolicy::new(|_| Allow), &asked);
        let api = FetchRoute::Handler(Arc::new(|_| Ok(RouteResponse::new(200, "hi"))));
        let net = Net {
            routes: vec![("api.local".into(), api)],
            name_policy: Some(policy),
            ..Net::cli(NetBackendKind::Null(Probe::default()), None)
        };
        let mut h = LoopHarness::with_backend(Policy::open(), move |registry, sink, log| {
            make_backend(&net, registry, sink, log)
        });
        let api = Ipv4Addr::new(198, 51, 100, 1);
        let mut g = Guest::connect(&mut h, 40000, (api, 80), &MSS_WS);
        g.data = b"GET / HTTP/1.1\r\nHost: api.local\r\n\r\n".to_vec();
        g.drive(&mut h, LIMIT, |g| g.got.ends_with(b"hi"));
        assert!(
            lock(&asked).is_empty(),
            "api.local:80 never reaches the policy"
        );
        // Port 443 of a routed name goes on by name: the policy accepts it and sniffs.
        let mut t = Guest::connect(&mut h, 40001, (api, 443), &MSS_WS);
        t.data = HELLO.to_vec();
        t.push(&h, true);
        let end = Instant::now() + LIMIT;
        while lock(&asked).is_empty() {
            assert!(
                Instant::now() < end,
                "the policy was not asked: {:?}",
                h.lines()
            );
            h.lp.turn(Some(Duration::from_millis(10)));
        }
        let want = PolicyInfo {
            dns_name: Some("api.local".into()),
            ..named(info([0, 0, 0, 0], 443), Tls, Some("example.org"))
        };
        assert_eq!(*lock(&asked), [want]);
    }
}
