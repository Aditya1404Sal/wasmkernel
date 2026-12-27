// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The direct backend (Node's js/node/net.ts): the guest's TCP and UDP through the host's own
//! sockets, and its DNS through the host's resolver on a small thread pool.
//!
//! Reads keep the pause contract of `Backend`: one read of at most 64 KiB per connection per
//! loop turn, in `woken`, so at most one `Data` of a connection waits in the sink when the
//! stack pauses it.

use std::collections::{BTreeSet, HashMap, VecDeque};
use std::ffi::{CStr, CString};
use std::io::{self, ErrorKind, Read, Write};
use std::net::{Ipv4Addr, Shutdown, SocketAddr, SocketAddrV4};
use std::sync::atomic::{
    AtomicBool,
    Ordering::{Acquire, Release},
};
use std::sync::{Arc, Mutex, OnceLock, PoisonError, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use mio::net::{TcpStream, UdpSocket};
use mio::{Interest, Registry, Token};

use crate::netloop::{EventSink, LoopBackend, lock};
use crate::netpolicy::{Kind, Policy};
use crate::netstack::{
    Backend, ConnId, Event, FlowId, KEEP_CAPACITY, LookupError, NetError, QueryId,
};

/// The most one read takes; a read that fills it may leave more for the next turn. A flow's
/// datagrams are read up to it per turn too.
const READ_MAX: usize = 64 * 1024;
/// What a datagram counts toward a turn's `READ_MAX` beyond its bytes, so that empty ones add up.
const DATAGRAM_COST: usize = 64;
/// Datagrams a flow keeps while its socket cannot send (Node keeps 64), and their bytes, since 64
/// datagrams alone could be 4 MiB.
pub(crate) const UDP_QUEUE: usize = 64;
pub(crate) const UDP_QUEUE_BYTES: usize = 256 * 1024;

/// A resolver of names to IPv4 addresses: `getaddrinfo_v4` unless the embedder set one.
pub type Resolve = fn(&str) -> Result<Vec<Ipv4Addr>, LookupError>;

/// The resolver that `set_resolver` set, once for the process.
static RESOLVER: OnceLock<Resolve> = OnceLock::new();

/// Makes `f` the resolver of the direct backend's lookups in this process, for the machines
/// started after it; the host's `getaddrinfo` otherwise. The first call wins: a second gets
/// its `f` back.
pub fn set_resolver(f: Resolve) -> Result<(), Resolve> {
    set_in(&RESOLVER, f)
}

fn set_in(cell: &OnceLock<Resolve>, f: Resolve) -> Result<(), Resolve> {
    cell.set(f)
}

fn resolver_in(cell: &OnceLock<Resolve>) -> Resolve {
    cell.get().copied().unwrap_or(getaddrinfo_v4)
}

#[derive(Clone)]
pub(crate) struct DirectConfig {
    /// A connect not done by then is closed with `connect timeout` (Node's 20 s).
    pub connect_timeout: Duration,
    pub resolve: Resolve,
    /// Lookups that run at once; more wait for a free thread.
    pub dns_threads: usize,
    /// What a connect by name (a literal too) or a verdict's UDP address may reach; the stack's.
    pub policy: Policy,
}

impl Default for DirectConfig {
    fn default() -> Self {
        DirectConfig {
            connect_timeout: Duration::from_secs(20),
            resolve: resolver_in(&RESOLVER),
            dns_threads: 4,
            policy: Policy::open(),
        }
    }
}

/// The IPv4 addresses of `name` from the host's resolver: `getaddrinfo` with `AF_INET`,
/// `SOCK_STREAM` and no flags, as Node's `dns.lookup(name, {family: 4, all: true})`.
pub(crate) fn getaddrinfo_v4(name: &str) -> Result<Vec<Ipv4Addr>, LookupError> {
    let Ok(name) = CString::new(name) else {
        return Err(LookupError::NotFound);
    };
    // SAFETY: addrinfo is plain data; all zeros are empty hints.
    let mut hints: libc::addrinfo = unsafe { std::mem::zeroed() };
    hints.ai_family = libc::AF_INET;
    hints.ai_socktype = libc::SOCK_STREAM;
    let mut list: *mut libc::addrinfo = std::ptr::null_mut();
    // SAFETY: a NUL-terminated name, no service, valid hints and a place for the list.
    let code = unsafe { libc::getaddrinfo(name.as_ptr(), std::ptr::null(), &hints, &mut list) };
    if code != 0 {
        return Err(lookup_error(code));
    }
    let mut addrs = Vec::new();
    let mut p = list;
    while !p.is_null() {
        // SAFETY: `p` is a node of the list getaddrinfo returned, not freed yet.
        let ai = unsafe { &*p };
        let size = std::mem::size_of::<libc::sockaddr_in>();
        if ai.ai_family == libc::AF_INET && !ai.ai_addr.is_null() && ai.ai_addrlen as usize >= size
        {
            // SAFETY: an AF_INET address of at least sockaddr_in's size; read unaligned.
            let sin = unsafe { std::ptr::read_unaligned(ai.ai_addr.cast::<libc::sockaddr_in>()) };
            addrs.push(Ipv4Addr::from(u32::from_be(sin.sin_addr.s_addr)));
        }
        p = ai.ai_next;
    }
    // SAFETY: the list of the call above, freed once.
    unsafe { libc::freeaddrinfo(list) };
    Ok(addrs)
}

/// NXDOMAIN for a name that is not there, as Node's `ENOTFOUND`; SERVFAIL with the resolver's
/// text for every other error.
pub(crate) fn lookup_error(code: i32) -> LookupError {
    #[cfg(any(target_os = "linux", target_os = "android", target_vendor = "apple"))]
    if code == libc::EAI_NODATA {
        return LookupError::NotFound;
    }
    if code == libc::EAI_NONAME {
        return LookupError::NotFound;
    }
    // SAFETY: gai_strerror returns a static NUL-terminated string for any code.
    let text = unsafe { libc::gai_strerror(code) };
    if text.is_null() {
        return LookupError::Failed(format!("getaddrinfo error {code}"));
    }
    // SAFETY: non-null, as above.
    let text = unsafe { CStr::from_ptr(text) };
    LookupError::Failed(text.to_string_lossy().into_owned())
}

fn net_error(e: &io::Error) -> NetError {
    NetError {
        refused: e.kind() == ErrorKind::ConnectionRefused,
        text: e.to_string(),
    }
}

/// Connections take even tokens and flows odd ones; ids are never reused, so neither are
/// tokens, and token 0 stays the loop's waker.
fn conn_token(id: ConnId) -> Token {
    Token((id.0 as usize) << 1)
}

fn flow_token(id: FlowId) -> Token {
    Token((id.0 as usize) << 1 | 1)
}

struct Conn {
    sock: TcpStream,
    /// The connect's deadline, until it is done.
    connecting: Option<Instant>,
    paused: bool,
    /// An event said the remote ended or failed: read on, past short reads, to the end.
    read_closed: bool,
    /// The remote's end was read.
    read_done: bool,
    /// Written, not yet sent.
    out: VecDeque<u8>,
    /// `out` held bytes after a call: `Drained` when it empties.
    held: bool,
    /// `end` came: the write side shuts once `out` is empty.
    ending: bool,
    write_done: bool,
}

struct Flow {
    sock: UdpSocket,
    queue: VecDeque<Vec<u8>>,
    queued: usize,
}

/// A connect by name while the name resolves; what the stack asks meanwhile applies once the
/// socket is made.
struct Resolving {
    name: String,
    port: u16,
    /// The connect's deadline, which covers the lookup (Node's).
    deadline: Instant,
    paused: bool,
    out: VecDeque<u8>,
    ending: bool,
}

type Answer = Result<Vec<Ipv4Addr>, LookupError>;

/// What a lookup thread resolves: a guest's query, answered as `Lookup`, or a connect's name,
/// answered in `DirectBackend::resolved` for the next turn.
enum Job {
    Lookup(QueryId, String),
    Connect(ConnId, String),
}

/// The lookup threads' queue. Dropping it lets every thread go; one in a call leaves when the
/// call returns, without an answer and without being joined.
struct Pool {
    jobs: mpsc::Sender<Job>,
    closed: Arc<AtomicBool>,
}

impl Drop for Pool {
    fn drop(&mut self) {
        self.closed.store(true, Release);
    }
}

pub(crate) struct DirectBackend {
    registry: Registry,
    sink: EventSink,
    cfg: DirectConfig,
    conns: HashMap<ConnId, Conn>,
    flows: HashMap<FlowId, Flow>,
    /// Connects in progress, earliest deadline first.
    deadlines: BTreeSet<(Instant, ConnId)>,
    /// Connections to read on the next turn: marked readable and not paused.
    to_read: BTreeSet<ConnId>,
    /// Flows to read on the next turn: marked readable, or the last turn's reads ran out.
    flows_to_read: BTreeSet<FlowId>,
    /// Connects by name whose name is being resolved; their deadlines are in `deadlines`.
    resolving: HashMap<ConnId, Resolving>,
    /// The names of connects the lookup threads resolved, for `woken`.
    resolved: Arc<Mutex<Vec<(ConnId, Answer)>>>,
    pool: Option<Pool>,
    buf: Vec<u8>,
}

impl DirectBackend {
    pub(crate) fn new(registry: Registry, sink: EventSink, cfg: DirectConfig) -> DirectBackend {
        DirectBackend {
            registry,
            sink,
            cfg,
            conns: HashMap::new(),
            flows: HashMap::new(),
            deadlines: BTreeSet::new(),
            to_read: BTreeSet::new(),
            flows_to_read: BTreeSet::new(),
            resolving: HashMap::new(),
            resolved: Arc::default(),
            pool: None,
            buf: vec![0; READ_MAX],
        }
    }

    /// A new connect's deadline.
    fn deadline(&self) -> Instant {
        // Held to 136 years, so the sum cannot overflow.
        Instant::now() + self.cfg.connect_timeout.min(Duration::from_secs(1 << 32))
    }

    /// Starts the connect's socket; it is done once writable, or closed at `deadline`.
    fn open(&mut self, id: ConnId, to: SocketAddrV4, deadline: Instant) {
        let both = Interest::READABLE | Interest::WRITABLE;
        let sock = TcpStream::connect(SocketAddr::V4(to)).and_then(|mut s| {
            self.registry.register(&mut s, conn_token(id), both)?;
            Ok(s)
        });
        let sock = match sock {
            Ok(s) => s,
            Err(e) => return self.sink.push(Event::Closed(id, Some(net_error(&e)))),
        };
        self.deadlines.insert((deadline, id));
        let c = Conn {
            sock,
            connecting: Some(deadline),
            paused: false,
            read_closed: false,
            read_done: false,
            out: VecDeque::new(),
            held: false,
            ending: false,
            write_done: false,
        };
        self.conns.insert(id, c);
    }

    /// A connect's name resolved: its socket goes to the first address the policy allows.
    fn connect_resolved(&mut self, id: ConnId, answer: Answer) {
        // None: destroyed, or timed out, meanwhile.
        let Some(r) = self.resolving.remove(&id) else {
            return;
        };
        self.deadlines.remove(&(r.deadline, id));
        if r.deadline <= Instant::now() {
            return self.sink.push(Event::Closed(id, Some(connect_timeout())));
        }
        let to = match pick(&self.cfg.policy, &r.name, r.port, answer) {
            Ok(a) => SocketAddrV4::new(a, r.port),
            Err(e) => return self.sink.push(Event::Closed(id, Some(e))),
        };
        self.open(id, to, r.deadline);
        if let Some(c) = self.conns.get_mut(&id) {
            (c.paused, c.out, c.ending) = (r.paused, r.out, r.ending);
        }
    }

    fn send_job(&mut self, job: Job) -> io::Result<()> {
        self.pool()?
            .jobs
            .send(job)
            .map_err(|_| io::Error::other("the lookup threads are gone"))
    }

    /// Forgets the connection and deregisters its socket; false when there was none.
    fn drop_conn(&mut self, id: ConnId) -> bool {
        if let Some(r) = self.resolving.remove(&id) {
            self.deadlines.remove(&(r.deadline, id));
            return true;
        }
        let Some(mut c) = self.conns.remove(&id) else {
            return false;
        };
        let _ = self.registry.deregister(&mut c.sock);
        if let Some(at) = c.connecting {
            self.deadlines.remove(&(at, id));
        }
        self.to_read.remove(&id);
        true
    }

    /// The connection's last event.
    fn close_conn(&mut self, id: ConnId, err: Option<NetError>) {
        if self.drop_conn(id) {
            self.sink.push(Event::Closed(id, err));
        }
    }

    fn close_flow(&mut self, id: FlowId, err: NetError) {
        self.flows_to_read.remove(&id);
        if let Some(mut fl) = self.flows.remove(&id) {
            let _ = self.registry.deregister(&mut fl.sock);
            self.sink.push(Event::FlowClosed(id, Some(err)));
        }
    }

    fn conn_ready(&mut self, id: ConnId, ev: &mio::event::Event) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        let mut connected = false;
        if let Some(at) = c.connecting {
            match connect_done(&c.sock) {
                Ok(false) => return,
                Ok(true) => {
                    c.connecting = None;
                    // Nagle off, as Node's noDelay; a failure leaves it on.
                    let _ = c.sock.set_nodelay(true);
                    self.deadlines.remove(&(at, id));
                    self.sink.push(Event::Connected(id));
                    connected = true;
                }
                Err(e) => return self.close_conn(id, Some(net_error(&e))),
            }
        }
        let error = ev.is_error();
        c.read_closed |= ev.is_read_closed() || error;
        // Data, even its end, may have come before the connect was seen.
        if (connected || ev.is_readable() || c.read_closed) && !c.paused && !c.read_done {
            self.to_read.insert(id);
        }
        if connected || ev.is_writable() || ev.is_write_closed() || error {
            self.flush(id);
        }
    }

    /// One read of up to 64 KiB. A full one may leave more, and after the remote's end no edge
    /// comes for it, so the next turn reads again.
    fn read_once(&mut self, id: ConnId) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if c.paused || c.read_done || c.connecting.is_some() {
            return;
        }
        match c.sock.read(&mut self.buf) {
            Ok(0) => {
                c.read_done = true;
                let both = c.write_done;
                self.sink.push(Event::End(id));
                if both {
                    self.close_conn(id, None);
                }
            }
            Ok(n) => {
                if n == self.buf.len() || c.read_closed {
                    self.to_read.insert(id);
                }
                self.sink.push(Event::Data(id, self.buf[..n].to_vec()));
            }
            Err(e) if e.kind() == ErrorKind::WouldBlock => {}
            Err(e) if e.kind() == ErrorKind::Interrupted => {
                self.to_read.insert(id);
            }
            Err(e) => self.close_conn(id, Some(net_error(&e))),
        }
    }

    /// Writes `out` until it is empty or the socket is full. Empty after holding bytes:
    /// `Drained`; then an `end` shuts the write side, and with the read side done it closes.
    fn flush(&mut self, id: ConnId) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if c.connecting.is_some() || c.write_done {
            return;
        }
        while !c.out.is_empty() {
            let (head, _) = c.out.as_slices();
            match c.sock.write(head) {
                Ok(0) => {
                    let e = io::Error::from(ErrorKind::WriteZero);
                    return self.close_conn(id, Some(net_error(&e)));
                }
                Ok(n) => {
                    c.out.drain(..n);
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => break,
                Err(e) if e.kind() == ErrorKind::Interrupted => {}
                Err(e) => return self.close_conn(id, Some(net_error(&e))),
            }
        }
        if !c.out.is_empty() {
            c.held = true;
            return;
        }
        if c.out.capacity() > KEEP_CAPACITY {
            c.out = VecDeque::new();
        }
        if std::mem::take(&mut c.held) {
            self.sink.push(Event::Drained(id));
        }
        if !c.ending {
            return;
        }
        if let Err(e) = c.sock.shutdown(Shutdown::Write) {
            return self.close_conn(id, Some(net_error(&e)));
        }
        c.write_done = true;
        if c.read_done {
            self.close_conn(id, None);
        }
    }

    fn open_flow(&self, id: FlowId, to: SocketAddrV4) -> io::Result<Flow> {
        // macOS refuses a connect to port 0, Linux would send to it: refused on both.
        if to.port() == 0 {
            return Err(io::Error::from_raw_os_error(libc::EADDRNOTAVAIL));
        }
        let mut sock = UdpSocket::bind(SocketAddr::from((Ipv4Addr::UNSPECIFIED, 0)))?;
        sock.connect(SocketAddr::V4(to))?;
        let both = Interest::READABLE | Interest::WRITABLE;
        self.registry.register(&mut sock, flow_token(id), both)?;
        Ok(Flow {
            sock,
            queue: VecDeque::new(),
            queued: 0,
        })
    }

    fn flow_ready(&mut self, id: FlowId, ev: &mio::event::Event) {
        if ev.is_writable() || ev.is_error() {
            self.flow_flush(id);
        }
        if (ev.is_readable() || ev.is_error()) && self.flows.contains_key(&id) {
            self.flows_to_read.insert(id);
        }
    }

    /// The datagrams that wait, each a `Datagram`, up to `READ_MAX` a turn; the next turn reads
    /// on, since no edge comes for what is left.
    fn flow_read(&mut self, id: FlowId) {
        let mut taken = 0;
        while taken < READ_MAX {
            let Some(fl) = self.flows.get_mut(&id) else {
                return;
            };
            match fl.sock.recv(&mut self.buf) {
                Ok(n) => {
                    taken += n + DATAGRAM_COST;
                    self.sink.push(Event::Datagram(id, self.buf[..n].to_vec()));
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => return,
                Err(e) if e.kind() == ErrorKind::Interrupted => {}
                Err(e) => return self.close_flow(id, net_error(&e)),
            }
        }
        self.flows_to_read.insert(id);
    }

    /// Sends what the flow queued while its socket was full.
    fn flow_flush(&mut self, id: FlowId) {
        let Some(fl) = self.flows.get_mut(&id) else {
            return;
        };
        while let Some(d) = fl.queue.front() {
            match send(&fl.sock, d) {
                Ok(true) => {
                    fl.queued -= d.len();
                    fl.queue.pop_front();
                }
                Ok(false) => return,
                Err(e) => return self.close_flow(id, net_error(&e)),
            }
        }
    }

    /// The lookup threads, started at the first lookup.
    fn pool(&mut self) -> io::Result<&Pool> {
        if self.pool.is_none() {
            self.pool = Some(start_pool(&self.cfg, &self.sink, &self.resolved)?);
        }
        self.pool
            .as_ref()
            .ok_or_else(|| io::Error::other("no lookup threads"))
    }
}

/// Whether a connect is done: its error, or true once the socket has a peer.
pub(crate) fn connect_done(s: &TcpStream) -> io::Result<bool> {
    if let Some(e) = s.take_error()? {
        return Err(e);
    }
    match s.peer_addr() {
        Ok(_) => Ok(true),
        Err(e) if e.kind() == ErrorKind::NotConnected => Ok(false),
        Err(e) if e.raw_os_error() == Some(libc::EINPROGRESS) => Ok(false),
        Err(e) => Err(e),
    }
}

/// One datagram, sent or dropped; false when the socket is full.
fn send(s: &UdpSocket, d: &[u8]) -> io::Result<bool> {
    loop {
        match s.send(d) {
            Ok(_) => return Ok(true),
            Err(e) => {
                if let Some(r) = send_failed(e) {
                    return r;
                }
            }
        }
    }
}

/// What a failed send means: false when the socket is full, an error that ends the flow, or
/// None to try again at once. ENOBUFS drops the datagram, as a full link would, and keeps the
/// flow and its port.
fn send_failed(e: io::Error) -> Option<io::Result<bool>> {
    if e.raw_os_error() == Some(libc::ENOBUFS) {
        return Some(Ok(true));
    }
    match e.kind() {
        ErrorKind::WouldBlock => Some(Ok(false)),
        ErrorKind::Interrupted => None,
        _ => Some(Err(e)),
    }
}

/// The first address of `answer` that `policy` lets a connect by name reach; Node's text when the
/// name is not there, the resolver's for another failure.
fn pick(policy: &Policy, name: &str, port: u16, answer: Answer) -> Result<Ipv4Addr, NetError> {
    let addrs = match answer {
        Ok(addrs) => addrs,
        Err(LookupError::NotFound) => Vec::new(),
        Err(LookupError::Failed(text)) => {
            return Err(NetError {
                refused: false,
                text,
            });
        }
    };
    let Some(&first) = addrs.first() else {
        return Err(NetError {
            refused: false,
            text: format!("getaddrinfo ENOTFOUND {name}"),
        });
    };
    let reachable = |a: &Ipv4Addr| policy.reaches(*a, port, Kind::Tcp);
    addrs
        .into_iter()
        .find(reachable)
        .ok_or_else(|| denied(name, first))
}

fn denied(name: &str, a: Ipv4Addr) -> NetError {
    NetError {
        refused: true,
        text: format!("{name}: {a} denied by the network policy"),
    }
}

fn connect_timeout() -> NetError {
    NetError {
        refused: false,
        text: "connect timeout".into(),
    }
}

fn start_pool(
    cfg: &DirectConfig,
    sink: &EventSink,
    resolved: &Arc<Mutex<Vec<(ConnId, Answer)>>>,
) -> io::Result<Pool> {
    let (jobs, queue) = mpsc::channel::<Job>();
    let queue = Arc::new(Mutex::new(queue));
    let closed = Arc::new(AtomicBool::new(false));
    let (mut started, mut failed) = (0, None);
    for _ in 0..cfg.dns_threads.max(1) {
        let (queue, closed, sink) = (queue.clone(), closed.clone(), sink.clone());
        let resolved = resolved.clone();
        let resolve = cfg.resolve;
        let spawned = thread::Builder::new()
            .name("net-dns".into())
            .spawn(move || resolver(&queue, &closed, &sink, &resolved, resolve));
        match spawned {
            Ok(_) => started += 1,
            Err(e) => failed = Some(e),
        }
    }
    if started == 0 {
        return Err(failed.unwrap_or_else(|| io::Error::other("no lookup thread")));
    }
    Ok(Pool { jobs, closed })
}

/// A lookup thread: one name at a time, until the pool closes.
fn resolver(
    queue: &Mutex<mpsc::Receiver<Job>>,
    closed: &AtomicBool,
    sink: &EventSink,
    resolved: &Mutex<Vec<(ConnId, Answer)>>,
    resolve: Resolve,
) {
    loop {
        let job = queue.lock().unwrap_or_else(PoisonError::into_inner).recv();
        let Ok(job) = job else {
            return;
        };
        if closed.load(Acquire) {
            return;
        }
        let (Job::Lookup(_, name) | Job::Connect(_, name)) = &job;
        let answer = resolve(name);
        if closed.load(Acquire) {
            return;
        }
        match job {
            Job::Lookup(id, _) => sink.push(Event::Lookup(id, answer)),
            Job::Connect(id, _) => {
                lock(resolved).push((id, answer));
                sink.wake();
            }
        }
    }
}

impl Backend for DirectBackend {
    fn connect(&mut self, id: ConnId, to: SocketAddrV4) {
        let deadline = self.deadline();
        self.open(id, to, deadline);
    }

    /// A name resolves on the lookup threads (Node's `net.connect({host})`), then connects. A
    /// literal is a one-address answer: the policy applies to it too.
    fn connect_host(&mut self, id: ConnId, host: &str, port: u16) {
        if let Ok(a) = host.parse::<Ipv4Addr>() {
            return match pick(&self.cfg.policy, host, port, Ok(vec![a])) {
                Ok(a) => self.connect(id, SocketAddrV4::new(a, port)),
                Err(e) => self.sink.push(Event::Closed(id, Some(e))),
            };
        }
        if let Err(e) = self.send_job(Job::Connect(id, host.to_string())) {
            let (refused, text) = (false, e.to_string());
            return self.fail_connect(id, NetError { refused, text });
        }
        let deadline = self.deadline();
        self.deadlines.insert((deadline, id));
        let r = Resolving {
            name: host.to_string(),
            port,
            deadline,
            paused: false,
            out: VecDeque::new(),
            ending: false,
        };
        self.resolving.insert(id, r);
    }

    fn write(&mut self, id: ConnId, data: &[u8]) {
        if let Some(r) = self.resolving.get_mut(&id) {
            if !r.ending {
                r.out.extend(data);
            }
            return;
        }
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if c.ending || data.is_empty() {
            return;
        }
        c.out.extend(data);
        self.flush(id);
    }

    fn end(&mut self, id: ConnId) {
        if let Some(r) = self.resolving.get_mut(&id) {
            r.ending = true;
            return;
        }
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        c.ending = true;
        self.flush(id);
    }

    fn destroy(&mut self, id: ConnId) {
        self.drop_conn(id);
    }

    fn pause(&mut self, id: ConnId) {
        if let Some(c) = self.conns.get_mut(&id) {
            c.paused = true;
        }
        if let Some(r) = self.resolving.get_mut(&id) {
            r.paused = true;
        }
        self.to_read.remove(&id);
    }

    fn resume(&mut self, id: ConnId) {
        if let Some(r) = self.resolving.get_mut(&id) {
            r.paused = false;
        }
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        // Edges may have come while paused: read on the next turn.
        if std::mem::replace(&mut c.paused, false) && c.connecting.is_none() && !c.read_done {
            self.to_read.insert(id);
        }
    }

    fn buffered(&self, id: ConnId) -> usize {
        match self.resolving.get(&id) {
            Some(r) => r.out.len(),
            None => self.conns.get(&id).map_or(0, |c| c.out.len()),
        }
    }

    fn has_udp(&self) -> bool {
        true
    }

    /// The stack checked the guest's address; a policy verdict's address is checked here.
    fn udp_open(&mut self, id: FlowId, to: SocketAddrV4) {
        let a = *to.ip();
        if !self.cfg.policy.reaches(a, to.port(), Kind::Udp) {
            let err = denied(&a.to_string(), a);
            return self.sink.push(Event::FlowClosed(id, Some(err)));
        }
        match self.open_flow(id, to) {
            Ok(fl) => {
                self.flows.insert(id, fl);
            }
            Err(e) => {
                let text = e.to_string();
                let err = NetError {
                    refused: false,
                    text,
                };
                self.sink.push(Event::FlowClosed(id, Some(err)));
            }
        }
    }

    fn udp_send(&mut self, id: FlowId, data: &[u8]) {
        let Some(fl) = self.flows.get_mut(&id) else {
            return;
        };
        if fl.queue.is_empty() {
            match send(&fl.sock, data) {
                Ok(true) => return,
                Ok(false) => {}
                Err(e) => return self.close_flow(id, net_error(&e)),
            }
        }
        if fl.queue.len() < UDP_QUEUE && fl.queued + data.len() <= UDP_QUEUE_BYTES {
            fl.queued += data.len();
            fl.queue.push_back(data.to_vec());
        }
    }

    fn udp_close(&mut self, id: FlowId) {
        self.flows_to_read.remove(&id);
        if let Some(mut fl) = self.flows.remove(&id) {
            let _ = self.registry.deregister(&mut fl.sock);
        }
    }

    fn lookup(&mut self, id: QueryId, name: &str) {
        if let Err(e) = self.send_job(Job::Lookup(id, name.to_string())) {
            let failed = LookupError::Failed(e.to_string());
            self.sink.push(Event::Lookup(id, Err(failed)));
        }
    }

    fn fail_connect(&mut self, id: ConnId, err: NetError) {
        self.sink.push(Event::Closed(id, Some(err)));
    }

    fn close_all(&mut self) {
        for (_, mut c) in self.conns.drain() {
            let _ = self.registry.deregister(&mut c.sock);
        }
        for (_, mut fl) in self.flows.drain() {
            let _ = self.registry.deregister(&mut fl.sock);
        }
        self.deadlines.clear();
        self.to_read.clear();
        self.flows_to_read.clear();
        self.resolving.clear();
        lock(&self.resolved).clear();
        self.pool = None;
    }
}

impl LoopBackend for DirectBackend {
    fn ready(&mut self, ev: &mio::event::Event) {
        let t = ev.token().0;
        if t & 1 == 0 {
            self.conn_ready(ConnId((t >> 1) as u64), ev);
        } else {
            self.flow_ready(FlowId((t >> 1) as u64), ev);
        }
    }

    fn woken(&mut self) {
        let resolved = std::mem::take(&mut *lock(&self.resolved));
        for (id, answer) in resolved {
            self.connect_resolved(id, answer);
        }
        for id in std::mem::take(&mut self.to_read) {
            self.read_once(id);
        }
        for id in std::mem::take(&mut self.flows_to_read) {
            self.flow_read(id);
        }
    }

    fn next_deadline(&self) -> Option<Instant> {
        if !self.to_read.is_empty() || !self.flows_to_read.is_empty() {
            return Some(Instant::now());
        }
        self.deadlines.first().map(|&(at, _)| at)
    }

    fn tick(&mut self, now: Instant) {
        while let Some(&(at, id)) = self.deadlines.first() {
            if at > now {
                break;
            }
            self.deadlines.remove(&(at, id));
            self.close_conn(id, Some(connect_timeout()));
        }
    }

    #[cfg(test)]
    fn sockets(&self) -> usize {
        self.conns.len() + self.flows.len()
    }
}

#[cfg(test)]
mod tests {
    use std::ffi::CStr;
    use std::io::{Read, Write};
    use std::net::{Shutdown, TcpListener, UdpSocket};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex, mpsc};
    use std::thread;

    use super::*;
    use crate::console::Control;
    use crate::disk::Log;
    use crate::net::{Net, NetBackendKind};
    use crate::netloop::{self, Loop};
    use crate::netpolicy::Policy;
    use crate::netstack::{DEFAULT_MAC, DNS, Event, GATEWAY, NetError, RCVBUF, StackConfig};
    use crate::nettest::{
        BackendHarness, Guest, LoopHarness, MSS_WS, UdpEcho, dns_query, refused_tcp_port,
        refused_udp_port, tcp_win, udp,
    };

    const SYN: u8 = 2;
    const RST: u8 = 4;
    const ACK: u8 = 16;
    const MSS: [u8; 4] = [2, 4, 0x05, 0xb4];

    /// The CLI's policy: 10.0.2.2 is the host's 127.0.0.1.
    fn policy() -> Policy {
        Net::cli(NetBackendKind::Direct, None).policy
    }

    fn direct() -> LoopHarness {
        LoopHarness::start(NetBackendKind::Direct, policy())
    }

    fn direct_with(cfg: DirectConfig) -> LoopHarness {
        LoopHarness::with_backend(policy(), move |registry, sink, _| {
            Ok(Box::new(DirectBackend::new(registry, sink, cfg)))
        })
    }

    /// Accepts one connection on 127.0.0.1 and hands it to `serve` on a thread of its own.
    fn server(serve: impl FnOnce(std::net::TcpStream) + Send + 'static) -> u16 {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = l.local_addr().unwrap().port();
        thread::spawn(move || {
            if let Ok((c, _)) = l.accept() {
                serve(c);
            }
        });
        port
    }

    #[test]
    fn udp_echo_via_the_gateway_and_a_refused_port() {
        let echo = UdpEcho::new();
        let mut h = direct();
        let big: Vec<u8> = (0..4000).map(|i| (i & 255) as u8).collect();
        h.send(udp(5353, GATEWAY, echo.port, b"hello"));
        h.send(udp(5353, GATEWAY, echo.port, &big));
        let got = h.until(|f| f.len() >= 2, Duration::from_secs(3));
        assert_eq!(got.len(), 2, "{got:?}");
        assert_eq!(got[0].payload, b"hello");
        assert_eq!(
            got[1].payload, big,
            "more than an MTU: one frame to the guest"
        );
        for r in &got {
            let from = (r.src, r.sport, r.dport);
            assert_eq!(from, (Some(GATEWAY), Some(echo.port), Some(5353)));
        }

        // The host reports the refusal once a datagram has drawn the ICMP error.
        let (dead, _held) = refused_udp_port();
        let mut seen = Vec::new();
        for _ in 0..20 {
            h.send(udp(5354, GATEWAY, dead, &[1]));
            seen.extend(h.run_for(Duration::from_millis(25)));
            if seen.iter().any(|r| r.icmp_type == Some(3)) {
                break;
            }
        }
        let u = seen.iter().find(|r| r.icmp_type == Some(3));
        let u = u.expect("ICMP port unreachable");
        assert_eq!(u.f[35], 3, "port unreachable");
        assert_eq!(u.src, Some(GATEWAY));

        // Port 0: the flow closes with the error, no ICMP.
        h.send(udp(5355, GATEWAY, 0, &[1]));
        let got = h.run_for(Duration::from_millis(200));
        assert!(got.iter().all(|r| r.icmp_type.is_none()), "{got:?}");
        let lines = h.lines();
        let port0: Vec<_> = lines
            .iter()
            .filter(|l| l.starts_with("[net] udp 10.0.2.2:0: "))
            .collect();
        assert_eq!(port0.len(), 1, "{lines:?}");
    }

    #[test]
    fn a_refused_port_is_a_reset() {
        let (port, _held) = refused_tcp_port();
        let mut h = direct();
        h.send(tcp_win(40000, GATEWAY, port, 100, 0, SYN, &[], &[], 65535));
        let got = h.until(|f| !f.is_empty(), Duration::from_secs(3));
        assert_eq!((got[0].flags, got[0].ack), (Some(RST | ACK), Some(101)));
        let lines = h.lines();
        assert_eq!(lines.len(), 1, "{lines:?}");
        let prefix = format!("[net] tcp connect 10.0.2.2:{port}: ");
        assert!(lines[0].starts_with(&prefix), "{lines:?}");
        assert!(lines[0].contains("Connection refused"), "{lines:?}");
    }

    /// An allowHalfOpen echo server: each byte back, and its end after the guest's.
    fn echo_server() -> u16 {
        server(|mut c| {
            let mut b = vec![0; 65536];
            loop {
                match c.read(&mut b) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if c.write_all(&b[..n]).is_err() {
                            return;
                        }
                    }
                }
            }
            let _ = c.shutdown(Shutdown::Write);
        })
    }

    #[test]
    fn tcp_echo_through_the_direct_backend() {
        let port = echo_server();
        let mut h = direct();
        let mut g = Guest::connect(&mut h, 40002, (GATEWAY, port), &MSS_WS);
        g.data = (0..300 * 1024).map(|i| ((i * 7) & 255) as u8).collect();
        g.fin = true;
        g.drive(&mut h, Duration::from_secs(10), |g| {
            g.got_fin && g.una == g.end()
        });
        assert_eq!(g.got.len(), g.data.len());
        assert!(g.got == g.data, "the data came back in order");
        let t = Instant::now();
        while h.lp.stack.tcp_count() > 0 {
            assert!(t.elapsed() < Duration::from_secs(3), "the connection stays");
            g.take(&mut h);
            h.lp.turn(Some(Duration::from_millis(10)));
        }
    }

    #[test]
    fn half_close_reaches_the_server_and_back() {
        let (tx, rx) = mpsc::channel();
        let port = server(move |mut c| {
            let mut got = Vec::new();
            let _ = c.read_to_end(&mut got);
            let _ = c.write_all(b"done");
            let _ = tx.send(got);
        });
        let mut h = direct();
        let mut g = Guest::connect(&mut h, 40003, (GATEWAY, port), &MSS_WS);
        g.data = b"hello".to_vec();
        g.fin = true;
        g.drive(&mut h, Duration::from_secs(5), |g| g.got_fin);
        let seen = rx.recv_timeout(Duration::from_secs(1)).unwrap();
        assert_eq!(seen, b"hello", "the server read to the guest's end");
        assert_eq!(g.got, b"done");
        assert_eq!(g.una, g.end(), "the guest's FIN was taken");
    }

    #[test]
    fn a_fast_server_reaches_the_guest_in_order() {
        // 8 MiB at once to a guest with a 16 KiB window: the stack pauses the read many times.
        let data: Vec<u8> = (0..8usize << 20)
            .map(|i| (i * 7 + (i >> 16)) as u8)
            .collect();
        let sent = data.clone();
        let port = server(move |mut c| {
            let _ = c.write_all(&sent);
        });
        let mut h = direct();
        let mut g = Guest::connect(&mut h, 40004, (GATEWAY, port), &MSS);
        g.win = 16384;
        h.send(g.segment(g.nxt, ACK, &[]));
        g.drive(&mut h, Duration::from_secs(60), |g| g.got_fin);
        assert_eq!(g.got.len(), data.len());
        assert!(g.got == data, "in order");
        let lines = h.lines();
        assert!(
            !lines.iter().any(|l| l.contains("ignored pause")),
            "{lines:?}"
        );
    }

    #[test]
    fn a_server_that_never_reads_holds_the_guest_at_the_window() {
        let (tx, rx) = mpsc::channel();
        let port = server(move |c| {
            let _ = tx.send(c);
        });
        let mut h = direct();
        let mut g = Guest::connect(&mut h, 40005, (GATEWAY, port), &MSS_WS);
        let _held = rx.recv_timeout(Duration::from_secs(3)).unwrap();
        g.data = vec![9; 4 << 20];
        // Blind: the whole rest from the last ACK, until the ACK has not moved for 1 s.
        let end = Instant::now() + Duration::from_secs(30);
        let mut last = (g.una, Instant::now());
        while last.1.elapsed() < Duration::from_secs(1) {
            let taken = g.una.wrapping_sub(g.base);
            assert!(Instant::now() < end, "the ACKs did not stop: {taken}");
            g.nxt = g.una;
            g.push(&h, true);
            for _ in 0..10 {
                h.lp.turn(Some(Duration::from_millis(10)));
                g.take(&mut h);
            }
            if g.una != last.0 {
                last = (g.una, Instant::now());
            }
        }
        let taken = g.una.wrapping_sub(g.base) as usize;
        let buffered = h.lp.backend.buffered(ConnId(1));
        eprintln!("[test] the host took {taken} bytes, {buffered} of them in the backend");
        assert!(taken < g.data.len(), "the host took all {taken} bytes");
        assert!(buffered > 0 && buffered <= RCVBUF, "{buffered}");
    }

    #[test]
    fn a_connect_past_its_timeout_is_closed() {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let to = SocketAddrV4::new(Ipv4Addr::LOCALHOST, l.local_addr().unwrap().port());
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, DirectConfig::default()));
        h.be.connect(ConnId(1), to);
        h.be.tick(Instant::now() + Duration::from_secs(21));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(1));
        let timeout = NetError {
            refused: false,
            text: "connect timeout".into(),
        };
        assert_eq!(got, [Event::Closed(ConnId(1), Some(timeout))]);
        assert_eq!(h.be.sockets(), 0);
        // Within the timeout the same listener answers.
        h.be.connect(ConnId(2), to);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(ConnId(2))]);
        assert_eq!(h.be.sockets(), 1);
    }

    #[test]
    fn data_and_the_end_at_the_connect_reach_the_stack() {
        // The server writes and closes at once: its data and end can come with the connect.
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let to = SocketAddrV4::new(Ipv4Addr::LOCALHOST, l.local_addr().unwrap().port());
        thread::spawn(move || {
            for c in l.incoming().take(20) {
                let _ = c.and_then(|mut c| c.write_all(b"banner"));
            }
        });
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, DirectConfig::default()));
        for i in 1..=20 {
            h.be.connect(ConnId(i), to);
            thread::sleep(Duration::from_millis(5));
        }
        let ended = |e: &[Event]| e.iter().filter(|e| matches!(e, Event::End(_))).count();
        let got = h.until(|e| ended(e) == 20, Duration::from_secs(5));
        for i in 1..=20 {
            let id = ConnId(i);
            let mine: Vec<&Event> = got.iter().filter(|e| conn_of(e) == Some(id)).collect();
            let want = [
                &Event::Connected(id),
                &Event::Data(id, b"banner".to_vec()),
                &Event::End(id),
            ];
            assert_eq!(mine, want);
        }
    }

    fn conn_of(e: &Event) -> Option<ConnId> {
        match e {
            Event::Connected(id) | Event::Data(id, _) | Event::End(id) => Some(*id),
            Event::Drained(id) | Event::Closed(id, _) => Some(*id),
            _ => None,
        }
    }

    #[test]
    fn a_write_buffer_that_empties_is_drained() {
        let (go, wait) = mpsc::channel::<()>();
        let (tx, rx) = mpsc::channel();
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let to = SocketAddrV4::new(Ipv4Addr::LOCALHOST, l.local_addr().unwrap().port());
        thread::spawn(move || {
            let (mut c, _) = l.accept().unwrap();
            let _ = wait.recv();
            let mut got = Vec::new();
            let _ = c.read_to_end(&mut got);
            let _ = tx.send(got.len());
        });
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, DirectConfig::default()));
        h.be.connect(ConnId(1), to);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(ConnId(1))]);
        h.be.write(ConnId(1), &vec![5; 8 << 20]);
        assert!(
            h.be.buffered(ConnId(1)) > 0,
            "the host's socket took it all"
        );
        go.send(()).unwrap();
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(10));
        assert_eq!(got, [Event::Drained(ConnId(1))]);
        assert_eq!(h.be.buffered(ConnId(1)), 0);
        // The end reaches the server; its close is the end of the read side, then the close.
        h.be.end(ConnId(1));
        assert_eq!(rx.recv_timeout(Duration::from_secs(5)), Ok(8 << 20));
        let got = h.until(|e| e.len() >= 2, Duration::from_secs(3));
        assert_eq!(got, [Event::End(ConnId(1)), Event::Closed(ConnId(1), None)]);
        assert_eq!(h.be.sockets(), 0);
    }

    #[test]
    fn connect_host_reaches_a_listener_by_name() {
        let port = echo_server();
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, DirectConfig::default()));
        h.be.connect_host(ConnId(1), "localhost", port);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(ConnId(1))]);
        h.be.write(ConnId(1), b"ping");
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Data(ConnId(1), b"ping".to_vec())]);
    }

    fn not_found(_: &str) -> Result<Vec<Ipv4Addr>, LookupError> {
        Err(LookupError::NotFound)
    }

    #[test]
    fn connect_host_to_a_missing_name_closes_with_nodes_text() {
        let cfg = DirectConfig {
            resolve: not_found,
            ..DirectConfig::default()
        };
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, cfg));
        h.be.connect_host(ConnId(1), "nope.test", 80);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        let text = "getaddrinfo ENOTFOUND nope.test".to_string();
        let failed = Some(NetError {
            refused: false,
            text,
        });
        assert_eq!(got, [Event::Closed(ConnId(1), failed)]);
        assert_eq!(h.be.sockets(), 0);
    }

    #[test]
    fn a_name_connects_only_to_an_address_the_policy_allows() {
        let cfg = DirectConfig {
            policy: Policy::closed(),
            ..DirectConfig::default()
        };
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, cfg));
        h.be.connect_host(ConnId(1), "localhost", 9);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        let text = "localhost: 127.0.0.1 denied by the network policy".to_string();
        let denied = Some(NetError {
            refused: true,
            text,
        });
        assert_eq!(got, [Event::Closed(ConnId(1), denied)]);
        assert_eq!(h.be.sockets(), 0);
    }

    #[test]
    fn a_literal_by_name_meets_the_policy_too() {
        let port = echo_server();
        let no_loopback = Policy {
            host_loopback: false,
            ..Policy::open()
        };
        let denied_range = Policy {
            host_loopback: true,
            ..Policy::closed()
        };
        for (id, policy) in [(1, Policy::closed()), (2, no_loopback), (3, denied_range)] {
            let cfg = DirectConfig {
                policy,
                ..DirectConfig::default()
            };
            let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, cfg));
            h.be.connect_host(ConnId(id), "127.0.0.1", port);
            let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
            let text = "127.0.0.1: 127.0.0.1 denied by the network policy".to_string();
            let denied = Some(NetError {
                refused: true,
                text,
            });
            assert_eq!(got, [Event::Closed(ConnId(id), denied)], "policy {id}");
            assert_eq!(h.be.sockets(), 0);
        }
        // The open policy, with the host's loopback, reaches it.
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, DirectConfig::default()));
        h.be.connect_host(ConnId(4), "127.0.0.1", port);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(ConnId(4))]);
    }

    #[test]
    fn a_flow_to_an_address_the_policy_denies_is_refused() {
        let echo = UdpEcho::new();
        let cfg = DirectConfig {
            policy: Policy::closed(),
            ..DirectConfig::default()
        };
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, cfg));
        let to = SocketAddrV4::new(Ipv4Addr::LOCALHOST, echo.port);
        h.be.udp_open(FlowId(1), to);
        h.be.udp_send(FlowId(1), b"x");
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        let denied = Some(NetError {
            refused: true,
            text: "127.0.0.1: 127.0.0.1 denied by the network policy".into(),
        });
        assert_eq!(got, [Event::FlowClosed(FlowId(1), denied)]);
        assert_eq!(h.be.sockets(), 0);
    }

    /// localhost after 300 ms.
    fn slow(_: &str) -> Result<Vec<Ipv4Addr>, LookupError> {
        thread::sleep(Duration::from_millis(300));
        Ok(vec![Ipv4Addr::LOCALHOST])
    }

    #[test]
    fn the_connect_timeout_covers_the_lookup_and_a_destroy_ends_it() {
        let cfg = DirectConfig {
            resolve: slow,
            connect_timeout: Duration::from_millis(100),
            ..DirectConfig::default()
        };
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, cfg));
        h.be.connect_host(ConnId(1), "slow.test", 9);
        h.be.connect_host(ConnId(2), "slow.test", 9);
        h.be.destroy(ConnId(2));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        let timeout = Some(NetError {
            refused: false,
            text: "connect timeout".into(),
        });
        assert_eq!(got, [Event::Closed(ConnId(1), timeout)]);
        // The answers come later and find nothing to connect.
        thread::sleep(Duration::from_millis(400));
        let end = Instant::now() + Duration::from_millis(100);
        let got = h.until(|_| Instant::now() > end, Duration::from_millis(200));
        assert!(got.is_empty(), "{got:?}");
        assert_eq!(h.be.sockets(), 0);
    }

    #[test]
    fn a_set_resolver_answers_once_set_and_a_second_set_is_refused() {
        let cell = OnceLock::new();
        let host = resolver_in(&cell)("localhost").unwrap();
        assert!(host.contains(&Ipv4Addr::LOCALHOST), "{host:?}");
        assert!(set_in(&cell, not_found).is_ok());
        assert_eq!(resolver_in(&cell)("localhost"), Err(LookupError::NotFound));
        assert!(set_in(&cell, getaddrinfo_v4).is_err());
        assert_eq!(resolver_in(&cell)("localhost"), Err(LookupError::NotFound));
    }

    #[test]
    fn lookups_of_localhost_and_the_error_mapping() {
        let a = getaddrinfo_v4("localhost").unwrap();
        assert!(a.contains(&Ipv4Addr::LOCALHOST), "{a:?}");
        assert_eq!(getaddrinfo_v4("a\0b"), Err(LookupError::NotFound));
        assert_eq!(lookup_error(libc::EAI_NONAME), LookupError::NotFound);
        #[cfg(any(target_os = "linux", target_vendor = "apple"))]
        assert_eq!(lookup_error(libc::EAI_NODATA), LookupError::NotFound);
        // SAFETY: gai_strerror returns a static NUL-terminated string for any code.
        let text = unsafe { CStr::from_ptr(libc::gai_strerror(libc::EAI_AGAIN)) };
        let text = text.to_string_lossy().into_owned();
        assert!(!text.is_empty());
        assert_eq!(lookup_error(libc::EAI_AGAIN), LookupError::Failed(text));

        // Through the loop: the guest's A query for localhost.
        let mut h = direct();
        h.send(udp(5353, DNS, 53, &dns_query("localhost", 1, 7)));
        let got = h.until(|f| !f.is_empty(), Duration::from_secs(5));
        let p = &got[0].payload;
        assert_eq!((p[0], p[1], p[3] & 15), (0, 7, 0), "{got:?}");
        assert_eq!(p[p.len() - 4..], [127, 0, 0, 1], "{got:?}");
    }

    #[test]
    fn a_full_interface_drops_the_datagram_and_keeps_the_flow() {
        let errno = |n| io::Error::from_raw_os_error(n);
        // ENOBUFS: the interface's queue is full, not the socket; no writable edge follows.
        assert!(matches!(send_failed(errno(libc::ENOBUFS)), Some(Ok(true))));
        assert!(matches!(send_failed(errno(libc::EAGAIN)), Some(Ok(false))));
        assert!(send_failed(errno(libc::EINTR)).is_none());
        let refused = send_failed(errno(libc::ECONNREFUSED));
        assert!(matches!(refused, Some(Err(e)) if e.kind() == ErrorKind::ConnectionRefused));
    }

    #[test]
    fn a_flooding_udp_peer_gets_64_kib_a_turn() {
        let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
        let to = SocketAddrV4::new(Ipv4Addr::LOCALHOST, peer.local_addr().unwrap().port());
        let mut h = BackendHarness::new(|r, s| DirectBackend::new(r, s, DirectConfig::default()));
        h.be.udp_open(FlowId(1), to);
        h.be.udp_send(FlowId(1), b"go");
        let (_, from) = peer.recv_from(&mut [0; 16]).unwrap();
        // More than a turn takes, all in the flow's socket before the turn.
        const N: usize = 70;
        const SIZE: usize = 1000;
        for i in 0..N {
            peer.send_to(&[i as u8; SIZE], from).unwrap();
        }
        thread::sleep(Duration::from_millis(50));
        let one = |e: &Event| match e {
            Event::Datagram(FlowId(1), d) if d.len() == SIZE => d[0],
            other => panic!("{other:?}"),
        };
        let first: Vec<u8> = h
            .until(|e| !e.is_empty(), Duration::from_secs(3))
            .iter()
            .map(one)
            .collect();
        let n = first.len() * SIZE;
        assert!(
            n <= READ_MAX + SIZE && first.len() < N,
            "{n} bytes in one turn"
        );
        let rest = h.until(|e| first.len() + e.len() == N, Duration::from_secs(3));
        let got: Vec<u8> = first.into_iter().chain(rest.iter().map(one)).collect();
        assert_eq!(got, (0..N).map(|i| i as u8).collect::<Vec<_>>());
    }

    static ENTERED: AtomicUsize = AtomicUsize::new(0);

    /// A resolver that does not answer in time.
    fn stuck(_: &str) -> Result<Vec<Ipv4Addr>, LookupError> {
        ENTERED.fetch_add(1, Ordering::SeqCst);
        thread::sleep(Duration::from_secs(10));
        Err(LookupError::NotFound)
    }

    fn wait_entered(n: usize) {
        let t = Instant::now();
        while ENTERED.load(Ordering::SeqCst) < n {
            let seen = ENTERED.load(Ordering::SeqCst);
            assert!(t.elapsed() < Duration::from_secs(2), "{seen} of {n}");
            thread::sleep(Duration::from_millis(5));
        }
    }

    #[test]
    fn a_stuck_lookup_holds_neither_the_loop_nor_the_stop() {
        let cfg = DirectConfig {
            resolve: stuck,
            ..DirectConfig::default()
        };
        let query = |id| udp(5353, DNS, 53, &dns_query("example.com", 1, id));
        let echo = UdpEcho::new();
        let mut h = direct_with(cfg.clone());
        for id in 1..=6 {
            h.send(query(id));
        }
        h.run_for(Duration::from_millis(10));
        wait_entered(4);
        let t = Instant::now();
        h.send(udp(5354, GATEWAY, echo.port, b"ping"));
        let echoed = |r: &crate::nettest::Parsed| r.sport == Some(echo.port);
        let got = h.until(|f| f.iter().any(echoed), Duration::from_secs(1));
        assert!(t.elapsed() < Duration::from_secs(1), "{:?}", t.elapsed());
        assert!(got.iter().all(|r| r.sport != Some(53)), "{got:?}");
        assert_eq!(h.lp.stack.lookup_count(), 6);

        // A running loop with six stuck lookups.
        let lines = Arc::new(Mutex::new(Vec::<String>::new()));
        let l = lines.clone();
        let log: Log = Arc::new(move |s: &str| l.lock().unwrap().push(s.to_string()));
        let stack = StackConfig {
            mac: DEFAULT_MAC,
            mtu: None,
            policy: policy(),
            seed: 1,
        };
        let (lp, shared) = Loop::with_backend(
            stack,
            Control::new(),
            move |registry, sink| Ok(Box::new(DirectBackend::new(registry, sink, cfg))),
            log,
        )
        .unwrap();
        let mut handle = netloop::start(lp).unwrap();
        for id in 1..=6 {
            shared.queue_tx(query(id));
        }
        wait_entered(8);
        handle.stop();
        // No "did not stop within 2 s" line: the thread ended.
        assert!(lines.lock().unwrap().is_empty(), "{lines:?}");
    }

    #[test]
    fn a_thousand_refused_connects_leave_nothing_behind() {
        let (port, _held) = refused_tcp_port();
        let mut h = direct();
        let mut resets = 0;
        for batch in 0..20u16 {
            for i in 0..50u16 {
                let sport = 20000 + batch * 50 + i;
                h.send(tcp_win(sport, GATEWAY, port, 100, 0, SYN, &[], &[], 65535));
            }
            let got = h.until(|f| f.len() >= 50, Duration::from_secs(10));
            let reset = |r: &crate::nettest::Parsed| r.flags == Some(RST | ACK);
            assert!(got.iter().all(reset), "{got:?}");
            resets += got.len();
        }
        assert_eq!(resets, 1000);
        assert_eq!(h.lp.backend.sockets(), 0);
        assert_eq!(h.lp.stack.tcp_count(), 0);
    }
}
