// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The Wisp backend (Node's js/core/net-wisp.ts): the guest's TCP connections and UDP flows as
//! streams of one Wisp v1 WebSocket that a thread of its own runs, and fake addresses for names,
//! which the server resolves.
//!
//! The pause contract of `Backend` holds: one DATA per stream per loop turn, a paused stream's
//! held until `resume`; the thread stops reading while 4 MiB wait, for every stream.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::io::{self, ErrorKind, Read, Write};
use std::net::{Ipv4Addr, Shutdown, SocketAddr, SocketAddrV4, TcpStream, ToSocketAddrs};
use std::ops::Bound::{Excluded, Unbounded};
use std::sync::atomic::{
    AtomicUsize,
    Ordering::{AcqRel, Acquire},
};
use std::sync::mpsc::{self, TryRecvError};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use mio::{Events, Interest, Poll, Token, Waker};
use rustls::pki_types::ServerName;
use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};
use tungstenite::http::Uri;
use tungstenite::protocol::WebSocketConfig;
use tungstenite::{Message, WebSocket};

use crate::disk::Log;
use crate::netdirect::{UDP_QUEUE, UDP_QUEUE_BYTES, connect_done};
use crate::netloop::{EventSink, LoopBackend, lock};
use crate::netstack::{Backend, ConnId, Event, FlowId, KEEP_CAPACITY, NetError, QueryId};

/// Packets: `[type u8][stream u32 LE][payload]`; CONNECT's is `[TCP | UDP][port u16 LE][host]`.
const CONNECT: u8 = 0x01;
const DATA: u8 = 0x02;
const CONTINUE: u8 = 0x03;
const CLOSE: u8 = 0x04;
const TCP: u8 = 0x01;
const UDP: u8 = 0x02;
/// A clean close.
const CLOSE_OK: u8 = 0x02;
/// Guest bytes in one DATA packet at most: queued writes are coalesced up to it.
const MAX_PACKET: usize = 64 * 1024;
/// Bytes the WebSocket thread has not written past which UDP is dropped, as in Node, and TCP data
/// waits, so that a slow link cannot fill the host's memory.
const UNSENT_MAX: usize = 1 << 20;
/// Bytes read and not yet passed on past which the WebSocket thread stops reading: the bound
/// against a server faster than the guest.
const WAITING_MAX: usize = 4 << 20;
/// Room above the most data (one DATA past `UNSENT_MAX`) that only CONNECTs use, so that new
/// streams open during an upload while a spray of them stays bounded.
const CONNECT_ROOM: usize = 64 * 1024;
/// The largest message the WebSocket takes, so that one message holds no more than the bound
/// on what waits.
const MAX_MESSAGE: usize = 4 << 20;
/// What a received message counts in `waiting` beyond its bytes, so that tiny ones add up too.
const MESSAGE_COST: usize = 64;
/// Messages the network thread takes from the WebSocket thread per loop turn.
const TURN_MESSAGES: usize = 64;
/// Fake addresses are 198.18.0.0 + n, n from 1 to 2^17 - 1 (net-wisp.ts:65).
const FAKE_BASE: u32 = 0xc612_0000;
const FAKE_SIZE: u32 = 1 << 17;
const UNAVAILABLE: &str = "wisp server unavailable";
const CONNECTION_CLOSED: &str = "wisp connection closed";
const NOT_TAKING: &str = "wisp: the server is not taking data";
/// The WebSocket thread's own Poll: its waker and its socket.
const WS_WAKE: Token = Token(0);
const WS_SOCK: Token = Token(1);

#[derive(Clone)]
pub(crate) struct WispConfig {
    /// After a failed attempt, new streams are closed at once for this long (Node's 5 s).
    pub retry: Duration,
    /// The connect, TLS, WebSocket handshake and first CONTINUE together (Node's 10 s).
    pub handshake_timeout: Duration,
}

impl Default for WispConfig {
    fn default() -> Self {
        WispConfig {
            retry: Duration::from_secs(5),
            handshake_timeout: Duration::from_secs(10),
        }
    }
}

/// A Wisp server's URL: `ws://` or `wss://`, or `http://` and `https://` for them as in Node's
/// WebSocket, in any case, with a host and a port up to 65535.
pub(crate) struct WispUrl {
    pub tls: bool,
    pub host: String,
    pub port: u16,
    /// The URL with its ws:// or wss:// scheme, for the handshake's request.
    pub request: String,
}

impl WispUrl {
    pub(crate) fn parse(url: &str) -> Option<WispUrl> {
        let uri: Uri = url.parse().ok()?;
        let tls = match uri.scheme_str()?.to_ascii_lowercase().as_str() {
            "ws" | "http" => false,
            "wss" | "https" => true,
            _ => return None,
        };
        let auth = uri.authority()?.as_str();
        let host = uri.host().filter(|h| !h.is_empty())?;
        // The parser leaves a port it cannot read out: it is read here, after the host.
        let hostport = auth.rsplit_once('@').map_or(auth, |(_, hp)| hp);
        let port = match hostport.strip_prefix(host)?.strip_prefix(':') {
            None | Some("") => {
                if tls {
                    443
                } else {
                    80
                }
            }
            Some(p) if p.bytes().all(|b| b.is_ascii_digit()) => p.parse().ok()?,
            Some(_) => return None,
        };
        let path = uri.path_and_query().map_or("/", |p| p.as_str());
        let scheme = if tls { "wss" } else { "ws" };
        let bare = host.strip_prefix('[').and_then(|h| h.strip_suffix(']'));
        Some(WispUrl {
            tls,
            host: bare.unwrap_or(host).to_string(),
            port,
            request: format!("{scheme}://{auth}{path}"),
        })
    }
}

/// CONNECT's payload: `[TCP | UDP][port u16 LE][host]`.
fn named_target(ty: u8, host: &str, port: u16) -> Vec<u8> {
    let mut t = vec![ty];
    t.extend_from_slice(&port.to_le_bytes());
    t.extend_from_slice(host.as_bytes());
    t
}

fn packet(ty: u8, sid: u32, payload: &[u8]) -> Vec<u8> {
    let mut p = Vec::with_capacity(5 + payload.len());
    p.push(ty);
    p.extend_from_slice(&sid.to_le_bytes());
    p.extend_from_slice(payload);
    p
}

fn error(text: &str) -> Option<NetError> {
    Some(NetError {
        refused: false,
        text: text.into(),
    })
}

/// A CLOSE's reason as Node words it; None for a clean close.
fn close_error(reason: u8) -> Option<NetError> {
    let name = match reason {
        CLOSE_OK => return None,
        0x01 => "unspecified".to_string(),
        0x03 => "network error".into(),
        0x41 => "invalid info".into(),
        0x42 => "host unreachable".into(),
        0x43 => "connect timed out".into(),
        0x44 => "connection refused".into(),
        0x47 => "transfer timed out".into(),
        0x48 => "blocked by the proxy".into(),
        0x49 => "throttled".into(),
        r => format!("close reason 0x{r:x}"),
    };
    Some(NetError {
        refused: reason == 0x44,
        text: format!("wisp: {name}"),
    })
}

/// The time left until `deadline`; None once it passed.
fn left(deadline: Instant) -> Option<Duration> {
    let d = deadline.saturating_duration_since(Instant::now());
    (!d.is_zero()).then_some(d)
}

/// Names behind fake addresses; the least recently used, by lookup or connect, gives up its
/// address when the table is full (net-wisp.ts:293-310).
#[derive(Default)]
struct Names {
    by_name: HashMap<Arc<str>, u32>,
    /// By n - 1: the name and its last use.
    slots: Vec<(Arc<str>, u64)>,
    /// Last use -> n.
    lru: BTreeMap<u64, u32>,
    tick: u64,
}

impl Names {
    /// `a`'s n while it stands for a name.
    fn slot(&self, a: Ipv4Addr) -> Option<u32> {
        let n = u32::from(a).wrapping_sub(FAKE_BASE);
        (n >= 1 && n as usize <= self.slots.len()).then_some(n)
    }

    fn touch(&mut self, n: u32) {
        let slot = &mut self.slots[n as usize - 1];
        self.lru.remove(&slot.1);
        self.tick += 1;
        slot.1 = self.tick;
        self.lru.insert(self.tick, n);
    }

    fn lookup(&mut self, name: &str) -> Ipv4Addr {
        if let Some(&n) = self.by_name.get(name) {
            self.touch(n);
            return Ipv4Addr::from(FAKE_BASE + n);
        }
        let name: Arc<str> = name.into();
        let n = if self.slots.len() < FAKE_SIZE as usize - 1 {
            self.slots.push((name.clone(), 0));
            self.slots.len() as u32
        } else {
            let Some((_, n)) = self.lru.pop_first() else {
                return Ipv4Addr::UNSPECIFIED;
            };
            let old = std::mem::replace(&mut self.slots[n as usize - 1].0, name.clone());
            self.by_name.remove(&old);
            n
        };
        self.by_name.insert(name, n);
        self.touch(n);
        Ipv4Addr::from(FAKE_BASE + n)
    }

    /// The name behind `a`, now used.
    fn name(&mut self, a: Ipv4Addr) -> Option<Arc<str>> {
        let n = self.slot(a)?;
        self.touch(n);
        Some(self.slots[n as usize - 1].0.clone())
    }
}

/// What the network thread shares with one WebSocket thread.
struct Link {
    /// Wakes the thread: packets to send, a stop, reading allowed again.
    waker: Waker,
    ctl: Mutex<Ctl>,
    /// Bytes handed to the thread and not yet written to its socket.
    unsent: AtomicUsize,
    /// Bytes the thread read that the network thread has not passed on.
    waiting: AtomicUsize,
    /// Tests: the thread writes nothing, as over a link that takes nothing.
    #[cfg(test)]
    hold: std::sync::atomic::AtomicBool,
}

#[derive(Default)]
struct Ctl {
    stop: bool,
    /// A clone of the socket, shut to end a blocked handshake at once.
    sock: Option<TcpStream>,
}

impl Link {
    fn stop(&self) {
        let sock = {
            let mut c = lock(&self.ctl);
            c.stop = true;
            c.sock.take()
        };
        if let Some(s) = sock {
            let _ = s.shutdown(Shutdown::Both);
        }
        let _ = self.waker.wake();
    }

    fn stopped(&self) -> bool {
        lock(&self.ctl).stop
    }

    /// Keeps a clone of `s` for `stop`; false when stopped already.
    fn keep(&self, s: &TcpStream) -> bool {
        let mut c = lock(&self.ctl);
        if c.stop {
            return false;
        }
        c.sock = s.try_clone().ok();
        c.sock.is_some()
    }

    fn may_read(&self) -> bool {
        self.waiting.load(Acquire) < WAITING_MAX
    }

    /// `n` read bytes were passed on; the thread may read again.
    fn passed(&self, n: usize) {
        if n == 0 {
            return;
        }
        let sub = |w: usize| Some(w.saturating_sub(n));
        let Ok(old) = self.waiting.try_update(AcqRel, Acquire, sub) else {
            return;
        };
        if old >= WAITING_MAX && old.saturating_sub(n) < WAITING_MAX {
            let _ = self.waker.wake();
        }
    }

    /// `n` bytes were written to the socket; held TCP data may go.
    fn written(&self, n: usize, sink: &EventSink) {
        let sub = |u: usize| Some(u.saturating_sub(n));
        let Ok(old) = self.unsent.try_update(AcqRel, Acquire, sub) else {
            return;
        };
        if old >= UNSENT_MAX && old.saturating_sub(n) < UNSENT_MAX {
            sink.wake();
        }
    }
}

/// From a WebSocket thread to the network thread.
enum FromWs {
    /// The first CONTINUE came: the credit and the time since the attempt began.
    Up {
        credit: u32,
        ms: u64,
    },
    /// The connect, TLS, handshake or first CONTINUE failed or timed out.
    Failed,
    Packet(Vec<u8>),
    /// The WebSocket ended after it was up.
    Closed,
}

/// The network thread's end of one WebSocket thread.
struct Ws {
    link: Arc<Link>,
    to: mpsc::Sender<Vec<u8>>,
    from: mpsc::Receiver<FromWs>,
    /// The server's credit for a new TCP stream, once it is up.
    credit: Option<u32>,
    /// The handshake gives up here.
    deadline: Instant,
}

impl Ws {
    fn send(&self, p: Vec<u8>) {
        self.link.unsent.fetch_add(p.len(), AcqRel);
        if self.to.send(p).is_ok() {
            let _ = self.link.waker.wake();
        }
    }

    fn full(&self) -> bool {
        self.link.unsent.load(Acquire) >= UNSENT_MAX
    }

    /// A CONNECT of `n` bytes fits in the room above the most data.
    fn room_for_connect(&self, n: usize) -> bool {
        self.link.unsent.load(Acquire) + n <= UNSENT_MAX + 5 + MAX_PACKET + CONNECT_ROOM
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    /// Waits for the WebSocket.
    Waiting,
    Open,
    /// The server closed it: what came before its CLOSE still goes to the stack.
    Closing,
}

/// One Wisp stream: a guest connection or flow.
struct Stream {
    phase: Phase,
    /// CONNECT's payload: type, port, host.
    target: Vec<u8>,
    kind: Kind,
}

enum Kind {
    Tcp(Tcp),
    Udp(Udp),
}

struct Tcp {
    id: ConnId,
    credit: u32,
    /// Guest bytes to send.
    out: VecDeque<u8>,
    /// From the server, in order.
    inq: VecDeque<In>,
    /// `inq`'s DATA messages' bytes, counted in the link's `waiting`.
    held: usize,
    paused: bool,
}

struct Udp {
    id: FlowId,
    /// Datagrams that wait for the stream to open, and their bytes.
    queue: VecDeque<Vec<u8>>,
    queued: usize,
}

enum In {
    /// A DATA's bytes and how many of them went to the stack.
    Data(Vec<u8>, usize),
    Close(Option<NetError>),
}

/// Counts a running WebSocket thread until dropped.
struct Alive(Arc<AtomicUsize>);

impl Alive {
    fn new(count: &Arc<AtomicUsize>) -> Alive {
        count.fetch_add(1, AcqRel);
        Alive(count.clone())
    }
}

impl Drop for Alive {
    fn drop(&mut self) {
        self.0.fetch_sub(1, AcqRel);
    }
}

pub(crate) struct WispBackend {
    url: String,
    sink: EventSink,
    log: Log,
    cfg: WispConfig,
    ws: Option<Ws>,
    failed_at: Option<Instant>,
    /// The unavailable line was logged since the last success.
    warned: bool,
    udp_warned: bool,
    streams: BTreeMap<u32, Stream>,
    conns: HashMap<ConnId, u32>,
    flows: HashMap<FlowId, u32>,
    last_sid: u32,
    names: Names,
    /// TCP streams with messages to pass on, not paused.
    ready: BTreeSet<u32>,
    /// TCP streams whose data waits for room under `UNSENT_MAX`, and their turn.
    room: BTreeSet<u32>,
    /// The stream that sent the last DATA: the turns in `room` go on after it.
    last_sent: u32,
    /// The last turn took `TURN_MESSAGES` messages: more may wait.
    more: bool,
    threads: Arc<AtomicUsize>,
}

impl WispBackend {
    pub(crate) fn new(url: &str, sink: EventSink, log: Log, cfg: WispConfig) -> WispBackend {
        WispBackend {
            url: url.to_string(),
            sink,
            log,
            cfg,
            ws: None,
            failed_at: None,
            warned: false,
            udp_warned: false,
            streams: BTreeMap::new(),
            conns: HashMap::new(),
            flows: HashMap::new(),
            last_sid: 0,
            names: Names::default(),
            ready: BTreeSet::new(),
            room: BTreeSet::new(),
            last_sent: 0,
            more: false,
            threads: Arc::default(),
        }
    }

    /// CONNECT's payload for `to`: the name behind a fake address, else the address.
    fn target(&mut self, ty: u8, to: SocketAddrV4) -> Vec<u8> {
        let host = match self.names.name(*to.ip()) {
            Some(name) => name.to_string(),
            None => to.ip().to_string(),
        };
        named_target(ty, &host, to.port())
    }

    /// A TCP stream to `target`, opened as soon as the WebSocket allows.
    fn open_tcp(&mut self, id: ConnId, target: Vec<u8>) {
        let t = Tcp {
            id,
            credit: 0,
            out: VecDeque::new(),
            inq: VecDeque::new(),
            held: 0,
            paused: false,
        };
        let sid = self.add(target, Kind::Tcp(t));
        self.start(sid);
    }

    fn add(&mut self, target: Vec<u8>, kind: Kind) -> u32 {
        let mut sid = self.last_sid;
        loop {
            sid = sid.wrapping_add(1);
            if sid != 0 && !self.streams.contains_key(&sid) {
                break;
            }
        }
        self.last_sid = sid;
        match &kind {
            Kind::Tcp(t) => self.conns.insert(t.id, sid),
            Kind::Udp(u) => self.flows.insert(u.id, sid),
        };
        let phase = Phase::Waiting;
        self.streams.insert(
            sid,
            Stream {
                phase,
                target,
                kind,
            },
        );
        sid
    }

    /// A new stream opens on a WebSocket that is up (or ends when its CONNECT finds no room), waits
    /// for one that connects, starts one, or within `retry` of a failure is closed at once.
    fn start(&mut self, sid: u32) {
        match &self.ws {
            Some(ws) if ws.credit.is_some() => self.open(sid),
            Some(_) => {}
            None if self.failed_at.is_some_and(|t| t.elapsed() < self.cfg.retry) => {
                self.finish(sid, error(UNAVAILABLE));
            }
            None => match self.spawn() {
                Ok(ws) => self.ws = Some(ws),
                Err(_) => self.fail(),
            },
        }
    }

    fn spawn(&self) -> io::Result<Ws> {
        let poll = Poll::new()?;
        // Streams the last WebSocket closed cleanly may still hold its messages.
        let held = |st: &Stream| match &st.kind {
            Kind::Tcp(t) => t.held,
            Kind::Udp(_) => 0,
        };
        let link = Arc::new(Link {
            waker: Waker::new(poll.registry(), WS_WAKE)?,
            ctl: Mutex::default(),
            unsent: AtomicUsize::new(0),
            waiting: AtomicUsize::new(self.streams.values().map(held).sum()),
            #[cfg(test)]
            hold: std::sync::atomic::AtomicBool::new(false),
        });
        let (to, out) = mpsc::channel();
        let (back, from) = mpsc::channel();
        // Held to 136 years, so the sum cannot overflow.
        let deadline =
            Instant::now() + self.cfg.handshake_timeout.min(Duration::from_secs(1 << 32));
        let attempt = Attempt {
            url: self.url.clone(),
            deadline,
            link: link.clone(),
            poll,
            out,
            back,
            sink: self.sink.clone(),
            _alive: Alive::new(&self.threads),
        };
        thread::Builder::new()
            .name("net-wisp".into())
            .spawn(move || attempt.run())?;
        Ok(Ws {
            link,
            to,
            from,
            credit: None,
            deadline,
        })
    }

    /// Stops the WebSocket thread, if any; it reports nothing more.
    fn end_ws(&mut self) {
        if let Some(ws) = self.ws.take() {
            ws.link.stop();
        }
    }

    fn up(&mut self, credit: u32, ms: u64) {
        let Some(ws) = &mut self.ws else { return };
        ws.credit = Some(credit);
        self.warned = false;
        (self.log)(&format!(
            "[net] wisp connected: {} (handshake {ms} ms, buffer {credit} packets)",
            self.url
        ));
        for sid in self.with_phase(Phase::Waiting) {
            self.open(sid);
        }
    }

    /// The attempt failed: its waiting streams are closed.
    fn fail(&mut self) {
        self.end_ws();
        self.failed_at = Some(Instant::now());
        if !std::mem::replace(&mut self.warned, true) {
            (self.log)(&format!(
                "[net] wisp server {} unavailable; guest network offline",
                self.url
            ));
        }
        for sid in self.with_phase(Phase::Waiting) {
            self.finish(sid, error(UNAVAILABLE));
        }
    }

    /// The WebSocket ended after it was up: every open stream is reset; one the server closed
    /// cleanly passes on what it holds, then its end.
    fn closed(&mut self) {
        self.end_ws();
        (self.log)("[net] wisp connection closed");
        let open = |(&sid, st): (&u32, &Stream)| (st.phase != Phase::Closing).then_some(sid);
        let open: Vec<u32> = self.streams.iter().filter_map(open).collect();
        for sid in open {
            self.finish(sid, error(CONNECTION_CLOSED));
        }
        self.more = false;
    }

    fn with_phase(&self, phase: Phase) -> Vec<u32> {
        let of = |(&sid, st): (&u32, &Stream)| (st.phase == phase).then_some(sid);
        self.streams.iter().filter_map(of).collect()
    }

    fn open(&mut self, sid: u32) {
        let Some(ws) = &self.ws else { return };
        let Some(credit) = ws.credit else { return };
        let waiting = |st: &&mut Stream| st.phase == Phase::Waiting;
        let Some(st) = self.streams.get_mut(&sid).filter(waiting) else {
            return;
        };
        let connect = packet(CONNECT, sid, &st.target);
        if !ws.room_for_connect(connect.len()) {
            // Without room its CONNECT would wait unbounded: it ends as within the retry time.
            return self.finish(sid, error(NOT_TAKING));
        }
        st.phase = Phase::Open;
        ws.send(connect);
        match &mut st.kind {
            Kind::Tcp(t) => {
                t.credit = credit;
                // No connect acknowledgement in Wisp: a refused host is a CLOSE later.
                self.sink.push(Event::Connected(t.id));
            }
            Kind::Udp(u) => {
                for d in u.queue.drain(..) {
                    if !ws.full() {
                        ws.send(packet(DATA, sid, &d));
                    }
                }
                u.queued = 0;
            }
        }
        self.pump(sid);
    }

    /// The send side is at `UNSENT_MAX`, or there is no WebSocket.
    fn send_full(&self) -> bool {
        self.ws.as_ref().is_none_or(Ws::full)
    }

    /// `sid` has queued bytes and the credit to send some.
    fn waits(&self, sid: u32) -> bool {
        matches!(self.streams.get(&sid), Some(Stream {
            phase: Phase::Open,
            kind: Kind::Tcp(t),
            ..
        }) if !t.out.is_empty() && t.credit > 0)
    }

    /// One DATA of `sid`'s queued bytes, up to 64 KiB, if it has bytes and credit: its connection.
    fn send_one(&mut self, sid: u32) -> Option<ConnId> {
        let ws = self.ws.as_ref().filter(|w| w.credit.is_some())?;
        let Some(Stream {
            phase: Phase::Open,
            kind: Kind::Tcp(t),
            ..
        }) = self.streams.get_mut(&sid)
        else {
            return None;
        };
        if t.out.is_empty() || t.credit == 0 {
            return None;
        }
        let n = t.out.len().min(MAX_PACKET);
        let mut p = Vec::with_capacity(5 + n);
        p.push(DATA);
        p.extend_from_slice(&sid.to_le_bytes());
        p.extend(t.out.drain(..n));
        ws.send(p);
        t.credit -= 1;
        if t.out.is_empty() && t.out.capacity() > KEEP_CAPACITY {
            t.out = VecDeque::new();
        }
        self.last_sent = sid;
        Some(t.id)
    }

    /// Sends `sid`'s queued bytes while its credit lasts and the thread is under `UNSENT_MAX`;
    /// behind streams that already wait for room, it waits its turn among them.
    fn pump(&mut self, sid: u32) {
        let mut sent = None;
        if self.room.is_empty() {
            while !self.send_full() {
                let Some(id) = self.send_one(sid) else { break };
                sent = Some(id);
            }
        }
        if self.waits(sid) {
            self.room.insert(sid);
        }
        if let Some(id) = sent {
            self.sink.push(Event::Drained(id));
        }
    }

    /// While the send side has room, the streams that wait for it send one DATA each in turn,
    /// from the one after the last to send, so that one upload does not hold back the others.
    fn pump_room(&mut self) {
        let mut drained = BTreeSet::new();
        while !self.send_full() {
            let after = self
                .room
                .range((Excluded(self.last_sent), Unbounded))
                .next();
            let Some(&sid) = after.or_else(|| self.room.first()) else {
                break;
            };
            self.room.remove(&sid);
            if let Some(id) = self.send_one(sid) {
                drained.insert(id);
                if self.waits(sid) {
                    self.room.insert(sid);
                }
            }
        }
        for id in drained {
            self.sink.push(Event::Drained(id));
        }
    }

    /// Forgets stream `sid` and gives back what it held.
    fn remove(&mut self, sid: u32) -> Option<Stream> {
        let st = self.streams.remove(&sid)?;
        match &st.kind {
            Kind::Tcp(t) => {
                self.conns.remove(&t.id);
                self.passed(t.held);
            }
            Kind::Udp(u) => {
                self.flows.remove(&u.id);
            }
        }
        self.ready.remove(&sid);
        self.room.remove(&sid);
        Some(st)
    }

    /// Forgets stream `sid` with its last event.
    fn finish(&mut self, sid: u32, err: Option<NetError>) {
        let Some(st) = self.remove(sid) else { return };
        self.sink.push(match st.kind {
            Kind::Tcp(t) => Event::Closed(t.id, err),
            Kind::Udp(u) => Event::FlowClosed(u.id, err),
        });
    }

    /// The guest dropped stream `sid`: no events follow.
    fn drop_stream(&mut self, sid: u32) {
        let Some(st) = self.remove(sid) else { return };
        if st.phase == Phase::Open
            && let Some(ws) = &self.ws
        {
            ws.send(packet(CLOSE, sid, &[CLOSE_OK]));
        }
    }

    fn passed(&self, n: usize) {
        if let Some(ws) = &self.ws {
            ws.link.passed(n);
        }
    }

    /// A packet from the server; one under 5 bytes or for an unknown stream is ignored.
    fn packet(&mut self, mut p: Vec<u8>) {
        let n = p.len() + MESSAGE_COST;
        let Some(sid) = p
            .get(1..5)
            .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
        else {
            return self.passed(n);
        };
        // A closing stream takes nothing more, so that a repeated CLOSE adds nothing.
        let Some(st) = self
            .streams
            .get_mut(&sid)
            .filter(|st| st.phase != Phase::Closing)
        else {
            return self.passed(n);
        };
        match (p[0], st.phase, &mut st.kind) {
            // An empty DATA carries nothing for the stack.
            (DATA, Phase::Open, Kind::Tcp(t)) if p.len() > 5 => {
                p.drain(..5);
                t.held += n;
                t.inq.push_back(In::Data(p, 0));
                if !t.paused {
                    self.ready.insert(sid);
                }
            }
            (DATA, Phase::Open, Kind::Udp(u)) => {
                let id = u.id;
                p.drain(..5);
                self.sink.push(Event::Datagram(id, p));
                self.passed(n);
            }
            (CONTINUE, _, Kind::Tcp(t)) if p.len() >= 9 => {
                t.credit = u32::from_le_bytes([p[5], p[6], p[7], p[8]]);
                self.passed(n);
                self.pump(sid);
            }
            (CLOSE, ..) => {
                self.passed(n);
                self.server_close(sid, p.get(5).copied().unwrap_or(0x01));
            }
            _ => self.passed(n),
        }
    }

    /// A TCP stream's CLOSE goes after the data before it; a UDP stream's ends it at once.
    fn server_close(&mut self, sid: u32, reason: u8) {
        let err = close_error(reason);
        let Some(st) = self.streams.get_mut(&sid) else {
            return;
        };
        match &mut st.kind {
            Kind::Tcp(t) => {
                st.phase = Phase::Closing;
                t.inq.push_back(In::Close(err));
                if !t.paused {
                    self.ready.insert(sid);
                }
            }
            Kind::Udp(_) => {
                if matches!(reason, 0x41 | 0x48) && !std::mem::replace(&mut self.udp_warned, true) {
                    (self.log)("[net] the wisp server refused a UDP stream; it may not carry UDP");
                }
                self.finish(sid, err);
            }
        }
    }

    /// One piece of up to 64 KiB of each ready stream, and a CLOSE right behind a message's last.
    fn deliver(&mut self) {
        let mut passed = 0;
        for sid in std::mem::take(&mut self.ready) {
            let Some(Stream {
                kind: Kind::Tcp(t), ..
            }) = self.streams.get_mut(&sid)
            else {
                continue;
            };
            if t.paused {
                continue;
            }
            let (mut sent, mut closed) = (false, None);
            while let Some(m) = t.inq.pop_front() {
                match m {
                    In::Data(d, at) if !sent => {
                        sent = true;
                        let end = at + MAX_PACKET;
                        if end < d.len() {
                            // The rest stays first, counted until its last piece goes.
                            self.sink.push(Event::Data(t.id, d[at..end].to_vec()));
                            t.inq.push_front(In::Data(d, end));
                            break;
                        }
                        let k = (d.len() + 5 + MESSAGE_COST).min(t.held);
                        t.held -= k;
                        passed += k;
                        let last = if at == 0 { d } else { d[at..].to_vec() };
                        self.sink.push(Event::Data(t.id, last));
                    }
                    In::Data(d, at) => {
                        t.inq.push_front(In::Data(d, at));
                        break;
                    }
                    In::Close(err) => {
                        closed = Some(err);
                        break;
                    }
                }
            }
            if t.inq.is_empty() && t.inq.capacity() * size_of::<In>() > KEEP_CAPACITY {
                t.inq = VecDeque::new();
            }
            let more = !t.inq.is_empty();
            if let Some(err) = closed {
                self.finish(sid, err);
            } else if more {
                self.ready.insert(sid);
            }
        }
        self.passed(passed);
    }

    #[cfg(test)]
    fn threads(&self) -> Arc<AtomicUsize> {
        self.threads.clone()
    }

    /// Bytes read from the WebSocket that wait for the stack.
    #[cfg(test)]
    fn held(&self) -> usize {
        self.ws.as_ref().map_or(0, |w| w.link.waiting.load(Acquire))
    }

    /// Bytes handed to the WebSocket thread and not yet written.
    #[cfg(test)]
    fn unsent(&self) -> usize {
        self.ws.as_ref().map_or(0, |w| w.link.unsent.load(Acquire))
    }

    /// Stops the WebSocket thread's writes (what it is handed stays unsent), or lets them go on.
    #[cfg(test)]
    fn hold_writes(&self, on: bool) {
        if let Some(ws) = &self.ws {
            ws.link.hold.store(on, std::sync::atomic::Ordering::SeqCst);
            let _ = ws.link.waker.wake();
        }
    }

    /// Messages the TCP streams hold for the stack, CLOSEs included.
    #[cfg(test)]
    fn inbox(&self) -> usize {
        let held = |st: &Stream| match &st.kind {
            Kind::Tcp(t) => t.inq.len(),
            Kind::Udp(_) => 0,
        };
        self.streams.values().map(held).sum()
    }
}

impl Drop for WispBackend {
    fn drop(&mut self) {
        self.end_ws();
    }
}

impl Backend for WispBackend {
    fn connect(&mut self, id: ConnId, to: SocketAddrV4) {
        let target = self.target(TCP, to);
        self.open_tcp(id, target);
    }

    /// A name goes in the CONNECT as given, for the server to resolve (net-wisp.ts:200-202).
    fn connect_host(&mut self, id: ConnId, host: &str, port: u16) {
        match host.parse::<Ipv4Addr>() {
            Ok(a) => self.connect(id, SocketAddrV4::new(a, port)),
            Err(_) => self.open_tcp(id, named_target(TCP, host, port)),
        }
    }

    fn write(&mut self, id: ConnId, data: &[u8]) {
        let Some(&sid) = self.conns.get(&id) else {
            return;
        };
        let Some(Stream {
            phase,
            kind: Kind::Tcp(t),
            ..
        }) = self.streams.get_mut(&sid)
        else {
            return;
        };
        if *phase == Phase::Closing || data.is_empty() {
            return;
        }
        t.out.extend(data);
        self.pump(sid);
    }

    /// Wisp has no half-close.
    fn end(&mut self, _id: ConnId) {}

    fn destroy(&mut self, id: ConnId) {
        if let Some(&sid) = self.conns.get(&id) {
            self.drop_stream(sid);
        }
    }

    fn pause(&mut self, id: ConnId) {
        let Some(&sid) = self.conns.get(&id) else {
            return;
        };
        let Some(Stream {
            kind: Kind::Tcp(t), ..
        }) = self.streams.get_mut(&sid)
        else {
            return;
        };
        // Its messages wait in `inq`; the thread reads on for the other streams.
        t.paused = true;
        self.ready.remove(&sid);
    }

    fn resume(&mut self, id: ConnId) {
        let Some(&sid) = self.conns.get(&id) else {
            return;
        };
        let Some(Stream {
            kind: Kind::Tcp(t), ..
        }) = self.streams.get_mut(&sid)
        else {
            return;
        };
        t.paused = false;
        // Passed on from the next turn.
        if !t.inq.is_empty() {
            self.ready.insert(sid);
        }
    }

    fn buffered(&self, id: ConnId) -> usize {
        let st = self.conns.get(&id).and_then(|sid| self.streams.get(sid));
        match st.map(|st| &st.kind) {
            Some(Kind::Tcp(t)) => t.out.len(),
            _ => 0,
        }
    }

    fn has_udp(&self) -> bool {
        true
    }

    fn udp_open(&mut self, id: FlowId, to: SocketAddrV4) {
        let target = self.target(UDP, to);
        let u = Udp {
            id,
            queue: VecDeque::new(),
            queued: 0,
        };
        let sid = self.add(target, Kind::Udp(u));
        self.start(sid);
    }

    /// One DATA per datagram, no credit; dropped while the thread is behind, as a NAT would.
    fn udp_send(&mut self, id: FlowId, data: &[u8]) {
        let Some(&sid) = self.flows.get(&id) else {
            return;
        };
        let Some(Stream {
            phase,
            kind: Kind::Udp(u),
            ..
        }) = self.streams.get_mut(&sid)
        else {
            return;
        };
        match phase {
            Phase::Open => {
                if let Some(ws) = &self.ws
                    && !ws.full()
                {
                    ws.send(packet(DATA, sid, data));
                }
            }
            Phase::Waiting => {
                if u.queue.len() < UDP_QUEUE && u.queued + data.len() <= UDP_QUEUE_BYTES {
                    u.queued += data.len();
                    u.queue.push_back(data.to_vec());
                }
            }
            Phase::Closing => {}
        }
    }

    fn udp_close(&mut self, id: FlowId) {
        if let Some(&sid) = self.flows.get(&id) {
            self.drop_stream(sid);
        }
    }

    /// A dotted quad is itself; any other name gets its fake address, at once.
    fn lookup(&mut self, id: QueryId, name: &str) {
        let a = match name.parse::<Ipv4Addr>() {
            Ok(a) => a,
            Err(_) => self.names.lookup(name),
        };
        self.sink.push(Event::Lookup(id, Ok(vec![a])));
    }

    fn is_name_address(&self, a: Ipv4Addr) -> bool {
        self.names.slot(a).is_some()
    }

    fn fail_connect(&mut self, id: ConnId, err: NetError) {
        self.sink.push(Event::Closed(id, Some(err)));
    }

    fn close_all(&mut self) {
        self.end_ws();
        for (_, st) in std::mem::take(&mut self.streams) {
            let text = match st.phase {
                Phase::Waiting => UNAVAILABLE,
                _ => CONNECTION_CLOSED,
            };
            self.sink.push(match st.kind {
                Kind::Tcp(t) => Event::Closed(t.id, error(text)),
                Kind::Udp(u) => Event::FlowClosed(u.id, error(text)),
            });
        }
        self.conns.clear();
        self.flows.clear();
        self.ready.clear();
        self.room.clear();
        self.more = false;
    }
}

impl LoopBackend for WispBackend {
    /// Takes up to `TURN_MESSAGES` of the thread's messages, then passes one DATA of each ready
    /// stream on and sends what waited for room.
    fn woken(&mut self) {
        let (mut taken, mut ended) = (0, false);
        while taken < TURN_MESSAGES {
            let Some(ws) = &self.ws else { break };
            let m = match ws.from.try_recv() {
                Ok(m) => m,
                Err(TryRecvError::Empty) => break,
                // The thread is gone without a word.
                Err(TryRecvError::Disconnected) if ws.credit.is_some() => {
                    ended = true;
                    break;
                }
                Err(TryRecvError::Disconnected) => {
                    self.fail();
                    break;
                }
            };
            taken += 1;
            match m {
                FromWs::Up { credit, ms } => self.up(credit, ms),
                FromWs::Failed => self.fail(),
                FromWs::Packet(p) => self.packet(p),
                FromWs::Closed => {
                    ended = true;
                    break;
                }
            }
        }
        self.more = taken == TURN_MESSAGES;
        // What came before the end goes on first.
        self.deliver();
        if ended {
            self.closed();
        }
        self.pump_room();
    }

    fn next_deadline(&self) -> Option<Instant> {
        let room_to_send = !self.room.is_empty() && !self.send_full();
        if self.more || !self.ready.is_empty() || room_to_send {
            return Some(Instant::now());
        }
        self.ws
            .as_ref()
            .filter(|w| w.credit.is_none())
            .map(|w| w.deadline)
    }

    fn tick(&mut self, now: Instant) {
        if self
            .ws
            .as_ref()
            .is_some_and(|w| w.credit.is_none() && w.deadline <= now)
        {
            self.fail();
        }
    }
}

/// The WebSocket's transport: TCP, or TLS over it.
enum Transport {
    Plain(TcpStream),
    Tls(Box<StreamOwned<ClientConnection, TcpStream>>),
}

impl Transport {
    fn tcp(&self) -> &TcpStream {
        match self {
            Transport::Plain(s) => s,
            Transport::Tls(s) => s.get_ref(),
        }
    }
}

impl Read for Transport {
    fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
        match self {
            Transport::Plain(s) => s.read(b),
            Transport::Tls(s) => s.read(b),
        }
    }
}

impl Write for Transport {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        match self {
            Transport::Plain(s) => s.write(b),
            Transport::Tls(s) => s.write(b),
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        match self {
            Transport::Plain(s) => s.flush(),
            Transport::Tls(s) => s.flush(),
        }
    }
}

/// ring, the provider ureq uses; rustls 0.23.48 deprecates it for no post-quantum key exchange.
#[allow(deprecated)]
pub(crate) fn ring_provider() -> Arc<rustls::crypto::CryptoProvider> {
    Arc::new(rustls::crypto::ring::default_provider())
}

/// The host's one TLS setup, as `ureq`'s: ring and the bundled Mozilla roots, no system store.
fn tls_config() -> Option<Arc<ClientConfig>> {
    static CONFIG: OnceLock<Option<Arc<ClientConfig>>> = OnceLock::new();
    let make = || {
        let provider = ring_provider();
        let roots = RootCertStore {
            roots: webpki_roots::TLS_SERVER_ROOTS.to_vec(),
        };
        // Test builds also trust the test server's certificate.
        #[cfg(test)]
        let roots = {
            let mut roots = roots;
            roots.add(crate::testwisp::CERT.into()).ok()?;
            roots
        };
        let cfg = ClientConfig::builder_with_provider(provider)
            .with_protocol_versions(rustls::ALL_VERSIONS)
            .ok()?
            .with_root_certificates(roots)
            .with_no_client_auth();
        Some(Arc::new(cfg))
    };
    CONFIG.get_or_init(make).clone()
}

fn kind_of(e: &tungstenite::Error) -> Option<ErrorKind> {
    match e {
        tungstenite::Error::Io(e) => Some(e.kind()),
        _ => None,
    }
}

/// One WebSocket thread: the only place that blocks.
struct Attempt {
    url: String,
    deadline: Instant,
    link: Arc<Link>,
    poll: Poll,
    out: mpsc::Receiver<Vec<u8>>,
    back: mpsc::Sender<FromWs>,
    sink: EventSink,
    _alive: Alive,
}

impl Attempt {
    fn run(mut self) {
        let start = Instant::now();
        let Some((ws, credit)) = self.open() else {
            self.report(FromWs::Failed);
            return;
        };
        let ms = (start.elapsed().as_secs_f64() * 1000.0).round() as u64;
        if self.report(FromWs::Up { credit, ms }) {
            self.serve(ws);
            self.report(FromWs::Closed);
        }
    }

    /// Hands `m` to the network thread unless it stopped this thread; false when it is gone.
    fn report(&self, m: FromWs) -> bool {
        if self.link.stopped() || self.back.send(m).is_err() {
            return false;
        }
        self.sink.wake();
        true
    }

    /// The connect, TLS and the WebSocket handshake, blocking, then the first CONTINUE: the
    /// WebSocket and the credit.
    fn open(&mut self) -> Option<(WebSocket<Transport>, u32)> {
        let url = WispUrl::parse(&self.url)?;
        let (tls, host) = (url.tls, url.host.as_str());
        let addrs: Vec<SocketAddr> = (host, url.port).to_socket_addrs().ok()?.collect();
        let sock = self.connect(&addrs)?;
        if !self.link.keep(&sock) {
            return None;
        }
        let _ = sock.set_nodelay(true);
        sock.set_write_timeout(Some(left(self.deadline)?)).ok()?;
        sock.set_read_timeout(Some(left(self.deadline)?)).ok()?;
        let transport = if tls {
            let name = ServerName::try_from(host.to_string()).ok()?;
            let conn = ClientConnection::new(tls_config()?, name).ok()?;
            Transport::Tls(Box::new(StreamOwned::new(conn, sock)))
        } else {
            Transport::Plain(sock)
        };
        let cfg = WebSocketConfig::default()
            .max_message_size(Some(MAX_MESSAGE))
            .max_frame_size(Some(MAX_MESSAGE));
        let request = url.request.as_str();
        let (mut ws, _) =
            tungstenite::client::client_with_config(request, transport, Some(cfg)).ok()?;
        // Messages before it are ignored.
        loop {
            ws.get_ref()
                .tcp()
                .set_read_timeout(Some(left(self.deadline)?))
                .ok()?;
            if let Message::Binary(m) = ws.read().ok()?
                && m.len() >= 9
                && m[..5] == [CONTINUE, 0, 0, 0, 0]
            {
                return Some((ws, u32::from_le_bytes([m[5], m[6], m[7], m[8]])));
            }
        }
    }

    /// A non-blocking connect on the thread's Poll, so that a stop ends it at once.
    fn connect(&mut self, addrs: &[SocketAddr]) -> Option<TcpStream> {
        let mut events = Events::with_capacity(4);
        for &a in addrs {
            let Ok(mut s) = mio::net::TcpStream::connect(a) else {
                continue;
            };
            if self
                .poll
                .registry()
                .register(&mut s, WS_SOCK, Interest::WRITABLE)
                .is_err()
            {
                continue;
            }
            let done = loop {
                if self.link.stopped() {
                    return None;
                }
                if let Err(e) = self.poll.poll(&mut events, Some(left(self.deadline)?))
                    && e.kind() != ErrorKind::Interrupted
                {
                    break false;
                }
                if !events.iter().any(|e| e.token() == WS_SOCK) {
                    continue;
                }
                match connect_done(&s) {
                    Ok(true) => break true,
                    Ok(false) => {}
                    Err(_) => break false,
                }
            };
            let _ = self.poll.registry().deregister(&mut s);
            if done {
                let s = TcpStream::from(s);
                s.set_nonblocking(false).ok()?;
                return Some(s);
            }
        }
        None
    }

    /// Moves packets both ways, non-blocking, until the WebSocket ends or a stop.
    fn serve(&mut self, mut ws: WebSocket<Transport>) {
        let tcp = ws.get_ref().tcp();
        let Ok(clone) = tcp.set_nonblocking(true).and_then(|()| tcp.try_clone()) else {
            return;
        };
        // A clone shares the socket's readiness.
        let mut sock = mio::net::TcpStream::from_std(clone);
        let both = Interest::READABLE | Interest::WRITABLE;
        if self
            .poll
            .registry()
            .register(&mut sock, WS_SOCK, both)
            .is_err()
        {
            return;
        }
        let mut events = Events::with_capacity(8);
        let (mut taken, mut blocked) = (0, false);
        loop {
            if self.link.stopped()
                || self.send(&mut ws, &mut taken, &mut blocked).is_none()
                || self.receive(&mut ws).is_none()
            {
                return;
            }
            if let Err(e) = self.poll.poll(&mut events, None)
                && e.kind() != ErrorKind::Interrupted
            {
                return;
            }
        }
    }

    /// Writes the queued packets until the socket is full; `taken` counts the bytes written
    /// since the last flush. None: the WebSocket ended.
    fn send(
        &mut self,
        ws: &mut WebSocket<Transport>,
        taken: &mut usize,
        blocked: &mut bool,
    ) -> Option<()> {
        if self.held() {
            return Some(());
        }
        loop {
            while !*blocked {
                if self.held() {
                    return Some(());
                }
                let p = match self.out.try_recv() {
                    Ok(p) => p,
                    Err(TryRecvError::Empty) => break,
                    Err(TryRecvError::Disconnected) => return None,
                };
                *taken += p.len();
                // A write that would block keeps the message in the WebSocket's buffer.
                if let Err(e) = ws.write(Message::Binary(p.into())) {
                    match kind_of(&e) {
                        Some(ErrorKind::WouldBlock) => *blocked = true,
                        Some(ErrorKind::Interrupted) => {}
                        _ => return None,
                    }
                }
            }
            let was_blocked = *blocked;
            match ws.flush() {
                Ok(()) => {
                    self.link.written(std::mem::take(taken), &self.sink);
                    *blocked = false;
                    if !was_blocked {
                        return Some(());
                    }
                }
                Err(e) => match kind_of(&e) {
                    Some(ErrorKind::WouldBlock) => {
                        *blocked = true;
                        return Some(());
                    }
                    Some(ErrorKind::Interrupted) => {}
                    _ => return None,
                },
            }
        }
    }

    /// Tests: `hold_writes` is on.
    fn held(&self) -> bool {
        #[cfg(test)]
        return self.link.hold.load(std::sync::atomic::Ordering::SeqCst);
        #[cfg(not(test))]
        false
    }

    /// Reads messages while reading is allowed, until the socket is empty. None: the WebSocket
    /// ended.
    fn receive(&mut self, ws: &mut WebSocket<Transport>) -> Option<()> {
        let mut n = 0;
        let r = loop {
            if !self.link.may_read() {
                break Some(());
            }
            match ws.read() {
                Ok(Message::Binary(m)) => {
                    let cost = m.len() + MESSAGE_COST;
                    self.link.waiting.fetch_add(cost, AcqRel);
                    if self.back.send(FromWs::Packet(m.into())).is_err() {
                        break None;
                    }
                    n += 1;
                    if n % TURN_MESSAGES == 0 {
                        self.sink.wake();
                    }
                }
                Ok(Message::Close(_)) => break None,
                Ok(_) => {}
                Err(e) => match kind_of(&e) {
                    Some(ErrorKind::WouldBlock) => break Some(()),
                    Some(ErrorKind::Interrupted) => {}
                    _ => break None,
                },
            }
        };
        if n % TURN_MESSAGES != 0 {
            self.sink.wake();
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use std::io::Write;
    use std::net::TcpListener;
    use std::sync::Mutex;
    use std::sync::atomic::Ordering::SeqCst;
    use std::thread;
    use std::time::Instant;

    use super::*;
    use crate::console::Control;
    use crate::net::{Net, NetBackendKind};
    use crate::netloop::{self, Loop};
    use crate::netpolicy::Policy;
    use crate::netstack::{DEFAULT_MAC, DNS, Event, NetError, StackConfig};
    use crate::nettest::{BackendHarness, Guest, LoopHarness, dns_query, tcp, udp};
    use crate::testwisp::{Mode, WispServer};

    const SYN: u8 = 2;
    const RST: u8 = 4;
    const ACK: u8 = 16;
    const MSS: [u8; 4] = [2, 4, 0x05, 0xb4];
    const C1: ConnId = ConnId(1);
    const C2: ConnId = ConnId(2);
    const C3: ConnId = ConnId(3);

    /// The CLI's policy with Wisp: 10.0.2.2 is not the host.
    fn policy(url: &str) -> Policy {
        Net::cli(NetBackendKind::Wisp(url.into()), None).policy
    }

    type Lines = Arc<Mutex<Vec<String>>>;

    fn collector() -> (Log, Lines) {
        let lines = Lines::default();
        let l = lines.clone();
        let log: Log = Arc::new(move |s: &str| l.lock().unwrap().push(s.to_string()));
        (log, lines)
    }

    fn backend(url: &str, cfg: WispConfig) -> (BackendHarness<WispBackend>, Lines) {
        let (log, lines) = collector();
        let h = BackendHarness::new(|_, sink| WispBackend::new(url, sink, log, cfg));
        (h, lines)
    }

    fn unavailable(e: &Event) -> bool {
        matches!(e, Event::Closed(_, Some(NetError { refused: false, text })) if text == "wisp server unavailable")
    }

    fn count(lines: &Lines, line: &str) -> usize {
        lines.lock().unwrap().iter().filter(|l| *l == line).count()
    }

    /// The backend's answer for `name`.
    fn lookup(h: &mut BackendHarness<WispBackend>, name: &str) -> Ipv4Addr {
        h.be.lookup(QueryId(9), name);
        match h
            .until(|e| !e.is_empty(), Duration::from_secs(1))
            .as_slice()
        {
            [Event::Lookup(QueryId(9), Ok(a))] if a.len() == 1 => a[0],
            other => panic!("{name}: {other:?}"),
        }
    }

    /// The guest's A query for `name` through the stack: the address it gets.
    fn guest_lookup(h: &mut LoopHarness, name: &str) -> Ipv4Addr {
        h.send(udp(5353, DNS, 53, &dns_query(name, 1, 7)));
        let got = h.until(|f| !f.is_empty(), Duration::from_secs(3));
        let p = &got[0].payload;
        assert_eq!((p[0], p[1], p[3] & 15), (0, 7, 0), "{got:?}");
        Ipv4Addr::new(
            p[p.len() - 4],
            p[p.len() - 3],
            p[p.len() - 2],
            p[p.len() - 1],
        )
    }

    /// Byte `i` of the test streams.
    fn pattern(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i * 7 + (i >> 16)) as u8).collect()
    }

    /// Waits until `f` holds, for up to `limit`.
    fn wait_for(limit: Duration, mut f: impl FnMut() -> bool) -> bool {
        let end = Instant::now() + limit;
        while !f() {
            if Instant::now() > end {
                return false;
            }
            thread::sleep(Duration::from_millis(5));
        }
        true
    }

    #[test]
    fn udp_through_wisp_a_stream_per_flow() {
        let srv = WispServer::start(Mode::Echo);
        let mut h = LoopHarness::start(NetBackendKind::Wisp(srv.url.clone()), policy(&srv.url));
        let ip = guest_lookup(&mut h, "echo.test");
        assert_eq!(ip, Ipv4Addr::new(198, 18, 0, 1));
        // More datagrams than the TCP credit (2), at once: no coalescing, no waiting for CONTINUE.
        let words = ["one", "two", "three", "four"];
        for w in words {
            h.send(udp(4000, ip, 4242, w.as_bytes()));
        }
        let got = h.until(|f| f.len() >= 4, Duration::from_secs(5));
        let payloads: Vec<&[u8]> = got.iter().map(|r| r.payload.as_slice()).collect();
        assert_eq!(payloads, words.map(str::as_bytes), "{got:?}");
        for r in &got {
            assert_eq!(
                (r.src, r.sport, r.dport),
                (Some(ip), Some(4242), Some(4000))
            );
        }
        assert_eq!(srv.hosts(), ["udp:echo.test:4242"]);
        assert_eq!(srv.packets(), 4);

        // Refused by the server (CLOSE 0x44): port unreachable.
        h.send(udp(4001, Ipv4Addr::new(192, 0, 2, 1), 53, b"q"));
        let got = h.until(|f| !f.is_empty(), Duration::from_secs(3));
        assert_eq!(got[0].icmp_type, Some(3), "{got:?}");
        assert_eq!(got[0].f[35], 3, "port unreachable");
    }

    #[test]
    fn connect_host_sends_the_name_in_connect() {
        let srv = WispServer::start(Mode::Echo);
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        // Echo takes only echo.test: example.test is opened, then refused by the server.
        h.be.connect_host(C1, "example.test", 443);
        let closed = |e: &Event| matches!(e, Event::Closed(C1, _));
        let got = h.until(|e| e.iter().any(closed), Duration::from_secs(3));
        assert_eq!(got[0], Event::Connected(C1), "{got:?}");
        assert_eq!(srv.hosts(), ["example.test:443"]);
        // A literal is a connect: a fake address stands for its name.
        let ip = lookup(&mut h, "echo.test");
        h.be.connect_host(C2, &ip.to_string(), 7);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C2)]);
        h.be.write(C2, b"bye");
        let data = |e: &Event| matches!(e, Event::Data(C2, _));
        h.until(|e| e.iter().any(data), Duration::from_secs(3));
        assert_eq!(srv.hosts(), ["example.test:443", "echo.test:7"]);
    }

    #[test]
    fn fake_names_credit_and_closes() {
        let srv = WispServer::start(Mode::Echo);
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        let ip = lookup(&mut h, "echo.test");
        assert_eq!(ip, Ipv4Addr::new(198, 18, 0, 1));
        assert_eq!(lookup(&mut h, "echo.test"), ip, "stable mapping");
        let quad = Ipv4Addr::new(1, 2, 3, 4);
        assert_eq!(lookup(&mut h, "1.2.3.4"), quad);
        assert!(h.be.is_name_address(ip));
        assert!(!h.be.is_name_address(quad));
        assert!(!h.be.is_name_address(Ipv4Addr::new(198, 18, 0, 2)));

        h.be.connect(C1, SocketAddrV4::new(ip, 7));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C1)]);
        // Each write after the last one's Drained: more packets than the credit of 2.
        let mut evs = Vec::new();
        for part in ["a", "b", "c", "d", "e", "bye"] {
            h.be.write(C1, part.as_bytes());
            evs.extend(h.until(|e| e.contains(&Event::Drained(C1)), Duration::from_secs(3)));
        }
        let closed = |e: &Event| matches!(e, Event::Closed(..));
        if !evs.iter().any(closed) {
            evs.extend(h.until(|e| e.iter().any(closed), Duration::from_secs(3)));
        }
        let mut data = Vec::new();
        for e in &evs {
            match e {
                Event::Data(C1, d) => data.extend_from_slice(d),
                Event::Drained(C1) | Event::Closed(C1, None) => {}
                other => panic!("{other:?} in {evs:?}"),
            }
        }
        assert_eq!(String::from_utf8_lossy(&data), "abcdebye");
        assert_eq!(evs.last(), Some(&Event::Closed(C1, None)), "{evs:?}");
        assert_eq!(h.be.buffered(C1), 0);
        assert_eq!(srv.hosts(), ["echo.test:7"]);

        let bad = lookup(&mut h, "nope.test");
        h.be.connect(C2, SocketAddrV4::new(bad, 80));
        let got = h.until(|e| e.iter().any(closed), Duration::from_secs(3));
        let refused = got.iter().find_map(|e| match e {
            Event::Closed(C2, Some(err)) => Some(err.clone()),
            _ => None,
        });
        let refused = refused.unwrap_or_else(|| panic!("{got:?}"));
        assert!(refused.refused, "{refused:?}");
        assert!(refused.text.contains("connection refused"), "{refused:?}");
        assert_eq!(srv.hosts(), ["echo.test:7", "nope.test:80"]);
    }

    #[test]
    fn the_fake_table_evicts_the_least_recently_used_name() {
        let (mut h, _) = backend("ws://127.0.0.1:1/", WispConfig::default());
        let first = lookup(&mut h, "n0.test");
        let second = lookup(&mut h, "n1.test");
        assert_eq!(
            (first, second),
            (Ipv4Addr::new(198, 18, 0, 1), Ipv4Addr::new(198, 18, 0, 2))
        );
        // The table is full: 2^17 - 1 names.
        for i in 2..(1 << 17) - 1 {
            lookup(&mut h, &format!("n{i}.test"));
        }
        assert_eq!(lookup(&mut h, "n0.test"), first, "used again: kept");
        let new = lookup(&mut h, "new.test");
        assert_eq!(new, second, "n1, the oldest, gives up its address");
        assert_eq!(lookup(&mut h, "n0.test"), first);
        assert_ne!(lookup(&mut h, "n1.test"), second);
    }

    #[test]
    fn no_wisp_server_resets_tcp() {
        let url = "ws://127.0.0.1:1/";
        let mut h = LoopHarness::start(NetBackendKind::Wisp(url.into()), policy(url));
        let remote = Ipv4Addr::new(93, 184, 215, 14);
        for port in [40005, 40006] {
            h.send(tcp(port, remote, 80, 100, 0, SYN, &[], &[]));
            let got = h.until(|f| !f.is_empty(), Duration::from_secs(5));
            assert_eq!(got.len(), 1, "{got:?}");
            assert_eq!((got[0].flags, got[0].ack), (Some(RST | ACK), Some(101)));
            assert_eq!(got[0].dport, Some(port));
        }
        let lines = h.lines();
        let off = "[net] wisp server ws://127.0.0.1:1/ unavailable; guest network offline";
        assert_eq!(lines.iter().filter(|l| *l == off).count(), 1, "{lines:?}");
        let connect = "[net] tcp connect 93.184.215.14:80: wisp server unavailable";
        assert_eq!(
            lines.iter().filter(|l| *l == connect).count(),
            2,
            "{lines:?}"
        );
    }

    #[test]
    fn close_during_the_handshake_gives_up_at_once() {
        let srv = WispServer::start(Mode::Silent);
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        let threads = h.be.threads();
        h.be.connect(C1, SocketAddrV4::new(Ipv4Addr::new(1, 2, 3, 4), 80));
        assert!(wait_for(Duration::from_secs(2), || srv.connections() == 1));
        assert_eq!(threads.load(SeqCst), 1);
        let t = Instant::now();
        h.be.close_all();
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(2));
        assert!(got.len() == 1 && unavailable(&got[0]), "{got:?}");
        let ended = wait_for(Duration::from_secs(2), || threads.load(SeqCst) == 0);
        assert!(ended, "the WebSocket thread still runs");
        assert!(t.elapsed() < Duration::from_secs(2), "{:?}", t.elapsed());
        assert_eq!(srv.connections(), 1);
    }

    #[test]
    fn a_failed_server_is_retried_after_the_retry_time() {
        let srv = WispServer::start(Mode::Silent);
        let cfg = WispConfig {
            retry: Duration::from_secs(1),
            handshake_timeout: Duration::from_millis(200),
        };
        let (mut h, lines) = backend(&srv.url, cfg);
        let to = SocketAddrV4::new(Ipv4Addr::new(1, 2, 3, 4), 80);
        h.be.connect(C1, to);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert!(got.len() == 1 && unavailable(&got[0]), "{got:?}");
        let failed = Instant::now();
        assert_eq!(srv.connections(), 1);
        // Within the retry time: closed at once, no new attempt.
        h.be.connect(C2, to);
        let got = h.until(|e| !e.is_empty(), Duration::from_millis(100));
        assert!(got.len() == 1 && unavailable(&got[0]), "{got:?}");
        thread::sleep(Duration::from_millis(100));
        assert_eq!(srv.connections(), 1, "no new attempt within the retry time");
        // After it: a new attempt.
        thread::sleep(Duration::from_secs(1).saturating_sub(failed.elapsed()));
        h.be.connect(C3, to);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert!(got.len() == 1 && unavailable(&got[0]), "{got:?}");
        assert_eq!(srv.connections(), 2);
        let off = format!(
            "[net] wisp server {} unavailable; guest network offline",
            srv.url
        );
        assert_eq!(count(&lines, &off), 1, "once until a success");
    }

    #[test]
    fn a_dropped_websocket_resets_streams_and_the_next_connect_reconnects() {
        let srv = WispServer::start(Mode::Echo);
        let (mut h, lines) = backend(&srv.url, WispConfig::default());
        let ip = lookup(&mut h, "echo.test");
        let to = SocketAddrV4::new(ip, 7);
        h.be.connect(C1, to);
        h.be.connect(C2, to);
        let got = h.until(|e| e.len() >= 2, Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C1), Event::Connected(C2)]);
        srv.drop_all();
        let got = h.until(|e| e.len() >= 2, Duration::from_secs(3));
        let gone = NetError {
            refused: false,
            text: "wisp connection closed".into(),
        };
        let want = [
            Event::Closed(C1, Some(gone.clone())),
            Event::Closed(C2, Some(gone)),
        ];
        assert_eq!(got, want);
        assert_eq!(count(&lines, "[net] wisp connection closed"), 1);
        h.be.connect(C3, to);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C3)]);
        assert_eq!(srv.connections(), 2);
        let up = lines
            .lock()
            .unwrap()
            .iter()
            .filter(|l| l.starts_with("[net] wisp connected: "))
            .count();
        assert_eq!(up, 2);
    }

    /// A TCP server on 127.0.0.1 that sends `first` bytes of `data`, then the rest after `go`,
    /// counting them in `written`; then its end.
    fn source(
        data: Vec<u8>,
        first: usize,
        go: mpsc::Receiver<()>,
        written: &Arc<AtomicUsize>,
    ) -> u16 {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = l.local_addr().unwrap().port();
        let w = written.clone();
        thread::spawn(move || {
            let Ok((mut c, _)) = l.accept() else { return };
            let (head, rest) = data.split_at(first);
            if c.write_all(head).is_err() || go.recv().is_err() {
                return;
            }
            for chunk in rest.chunks(64 * 1024) {
                if c.write_all(chunk).is_err() {
                    return;
                }
                w.fetch_add(chunk.len(), SeqCst);
            }
        });
        port
    }

    /// Turns the backend for `d`: the events it sent.
    fn turn(h: &mut BackendHarness<WispBackend>, d: Duration) -> Vec<Event> {
        let t = Instant::now();
        h.until(|_| t.elapsed() >= d, d + Duration::from_millis(100))
    }

    /// Turns the backend until `f` holds, for up to 10 s; no events may come meanwhile.
    fn turn_until(h: &mut BackendHarness<WispBackend>, f: impl Fn(&WispBackend) -> bool) {
        let end = Instant::now() + Duration::from_secs(10);
        while !f(&h.be) {
            assert!(
                Instant::now() < end,
                "not within 10 s; {} held",
                h.be.held()
            );
            let more = turn(h, Duration::from_millis(20));
            assert!(more.is_empty(), "{more:?}");
        }
    }

    /// `id`'s Data until its Closed, which must be `Closed(None)`; nothing else may come.
    fn read_to_end(h: &mut BackendHarness<WispBackend>, id: ConnId, got: &mut Vec<u8>) {
        let end = Instant::now() + Duration::from_secs(30);
        let mut closed = None;
        while closed.is_none() {
            let left = end.saturating_duration_since(Instant::now());
            for e in h.until(|e| !e.is_empty(), left) {
                match e {
                    Event::Data(i, d) if i == id => got.extend(d),
                    Event::Closed(i, err) if i == id => closed = Some(err),
                    other => panic!("{other:?}"),
                }
            }
        }
        assert_eq!(closed, Some(None));
    }

    /// A `Manual` server with `credit` and C1 connected through it, as its stream 1.
    fn manual(credit: u32) -> (WispServer, BackendHarness<WispBackend>) {
        let srv = WispServer::start(Mode::Manual(credit));
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        h.be.connect(C1, SocketAddrV4::new(Ipv4Addr::new(1, 2, 3, 4), 80));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C1)]);
        (srv, h)
    }

    /// The bytes of `evs`, which must all be `Data` of `id`.
    fn data_of(id: ConnId, evs: Vec<Event>) -> Vec<Vec<u8>> {
        let one = |e| match e {
            Event::Data(i, d) if i == id => d,
            other => panic!("{other:?}"),
        };
        evs.into_iter().map(one).collect()
    }

    #[test]
    fn data_stops_at_zero_credit_and_goes_on_after_continue() {
        let (srv, mut h) = manual(2);
        let up = pattern(5 * MAX_PACKET);
        h.be.write(C1, &up);
        let quiet = |h: &mut BackendHarness<WispBackend>| {
            let more = turn(h, Duration::from_millis(300));
            assert!(more.iter().all(|e| *e == Event::Drained(C1)), "{more:?}");
        };
        // Credit 2: two DATA, then nothing until a CONTINUE.
        assert!(wait_for(Duration::from_secs(3), || srv.data().len() == 2));
        quiet(&mut h);
        assert_eq!(srv.data().len(), 2);
        assert_eq!(h.be.buffered(C1), 3 * MAX_PACKET);
        assert!(srv.send(CONTINUE, 1, &2u32.to_le_bytes()));
        quiet(&mut h);
        assert_eq!(srv.data().len(), 4);
        assert!(srv.send(CONTINUE, 1, &9u32.to_le_bytes()));
        quiet(&mut h);
        let data = srv.data();
        assert_eq!(data.len(), 5);
        let sent: Vec<u8> = data
            .into_iter()
            .flat_map(|(sid, b)| {
                assert_eq!(sid, 1);
                b
            })
            .collect();
        assert!(sent == up, "all of it, in order");
    }

    #[test]
    fn a_large_message_reaches_the_stack_in_64_kib_pieces() {
        let (srv, mut h) = manual(2);
        // The largest message the WebSocket takes.
        let data = pattern(MAX_MESSAGE - 5);
        assert!(srv.send(DATA, 1, &data));
        let is_data = |e: &Event| matches!(e, Event::Data(C1, _));
        let first = h.until(|e| e.iter().any(is_data), Duration::from_secs(5));
        h.be.pause(C1);
        let mut pieces = data_of(C1, first);
        // Paused after the first piece: at most one more until the resume.
        let late = data_of(C1, turn(&mut h, Duration::from_millis(200)));
        assert!(late.len() <= 1, "{} pieces while paused", late.len());
        pieces.extend(late);
        h.be.resume(C1);
        let total = |p: &[Vec<u8>]| p.iter().map(Vec::len).sum::<usize>();
        let end = Instant::now() + Duration::from_secs(10);
        while total(&pieces) < data.len() {
            let left = end.saturating_duration_since(Instant::now());
            pieces.extend(data_of(C1, h.until(|e| !e.is_empty(), left)));
        }
        let largest = pieces.iter().map(Vec::len).max().unwrap();
        assert!(largest <= MAX_PACKET, "a piece of {largest} bytes");
        assert!(pieces.concat() == data, "all of it, in order");
        assert_eq!(h.be.held(), 0);
    }

    #[test]
    fn empty_data_from_the_server_is_dropped() {
        let (srv, mut h) = manual(2);
        for payload in [&b""[..], b"", b"x", b"", b"y"] {
            assert!(srv.send(DATA, 1, payload));
        }
        assert!(srv.send(CLOSE, 1, &[CLOSE_OK]));
        let closed = |e: &Event| matches!(e, Event::Closed(..));
        let got = h.until(|e| e.iter().any(closed), Duration::from_secs(3));
        let want = [
            Event::Data(C1, b"x".to_vec()),
            Event::Data(C1, b"y".to_vec()),
            Event::Closed(C1, None),
        ];
        assert_eq!(got, want);
        assert_eq!(h.be.held(), 0);
    }

    #[test]
    fn a_drained_inbox_gives_its_memory_back() {
        let (srv, mut h) = manual(2);
        h.be.pause(C1);
        // Tiny messages, far under the 4 MiB count.
        const N: usize = 20_000;
        for i in 0..N {
            assert!(srv.send(DATA, 1, &[i as u8]));
        }
        turn_until(&mut h, |be| be.inbox() == N);
        h.be.resume(C1);
        let mut got = Vec::new();
        let end = Instant::now() + Duration::from_secs(10);
        while got.len() < N {
            let left = end.saturating_duration_since(Instant::now());
            got.extend(data_of(C1, h.until(|e| !e.is_empty(), left)).concat());
        }
        assert!(
            got.iter().enumerate().all(|(i, &b)| b == i as u8),
            "in order"
        );
        let Some(Stream {
            kind: Kind::Tcp(t), ..
        }) = h.be.streams.get(&1)
        else {
            panic!("stream 1 is gone");
        };
        let kept = t.inq.capacity() * std::mem::size_of::<In>();
        assert!(kept <= KEEP_CAPACITY, "{kept} bytes kept");
    }

    /// `manual(2)` with C2 connected too, as stream 2.
    fn manual_two() -> (WispServer, BackendHarness<WispBackend>, Arc<AtomicUsize>) {
        let (srv, mut h) = manual(2);
        h.be.connect(C2, SocketAddrV4::new(Ipv4Addr::new(1, 2, 3, 4), 81));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C2)]);
        let threads = h.be.threads();
        (srv, h, threads)
    }

    fn gone() -> Option<NetError> {
        error(CONNECTION_CLOSED)
    }

    #[test]
    fn a_clean_close_before_the_websocket_ends_finishes_its_stream() {
        let (srv, mut h, threads) = manual_two();
        // DATA, a clean CLOSE and the WebSocket's end, all taken in one turn.
        let data = pattern(100 << 10);
        assert!(srv.send(DATA, 1, &data));
        assert!(srv.send(DATA, 1, b"end"));
        assert!(srv.send(CLOSE, 1, &[CLOSE_OK]));
        srv.drop_all();
        assert!(wait_for(Duration::from_secs(3), || threads.load(SeqCst) == 0));
        let c1_closed = |e: &[Event]| e.iter().any(|e| matches!(e, Event::Closed(C1, _)));
        let got = h.until(c1_closed, Duration::from_secs(3));
        let mut c1 = Vec::new();
        for e in &got {
            match e {
                Event::Data(C1, d) => c1.extend_from_slice(d),
                Event::Closed(C1, err) => assert_eq!(*err, None, "{got:?}"),
                Event::Closed(C2, err) => assert_eq!(*err, gone()),
                other => panic!("{other:?}"),
            }
        }
        assert!(got.contains(&Event::Closed(C2, gone())), "{got:?}");
        assert_eq!(c1, [&data[..], b"end"].concat());
    }

    #[test]
    fn a_closed_stream_held_past_the_websocket_end_stays_counted() {
        let (srv, mut h, threads) = manual_two();
        h.be.pause(C1);
        let data = pattern(100 << 10);
        assert!(srv.send(DATA, 1, &data));
        assert!(srv.send(CLOSE, 1, &[CLOSE_OK]));
        srv.drop_all();
        assert!(wait_for(Duration::from_secs(3), || threads.load(SeqCst) == 0));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Closed(C2, gone())]);
        // The next WebSocket counts what the paused stream still holds.
        h.be.connect(C3, SocketAddrV4::new(Ipv4Addr::new(1, 2, 3, 4), 82));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C3)]);
        assert_eq!(h.be.held(), data.len() + 5 + MESSAGE_COST);
        h.be.resume(C1);
        let mut c1 = Vec::new();
        read_to_end(&mut h, C1, &mut c1);
        assert!(c1 == data);
        assert_eq!(h.be.held(), 0);
    }

    #[test]
    fn a_paused_stream_holds_up_to_the_cap() {
        // More than the sockets on the way hold, so that the source stalls.
        const TOTAL: usize = 64 << 20;
        const FIRST: usize = 1 << 20;
        let a_data = pattern(TOTAL);
        let b_data: Vec<u8> = pattern(2 << 20).iter().map(|b| !b).collect();
        let (go_a, wait_a) = mpsc::channel();
        // B's rest is empty and its `go` gone: it ends after its 2 MiB.
        let wait_b = mpsc::channel().1;
        let written = Arc::new(AtomicUsize::new(0));
        let a_port = source(a_data.clone(), FIRST, wait_a, &written);
        let b_port = source(b_data.clone(), b_data.len(), wait_b, &Arc::default());
        let srv = WispServer::start(Mode::Proxy);
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        let ip = lookup(&mut h, "localhost");

        h.be.connect(C1, SocketAddrV4::new(ip, a_port));
        let is_a = |e: &Event| matches!(e, Event::Data(C1, _));
        let got = h.until(|e| e.iter().any(is_a), Duration::from_secs(5));
        h.be.pause(C1);
        let mut a_got = Vec::new();
        for e in got {
            match e {
                Event::Connected(C1) => {}
                Event::Data(C1, d) => a_got.extend(d),
                other => panic!("{other:?}"),
            }
        }
        // The rest of A's first MiB is read and held; A gets no Data while paused.
        let rest = FIRST - a_got.len();
        turn_until(&mut h, |be| be.held() >= rest);
        let more = turn(&mut h, Duration::from_millis(300));
        assert!(more.is_empty(), "{more:?}");
        // Below the cap, another stream flows while the paused one holds it.
        h.be.connect(C2, SocketAddrV4::new(ip, b_port));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(5));
        assert_eq!(got, [Event::Connected(C2)]);
        let mut b_got = Vec::new();
        read_to_end(&mut h, C2, &mut b_got);
        assert!(b_got == b_data, "B in order");
        let held = h.be.held();
        assert!(held >= rest && held < WAITING_MAX, "{held}");

        // The reads go on to the cap and stop there: A's source then stalls short of its end.
        go_a.send(()).unwrap();
        turn_until(&mut h, |be| be.held() >= WAITING_MAX);
        let mut last = (written.load(SeqCst), Instant::now());
        let end = Instant::now() + Duration::from_secs(10);
        while last.1.elapsed() < Duration::from_millis(300) {
            assert!(Instant::now() < end, "the source never stalled");
            let more = turn(&mut h, Duration::from_millis(20));
            assert!(more.is_empty(), "{more:?}");
            let now = written.load(SeqCst);
            if now != last.0 {
                last = (now, Instant::now());
            }
        }
        let (stopped_at, held) = (written.load(SeqCst), h.be.held());
        eprintln!("[test] the source wrote {stopped_at} more bytes; {held} wait in the backend");
        assert!(stopped_at < TOTAL - FIRST, "{stopped_at}");
        let most = WAITING_MAX + 5 + MAX_PACKET + MESSAGE_COST;
        assert!((WAITING_MAX..most).contains(&held), "{held}");

        h.be.resume(C1);
        read_to_end(&mut h, C1, &mut a_got);
        assert_eq!(a_got.len(), TOTAL);
        assert!(a_got == a_data, "A in order");
    }

    #[test]
    fn a_server_without_udp_is_logged_once() {
        let srv = WispServer::start(Mode::Proxy);
        let (mut h, lines) = backend(&srv.url, WispConfig::default());
        let to = SocketAddrV4::new(Ipv4Addr::new(192, 0, 2, 1), 53);
        h.be.udp_open(FlowId(1), to);
        h.be.udp_send(FlowId(1), b"q");
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        let invalid = NetError {
            refused: false,
            text: "wisp: invalid info".into(),
        };
        assert_eq!(got, [Event::FlowClosed(FlowId(1), Some(invalid.clone()))]);
        h.be.udp_open(FlowId(2), to);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::FlowClosed(FlowId(2), Some(invalid))]);
        let line = "[net] the wisp server refused a UDP stream; it may not carry UDP";
        assert_eq!(count(&lines, line), 1);
        assert_eq!(srv.hosts(), ["udp:192.0.2.1:53", "udp:192.0.2.1:53"]);
    }

    #[test]
    fn a_server_that_does_not_read_holds_writes_at_1_mib() {
        // Over TLS too: writes that would block, on the thread's non-blocking TLS stream.
        for mode in [Mode::Deaf, Mode::TlsDeaf] {
            let srv = WispServer::start(mode);
            let (mut h, _) = backend(&srv.url, WispConfig::default());
            h.be.connect(C1, SocketAddrV4::new(Ipv4Addr::new(1, 2, 3, 4), 80));
            let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
            assert_eq!(got, [Event::Connected(C1)], "{mode:?}");
            const TOTAL: usize = 32 << 20;
            h.be.write(C1, &vec![7; TOTAL]);
            // The thread writes what the sockets take, then nothing moves.
            let quiet = Instant::now();
            let more = h.until(
                |_| quiet.elapsed() >= Duration::from_millis(300),
                Duration::from_millis(400),
            );
            assert!(more.iter().all(|e| *e == Event::Drained(C1)), "{more:?}");
            let (queued, unsent) = (h.be.buffered(C1), h.be.unsent());
            eprintln!("[test] {mode:?}: {queued} bytes queued, {unsent} with the thread");
            assert!(unsent <= UNSENT_MAX + 5 + MAX_PACKET, "{unsent}");
            assert!(queued > 0 && queued < TOTAL, "{queued}");
        }
    }

    #[test]
    fn a_full_send_side_keeps_room_for_new_streams() {
        let srv = WispServer::start(Mode::Deaf);
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        let ip = Ipv4Addr::new(1, 2, 3, 4);
        h.be.connect(C1, SocketAddrV4::new(ip, 80));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C1)]);
        // An upload over a link that takes nothing (the kernel's buffers vary): data stops at
        // the bound.
        h.be.hold_writes(true);
        h.be.write(C1, &vec![7; 32 << 20]);
        let got = h.until(|_| true, Duration::from_secs(1));
        assert_eq!(got, [Event::Drained(C1)]);
        let (full, queued) = (h.be.unsent(), h.be.buffered(C1));
        assert!(
            (UNSENT_MAX..UNSENT_MAX + 5 + MAX_PACKET).contains(&full),
            "{full}"
        );

        // New streams still open: their CONNECTs (15 bytes each) use the room above the data.
        let to = SocketAddrV4::new(ip, 443);
        h.be.connect(C2, to);
        h.be.write(C2, b"GET");
        h.be.udp_open(FlowId(1), to);
        let got = turn(&mut h, Duration::from_millis(100));
        assert_eq!(got, [Event::Connected(C2)]);
        assert_eq!(h.be.unsent(), full + 2 * 15, "two CONNECTs, no data");
        assert_eq!((h.be.buffered(C1), h.be.buffered(C2)), (queued, 3));

        // A guest that opens and drops streams at its frame rate, TCP and UDP to new ports.
        const ROUNDS: u64 = 10_000;
        let mut rounds = Vec::new();
        for i in 0..ROUNDS {
            let (c, f) = (ConnId(100 + i), FlowId(100 + i));
            let to = SocketAddrV4::new(ip, 1000 + i as u16);
            h.be.connect(c, to);
            h.be.write(c, b"x");
            h.be.destroy(c);
            h.be.udp_open(f, to);
            h.be.udp_send(f, b"y");
            h.be.udp_close(f);
            rounds.push(h.until(|_| true, Duration::from_secs(1)));
        }
        let after = h.be.unsent();
        // The most data, the room, and the CLOSE of the last stream that opened.
        assert!(
            after <= UNSENT_MAX + 5 + MAX_PACKET + CONNECT_ROOM + 6,
            "{after}"
        );
        let err = Some(NetError {
            refused: false,
            text: "wisp: the server is not taking data".into(),
        });
        // Each stream opened (TCP: Connected; UDP: no event) or was refused with `err`.
        let mut opened = Vec::new();
        for (i, evs) in (100..).zip(&rounds) {
            let (c, f) = (ConnId(i), FlowId(i));
            let tcp = match evs.first() {
                Some(Event::Connected(x)) if *x == c => true,
                Some(Event::Closed(x, e)) if *x == c && *e == err => false,
                _ => panic!("{evs:?}"),
            };
            let udp = !evs.contains(&Event::FlowClosed(f, err.clone()));
            assert_eq!(evs.len(), 1 + usize::from(!udp), "{evs:?}");
            opened.extend([tcp, udp]);
        }
        // Once the room is used, every later stream is refused.
        let first = opened.iter().take_while(|&&ok| ok).count();
        assert!(first > 0 && first < opened.len(), "{first}");
        assert!(opened[first..].iter().all(|&ok| !ok));
        eprintln!(
            "[test] {} streams opened in the room; unsent {full}, then {after}",
            first
        );
    }

    #[test]
    fn a_waiting_stream_sends_in_turn_with_an_upload() {
        let srv = WispServer::start(Mode::Slow);
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        let ip = Ipv4Addr::new(1, 2, 3, 4);
        h.be.connect(C1, SocketAddrV4::new(ip, 80));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C1)]);
        // C1's upload fills the send side while the thread holds its writes; then C2 writes.
        h.be.hold_writes(true);
        let up = pattern(16 << 20);
        h.be.write(C1, &up);
        h.be.connect(C2, SocketAddrV4::new(ip, 443));
        h.be.write(C2, b"hello");
        let got = h.until(|_| true, Duration::from_secs(1));
        assert_eq!(got, [Event::Drained(C1), Event::Connected(C2)]);
        // C1's DATA packets handed to the thread before C2's write.
        let before = h.be.unsent() / (5 + MAX_PACKET);
        assert_eq!(before, 16);
        h.be.hold_writes(false);
        // Room comes, and C1 writes more before a turn: it waits its turn behind C2.
        assert!(wait_for(Duration::from_secs(10), || h.be.unsent() < UNSENT_MAX));
        let more = pattern(100);
        h.be.write(C1, &more);
        let up = [up, more].concat();
        let end = Instant::now() + Duration::from_secs(30);
        while srv.data_bytes() < up.len() + 5 {
            assert!(Instant::now() < end, "{} bytes", srv.data_bytes());
            let more = turn(&mut h, Duration::from_millis(20));
            assert!(
                more.iter().all(|e| matches!(e, Event::Drained(_))),
                "{more:?}"
            );
        }
        let data = srv.data();
        let at = data.iter().position(|(sid, _)| *sid == 2).unwrap();
        eprintln!(
            "[test] C2's DATA is packet {} of {}, {before} sent before it",
            at + 1,
            data.len()
        );
        assert_eq!(at, before);
        let of = |sid: u32| -> Vec<u8> {
            let mine = data.iter().filter(|(s, _)| *s == sid);
            mine.flat_map(|(_, b)| b.iter().copied()).collect()
        };
        assert!(of(1) == up, "C1 whole and in order");
        assert_eq!(of(2), b"hello");
    }

    #[test]
    fn a_refill_across_many_waiting_streams_takes_linear_time() {
        let srv = WispServer::start(Mode::Deaf);
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        let ip = Ipv4Addr::new(1, 2, 3, 4);
        h.be.connect(C1, SocketAddrV4::new(ip, 80));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C1)]);
        h.be.hold_writes(true);
        // The send side's count, set by hand: the thread writes nothing meanwhile.
        let empty = |be: &WispBackend| be.ws.as_ref().unwrap().link.unsent.store(0, SeqCst);
        const N: u64 = 50_000;
        for i in 0..N {
            empty(&h.be);
            h.be.connect(ConnId(10 + i), SocketAddrV4::new(ip, 443));
        }
        // C1's upload fills the send side; then each stream queues a byte behind it.
        empty(&h.be);
        h.be.write(C1, &vec![7; 2 << 20]);
        for i in 0..N {
            h.be.write(ConnId(10 + i), b"x");
        }
        assert_eq!(h.be.room.len() as u64, N + 1);
        // Room for all of them: one DATA each, in turn, in one refill.
        empty(&h.be);
        let t = Instant::now();
        h.be.pump_room();
        let took = t.elapsed();
        eprintln!("[test] one refill across {N} streams took {took:?}");
        assert_eq!(h.be.room.len(), 1, "C1 still waits");
        assert!(took < Duration::from_secs(1), "{took:?}");
    }

    #[test]
    fn a_closing_stream_takes_no_more_packets() {
        let srv = WispServer::start(Mode::Echo);
        let (mut h, _) = backend(&srv.url, WispConfig::default());
        let ip = lookup(&mut h, "echo.test");
        h.be.connect(C1, SocketAddrV4::new(ip, 7));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C1)]);
        h.be.pause(C1);
        // A server that repeats its CLOSE and sends more after it; C1 is stream 1.
        for _ in 0..1000 {
            h.be.packet(packet(CLOSE, 1, &[CLOSE_OK]));
            h.be.packet(packet(DATA, 1, b"late"));
            h.be.packet(packet(CONTINUE, 1, &9u32.to_le_bytes()));
        }
        assert_eq!(h.be.inbox(), 1);
        h.be.resume(C1);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Closed(C1, None)]);
        let quiet = Instant::now();
        let more = h.until(
            |_| quiet.elapsed() >= Duration::from_millis(200),
            Duration::from_millis(300),
        );
        assert!(more.is_empty(), "{more:?}");
    }

    #[test]
    fn wss_to_a_plain_server_fails_cleanly() {
        let srv = WispServer::start(Mode::Echo);
        let url = srv.url.replace("ws://", "wss://");
        let (mut h, lines) = backend(&url, WispConfig::default());
        h.be.connect(C1, SocketAddrV4::new(Ipv4Addr::new(1, 2, 3, 4), 80));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(5));
        assert!(got.len() == 1 && unavailable(&got[0]), "{got:?}");
        let off = format!("[net] wisp server {url} unavailable; guest network offline");
        assert_eq!(*lines.lock().unwrap(), [off]);
    }

    #[test]
    fn wisp_urls_take_ws_wss_http_and_https_with_a_host_and_a_port() {
        let parts = |u: &str| {
            let w = WispUrl::parse(u).unwrap_or_else(|| panic!("{u}"));
            (w.tls, w.host, w.port, w.request)
        };
        let ws = |h: &str, p, r: &str| (false, h.to_string(), p, r.to_string());
        let wss = |h: &str, p, r: &str| (true, h.to_string(), p, r.to_string());
        assert_eq!(parts("ws://h/"), ws("h", 80, "ws://h/"));
        assert_eq!(parts("ws://h"), ws("h", 80, "ws://h/"));
        assert_eq!(
            parts("wss://h:8443/w?x"),
            wss("h", 8443, "wss://h:8443/w?x")
        );
        assert_eq!(parts("http://h:81/w"), ws("h", 81, "ws://h:81/w"));
        assert_eq!(parts("https://h/"), wss("h", 443, "wss://h/"));
        assert_eq!(parts("HTTPS://h/"), wss("h", 443, "wss://h/"));
        assert_eq!(parts("WS://h/"), ws("h", 80, "ws://h/"));
        assert_eq!(parts("ws://h:/"), ws("h", 80, "ws://h:/"));
        assert_eq!(parts("ws://[::1]:9/"), ws("::1", 9, "ws://[::1]:9/"));
        assert_eq!(parts("ws://u:p@h:1/"), ws("h", 1, "ws://u:p@h:1/"));
        assert_eq!(parts("ws://h:65535/"), ws("h", 65535, "ws://h:65535/"));
        let bad = [
            "",
            "h",
            "ws:h",
            "ftp://h/",
            "wsx://h",
            "ws://",
            "ws:///",
            "ws://:80/",
            "ws://h:99999/",
            "ws://h:x/",
            "ws://h:+80/",
        ];
        for u in bad {
            assert!(WispUrl::parse(u).is_none(), "{u}");
        }
    }

    #[test]
    fn an_http_url_is_a_ws_url() {
        let srv = WispServer::start(Mode::Echo);
        let url = srv.url.replace("ws://", "http://");
        let (mut h, lines) = backend(&url, WispConfig::default());
        let ip = lookup(&mut h, "echo.test");
        h.be.connect(C1, SocketAddrV4::new(ip, 7));
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(3));
        assert_eq!(got, [Event::Connected(C1)]);
        h.be.write(C1, b"bye");
        let closed = |e: &Event| matches!(e, Event::Closed(..));
        let got = h.until(|e| e.iter().any(closed), Duration::from_secs(3));
        let want = [Event::Data(C1, b"bye".to_vec()), Event::Closed(C1, None)];
        assert_eq!(
            got.iter()
                .filter(|e| **e != Event::Drained(C1))
                .collect::<Vec<_>>(),
            want.iter().collect::<Vec<_>>()
        );
        let up = format!("[net] wisp connected: {url} (");
        assert!(lines.lock().unwrap().iter().any(|l| l.starts_with(&up)));
    }

    #[test]
    fn a_wss_server_carries_the_streams_both_ways() {
        let srv = WispServer::start(Mode::TlsEcho);
        assert!(srv.url.starts_with("wss://127.0.0.1:"), "{}", srv.url);
        let (mut h, lines) = backend(&srv.url, WispConfig::default());
        let ip = lookup(&mut h, "echo.test");
        let to = SocketAddrV4::new(ip, 7);
        h.be.connect(C1, to);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(5));
        assert_eq!(got, [Event::Connected(C1)]);
        let up = format!("[net] wisp connected: {} (", srv.url);
        let up = lines.lock().unwrap().iter().any(|l| l.starts_with(&up));
        assert!(up, "{lines:?}");
        // 2 MiB each way in 64 KiB packets, each over several TLS records; "bye" ends it.
        let data = pattern(2 << 20);
        h.be.write(C1, &data);
        h.be.write(C1, b"bye");
        let (mut back, mut closed) = (Vec::new(), None);
        let end = Instant::now() + Duration::from_secs(30);
        while closed.is_none() {
            let left = end.saturating_duration_since(Instant::now());
            for e in h.until(|e| !e.is_empty(), left) {
                match e {
                    Event::Data(C1, d) => back.extend(d),
                    Event::Drained(C1) => {}
                    Event::Closed(C1, err) => closed = Some(err),
                    other => panic!("{other:?}"),
                }
            }
        }
        assert_eq!(closed, Some(None));
        assert_eq!(back.len(), data.len() + 3);
        assert!(
            back[..data.len()] == data[..] && back.ends_with(b"bye"),
            "in order"
        );
        assert_eq!(srv.packets(), 33);

        h.be.udp_open(FlowId(1), SocketAddrV4::new(ip, 4242));
        h.be.udp_send(FlowId(1), b"u");
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(5));
        assert_eq!(got, [Event::Datagram(FlowId(1), b"u".to_vec())]);
        h.be.connect(C2, to);
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(5));
        assert_eq!(got, [Event::Connected(C2)]);
        h.be.destroy(C2);
        h.be.udp_close(FlowId(1));
        assert!(wait_for(Duration::from_secs(3), || srv.closes() == 2));
        let hosts = ["echo.test:7", "udp:echo.test:4242", "echo.test:7"];
        assert_eq!(srv.hosts(), hosts);
        assert_eq!(srv.connections(), 1);
    }

    #[test]
    fn a_fast_proxied_server_reaches_the_guest_in_order() {
        // 8 MiB at once to a guest with a 16 KiB window: the stack pauses the stream many times.
        let data = pattern(8 << 20);
        let sent = data.clone();
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = l.local_addr().unwrap().port();
        thread::spawn(move || {
            if let Ok((mut c, _)) = l.accept() {
                let _ = c.write_all(&sent);
            }
        });
        let srv = WispServer::start(Mode::Proxy);
        let mut h = LoopHarness::start(NetBackendKind::Wisp(srv.url.clone()), policy(&srv.url));
        let ip = guest_lookup(&mut h, "localhost");
        let mut g = Guest::connect(&mut h, 40004, (ip, port), &MSS);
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
        assert_eq!(srv.hosts(), [format!("localhost:{port}")]);
    }

    #[test]
    fn stopping_the_loop_ends_the_websocket_thread() {
        let srv = WispServer::start(Mode::Echo);
        let (log, lines) = collector();
        let threads = Arc::new(Mutex::new(None));
        let (url, t, be_log) = (srv.url.clone(), threads.clone(), log.clone());
        let make = move |_, sink| {
            let be = WispBackend::new(&url, sink, be_log, WispConfig::default());
            *t.lock().unwrap() = Some(be.threads());
            Ok(Box::new(be) as Box<dyn LoopBackend>)
        };
        let cfg = StackConfig {
            mac: DEFAULT_MAC,
            mtu: None,
            policy: policy(&srv.url),
            seed: 1,
        };
        let (lp, shared) = Loop::with_backend(cfg, Control::new(), make, log).unwrap();
        let threads = threads.lock().unwrap().take().unwrap();
        let mut handle = netloop::start(lp).unwrap();
        shared.queue_tx(udp(4000, Ipv4Addr::new(192, 0, 2, 1), 9, b"x"));
        let up = wait_for(Duration::from_secs(3), || {
            lines
                .lock()
                .unwrap()
                .iter()
                .any(|l| l.starts_with("[net] wisp connected: "))
        });
        assert!(up, "{lines:?}");
        assert_eq!(threads.load(SeqCst), 1);
        let t = Instant::now();
        handle.stop();
        assert!(t.elapsed() < Duration::from_secs(2), "{:?}", t.elapsed());
        let ended = wait_for(Duration::from_secs(2), || threads.load(SeqCst) == 0);
        assert!(ended, "the WebSocket thread still runs");
        assert!(
            !lines.lock().unwrap().iter().any(|l| l.contains("closed")),
            "{lines:?}"
        );
    }
}
