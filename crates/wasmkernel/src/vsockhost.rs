// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The host end of the vsock protocol (Node's VsockHost in js/core/vsock.ts) as a pure state
//! machine: packets in and out, events for the caller, a clock passed in; no I/O of its own.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::time::{Duration, Instant};

use serde_json::{Map, Value};

use crate::disk::Log;
use crate::limits::ChannelLimits;

pub(crate) const HOST_CID: u64 = 2;
pub(crate) const GUEST_CID: u64 = 3;
pub(crate) const HEADER: usize = 44;
/// The kernel's largest packet payload.
pub(crate) const MAX_PAYLOAD: usize = 65_536;
/// The payload per packet before the kernel's driver tells its limit.
pub(crate) const EARLY_PAYLOAD: usize = 16_384;
pub(crate) const TYPE_STREAM: u16 = 1;
pub(crate) const OP_REQUEST: u16 = 1;
pub(crate) const OP_RESPONSE: u16 = 2;
pub(crate) const OP_RST: u16 = 3;
pub(crate) const OP_SHUTDOWN: u16 = 4;
pub(crate) const OP_RW: u16 = 5;
pub(crate) const OP_CREDIT_UPDATE: u16 = 6;
pub(crate) const OP_CREDIT_REQUEST: u16 = 7;
/// SHUTDOWN flags: the sender will receive no more, send no more.
pub(crate) const SHUT_RCV: u32 = 1;
pub(crate) const SHUT_SEND: u32 = 2;
/// Ports from here up are the host's for `connect`.
pub(crate) const FIRST_HOST_PORT: u32 = 49_152;
pub(crate) const CONNECT_TIMEOUT: Duration = Duration::from_secs(10);
/// While the guest's credit stays exhausted, how often CREDIT_REQUEST goes out again.
pub(crate) const CREDIT_RETRY: Duration = Duration::from_millis(500);
/// How long after a full shutdown the guest gets to answer with RST (Linux's VSOCK_CLOSE_TIMEOUT).
pub(crate) const CLOSE_WAIT: Duration = Duration::from_secs(8);

/// The highest port; 2^32 - 1 is VMADDR_PORT_ANY.
const LAST_PORT: u32 = 0xffff_fffe;

/// The order in which a connection's owed control packets go out.
const OWED_ORDER: [u16; 6] = [
    OP_RST,
    OP_REQUEST,
    OP_RESPONSE,
    OP_CREDIT_UPDATE,
    OP_SHUTDOWN,
    OP_CREDIT_REQUEST,
];

/// A packet header (Appendix A); `len` is the payload's size.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Header {
    pub src_cid: u64,
    pub dst_cid: u64,
    pub src_port: u32,
    pub dst_port: u32,
    pub len: u32,
    pub kind: u16,
    pub op: u16,
    pub flags: u32,
    pub buf_alloc: u32,
    pub fwd_cnt: u32,
}

/// The header at the start of `pkt`; None when it is shorter than a header.
pub(crate) fn decode_header(pkt: &[u8]) -> Option<Header> {
    let b: &[u8; HEADER] = pkt.get(..HEADER)?.try_into().ok()?;
    let u16_at = |i: usize| u16::from_le_bytes([b[i], b[i + 1]]);
    let u32_at = |i: usize| u32::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]]);
    let u64_at = |i: usize| u64::from(u32_at(i)) | u64::from(u32_at(i + 4)) << 32;
    Some(Header {
        src_cid: u64_at(0),
        dst_cid: u64_at(8),
        src_port: u32_at(16),
        dst_port: u32_at(20),
        len: u32_at(24),
        kind: u16_at(28),
        op: u16_at(30),
        flags: u32_at(32),
        buf_alloc: u32_at(36),
        fwd_cnt: u32_at(40),
    })
}

/// A packet of `h` and `payload`; the header's `len` is the payload's size, whatever `h.len` says.
pub(crate) fn encode_packet(h: &Header, payload: &[u8]) -> Vec<u8> {
    let mut p = Vec::with_capacity(HEADER + payload.len());
    p.extend_from_slice(&h.src_cid.to_le_bytes());
    p.extend_from_slice(&h.dst_cid.to_le_bytes());
    p.extend_from_slice(&h.src_port.to_le_bytes());
    p.extend_from_slice(&h.dst_port.to_le_bytes());
    p.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    p.extend_from_slice(&h.kind.to_le_bytes());
    p.extend_from_slice(&h.op.to_le_bytes());
    p.extend_from_slice(&h.flags.to_le_bytes());
    p.extend_from_slice(&h.buf_alloc.to_le_bytes());
    p.extend_from_slice(&h.fwd_cnt.to_le_bytes());
    p.extend_from_slice(payload);
    p
}

/// A connection, numbered from 1; never reused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ConnId(pub u64);

/// The errno names of Node's VsockError codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VsockCode {
    Econnrefused,
    Etimedout,
    Econnaborted,
    Econnreset,
    Epipe,
    Eaddrinuse,
    Einval,
    Enobufs,
    /// The machine has no vsock device.
    Enodev,
}

impl VsockCode {
    /// The errno name, as Node's `VsockError.code`.
    pub fn name(&self) -> &'static str {
        match self {
            VsockCode::Econnrefused => "ECONNREFUSED",
            VsockCode::Etimedout => "ETIMEDOUT",
            VsockCode::Econnaborted => "ECONNABORTED",
            VsockCode::Econnreset => "ECONNRESET",
            VsockCode::Epipe => "EPIPE",
            VsockCode::Eaddrinuse => "EADDRINUSE",
            VsockCode::Einval => "EINVAL",
            VsockCode::Enobufs => "ENOBUFS",
            VsockCode::Enodev => "ENODEV",
        }
    }
}

/// A failure of the raw vsock API.
#[derive(Clone, Debug, PartialEq)]
pub struct VsockError {
    pub code: VsockCode,
    pub message: String,
}

impl std::fmt::Display for VsockError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for VsockError {}

impl VsockError {
    pub(crate) fn new(code: VsockCode, message: impl Into<String>) -> VsockError {
        VsockError {
            code,
            message: message.into(),
        }
    }
}

/// What the host has to tell its caller.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Event {
    /// A guest connection waits for `accept` on this port.
    Incoming(u32),
    Established(ConnId),
    ConnectFailed(ConnId, VsockError),
    /// Bytes landed in an empty buffer, or the guest's end of file did.
    Readable(ConnId),
    /// A write that stopped for credit or budget can go on, or will find its error.
    Writable(ConnId),
    Closed(ConnId),
}

/// What a read finds.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Got {
    Bytes(Vec<u8>),
    Wait,
    Eof,
    Reset(VsockError),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum ConnState {
    Connecting,
    Established,
    Closing,
    Closed,
}

impl ConnState {
    /// Node's word for the state.
    fn word(self) -> &'static str {
        match self {
            ConnState::Connecting => "connecting",
            ConnState::Established => "established",
            ConnState::Closing => "closing",
            ConnState::Closed => "closed",
        }
    }
}

/// A connection a snapshot keeps: its ports and credit counters (Node's VsockConnSnapshot).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ConnSave {
    pub local_port: u32,
    pub remote_port: u32,
    pub rx_cnt: u32,
    pub fwd_cnt: u32,
    pub sent_fwd: u32,
    pub peer_buf_alloc: u32,
    pub peer_fwd_cnt: u32,
    pub tx_cnt: u32,
}

/// Node's keys of a saved connection, in its order.
pub(crate) const CONN_KEYS: [&str; 8] = [
    "localPort",
    "remotePort",
    "rxCnt",
    "fwdCnt",
    "sentFwd",
    "peerBufAlloc",
    "peerFwdCnt",
    "txCnt",
];

impl ConnSave {
    fn values(&self) -> [u32; 8] {
        [
            self.local_port,
            self.remote_port,
            self.rx_cnt,
            self.fwd_cnt,
            self.sent_fwd,
            self.peer_buf_alloc,
            self.peer_fwd_cnt,
            self.tx_cnt,
        ]
    }

    /// Node's JSON: the eight counters under its keys.
    pub(crate) fn to_json(&self) -> Value {
        let mut m = Map::new();
        for (k, v) in CONN_KEYS.iter().zip(self.values()) {
            m.insert((*k).to_string(), v.into());
        }
        Value::Object(m)
    }

    /// From Node's JSON; each of the eight must be a whole number below 2^32.
    pub(crate) fn from_json(v: &Value) -> Result<ConnSave, String> {
        let mut n = [0u32; 8];
        for (k, slot) in CONN_KEYS.iter().zip(&mut n) {
            *slot = v
                .get(k)
                .and_then(Value::as_u64)
                .and_then(|x| u32::try_from(x).ok())
                .ok_or_else(|| format!("{k}: not a number from 0 to 2^32 - 1"))?;
        }
        let [
            local_port,
            remote_port,
            rx_cnt,
            fwd_cnt,
            sent_fwd,
            peer_buf_alloc,
            peer_fwd_cnt,
            tx_cnt,
        ] = n;
        Ok(ConnSave {
            local_port,
            remote_port,
            rx_cnt,
            fwd_cnt,
            sent_fwd,
            peer_buf_alloc,
            peer_fwd_cnt,
            tx_cnt,
        })
    }
}

/// Node's VsockStats; `open` is the connection cap's count (`conn_count`).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct HostStats {
    pub open: u64,
    pub accepted: u64,
    pub connected: u64,
    pub refused: u64,
    pub resets: u64,
    pub bytes_in: u64,
    pub bytes_out: u64,
    pub violations: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Timer {
    Connect,
    Credit,
    Close,
}

/// One connection; a closed one keeps its record (and the bytes the guest sent before its end).
struct Conn {
    local: u32,
    remote: u32,
    state: ConnState,
    rx: VecDeque<u8>,
    rx_cnt: u32,
    fwd_cnt: u32,
    /// The fwd_cnt the guest was told last.
    sent_fwd: u32,
    peer_buf_alloc: u32,
    peer_fwd_cnt: u32,
    tx_cnt: u32,
    /// A write met no credit: CREDIT_REQUEST is out or owed, and Writable follows the credit.
    stalled: bool,
    /// Control packets owed for lack of budget, a bit per op.
    owed: u8,
    /// The SHUTDOWN flags sent or owed so far.
    shut_sent: u32,
    peer_shut_send: bool,
    peer_shut_rcv: bool,
    /// The reader saw its end or stopped reading: later guest bytes count as read and go.
    read_done: bool,
    /// The reader's end, when it was an error.
    read_err: Option<VsockError>,
    /// The user let go; the record stays only while it owes a packet.
    released: bool,
    /// A connect's timeout, for its message.
    timeout: Duration,
    connect_at: Option<Instant>,
    retry_at: Option<Instant>,
    close_at: Option<Instant>,
    reset: Option<VsockError>,
}

/// The flag of an owed control packet; 0 for an op that is never owed.
fn bit(op: u16) -> u8 {
    match op {
        OP_RST => 1,
        OP_REQUEST => 1 << 1,
        OP_RESPONSE => 1 << 2,
        OP_CREDIT_UPDATE => 1 << 3,
        OP_SHUTDOWN => 1 << 4,
        OP_CREDIT_REQUEST => 1 << 5,
        _ => 0,
    }
}

impl Conn {
    fn new(local: u32, remote: u32, state: ConnState) -> Conn {
        Conn {
            local,
            remote,
            state,
            rx: VecDeque::new(),
            rx_cnt: 0,
            fwd_cnt: 0,
            sent_fwd: 0,
            peer_buf_alloc: 0,
            peer_fwd_cnt: 0,
            tx_cnt: 0,
            stalled: false,
            owed: 0,
            shut_sent: 0,
            peer_shut_send: false,
            peer_shut_rcv: false,
            read_done: false,
            read_err: None,
            released: false,
            timeout: CONNECT_TIMEOUT,
            connect_at: None,
            retry_at: None,
            close_at: None,
            reset: None,
        }
    }

    /// Bytes the guest can take now; below 0 when it shrank its buffer.
    fn credit(&self) -> i64 {
        i64::from(self.peer_buf_alloc) - i64::from(self.tx_cnt.wrapping_sub(self.peer_fwd_cnt))
    }

    /// One flag per kind; an owed RST replaces every other.
    fn owe(&mut self, op: u16) {
        if op == OP_RST {
            self.owed = bit(OP_RST);
        } else if self.owed & bit(OP_RST) == 0 {
            self.owed |= bit(op);
        }
    }

    /// The header of a packet on this connection; the guest is told `fwd_cnt` with it.
    fn header(&mut self, op: u16, guest_cid: u64, buf_alloc: u32) -> Header {
        self.sent_fwd = self.fwd_cnt;
        Header {
            src_cid: HOST_CID,
            dst_cid: guest_cid,
            src_port: self.local,
            dst_port: self.remote,
            len: 0,
            kind: TYPE_STREAM,
            op,
            flags: if op == OP_SHUTDOWN { self.shut_sent } else { 0 },
            buf_alloc,
            fwd_cnt: self.fwd_cnt,
        }
    }

    fn timer(&mut self, t: Timer) -> &mut Option<Instant> {
        match t {
            Timer::Connect => &mut self.connect_at,
            Timer::Credit => &mut self.retry_at,
            Timer::Close => &mut self.close_at,
        }
    }
}

fn check_port(port: u32) -> Result<(), VsockError> {
    if port > LAST_PORT {
        return Err(VsockError::new(
            VsockCode::Einval,
            format!("vsock port {port}: not a port (0 to 2^32 - 2)"),
        ));
    }
    Ok(())
}

fn after(port: u32) -> u32 {
    if port >= LAST_PORT {
        FIRST_HOST_PORT
    } else {
        port + 1
    }
}

/// A reset by the host; an id the host does not know answers the same.
fn host_reset() -> VsockError {
    VsockError::new(VsockCode::Econnreset, "the connection was reset")
}

/// The host's end (CID 2): give it the guest's packets, take the packets for the guest.
pub(crate) struct VsockHost {
    limits: ChannelLimits,
    log: Log,
    guest_cid: u64,
    max_payload: usize,
    conns: BTreeMap<ConnId, Conn>,
    /// Connections not closed, by (host port, guest port).
    by_ports: BTreeMap<(u32, u32), ConnId>,
    /// Listening ports and the connections that wait for `accept` there, oldest first.
    listeners: HashMap<u32, VecDeque<ConnId>>,
    next_port: u32,
    last_id: u64,
    out: Vec<Vec<u8>>,
    events: Vec<Event>,
    budget: usize,
    /// Connections that owe control packets.
    owed: BTreeSet<ConnId>,
    /// Connections whose write met no budget: Writable when it returns.
    starved: BTreeSet<ConnId>,
    timers: BTreeSet<(Instant, ConnId, Timer)>,
    stats: HostStats,
    /// Why the kernel's end is gone (`shutdown`).
    down: Option<String>,
}

impl VsockHost {
    /// With `limits` clamped; the budget is 0 until `set_budget`.
    pub(crate) fn new(limits: &ChannelLimits, log: Log) -> VsockHost {
        VsockHost {
            limits: limits.clamped(),
            log,
            guest_cid: GUEST_CID,
            max_payload: EARLY_PAYLOAD,
            conns: BTreeMap::new(),
            by_ports: BTreeMap::new(),
            listeners: HashMap::new(),
            next_port: FIRST_HOST_PORT,
            last_id: 0,
            out: Vec::new(),
            events: Vec::new(),
            budget: 0,
            owed: BTreeSet::new(),
            starved: BTreeSet::new(),
            timers: BTreeSet::new(),
            stats: HostStats::default(),
            down: None,
        }
    }

    /// A restored kernel may still hold the snapshot host's sockets on the first ports, and their
    /// late packets would hit new connections there: connects go from the port `random` picks.
    pub(crate) fn restored(&mut self, random: u32) {
        self.next_port = FIRST_HOST_PORT + random % (LAST_PORT - FIRST_HOST_PORT);
    }

    /// The kernel's driver started: its CID, and the largest packet it takes.
    pub(crate) fn device_ready(&mut self, guest_cid: u32, rx_max: u32) {
        self.guest_cid = u64::from(guest_cid);
        if rx_max as usize > HEADER {
            self.max_payload = (rx_max as usize - HEADER).min(MAX_PAYLOAD);
        }
    }

    #[cfg(test)]
    pub(crate) fn max_payload(&self) -> usize {
        self.max_payload
    }

    /// Free bytes of the to-guest queue: owed packets go out, then starved writers hear of it.
    pub(crate) fn set_budget(&mut self, bytes: usize, now: Instant) {
        self.budget = bytes;
        let owed: Vec<ConnId> = self.owed.iter().copied().collect();
        for id in owed {
            if self.budget == 0 {
                return;
            }
            self.pay(id, now);
        }
        if self.budget == 0 {
            return;
        }
        for id in std::mem::take(&mut self.starved) {
            if self.state(id) == ConnState::Established {
                self.events.push(Event::Writable(id));
            }
        }
    }

    pub(crate) fn budget(&self) -> usize {
        self.budget
    }

    /// One packet from the guest; the caller gives one only while `budget() > 0`.
    pub(crate) fn input(&mut self, pkt: &[u8], now: Instant) {
        if self.down.is_some() {
            return;
        }
        let Some(h) = decode_header(pkt) else {
            self.stats.violations += 1;
            return;
        };
        let payload = &pkt[HEADER..];
        if h.dst_cid != HOST_CID || h.len as usize != payload.len() {
            self.stats.violations += 1;
            return;
        }
        if h.kind != TYPE_STREAM {
            self.stats.violations += 1;
            self.refuse(&h);
            return;
        }
        if let Some(&id) = self.by_ports.get(&(h.dst_port, h.src_port)) {
            if h.op == OP_REQUEST {
                self.reset_conn(id);
            } else {
                self.receive(id, &h, payload, now);
            }
            return;
        }
        if h.op != OP_REQUEST {
            self.refuse(&h);
            return;
        }
        let full = match self.listeners.get(&h.dst_port) {
            None => true,
            Some(waiting) => {
                waiting.len() >= self.limits.backlog
                    || self.port_conns(h.dst_port) >= self.limits.conns_per_listener
                    || self.conn_count() >= self.limits.conns
            }
        };
        if full {
            self.stats.refused += 1;
            self.refuse(&h);
            return;
        }
        let id = self.add_conn(h.dst_port, h.src_port, ConnState::Established);
        if let Some(c) = self.conns.get_mut(&id) {
            c.peer_buf_alloc = h.buf_alloc;
            c.peer_fwd_cnt = h.fwd_cnt;
        }
        self.stats.accepted += 1;
        self.send(id, OP_RESPONSE);
        if let Some(waiting) = self.listeners.get_mut(&h.dst_port) {
            waiting.push_back(id);
        }
        self.events.push(Event::Incoming(h.dst_port));
    }

    /// The packets for the guest, in order.
    pub(crate) fn take_packets(&mut self) -> Vec<Vec<u8>> {
        std::mem::take(&mut self.out)
    }

    pub(crate) fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }

    /// Runs every timer due at `now`.
    pub(crate) fn on_timer(&mut self, now: Instant) {
        while let Some(&(at, id, t)) = self.timers.first() {
            if at > now {
                break;
            }
            self.timers.pop_first();
            if let Some(c) = self.conns.get_mut(&id) {
                *c.timer(t) = None;
            }
            match t {
                Timer::Connect => self.connect_timed_out(id),
                Timer::Credit => self.credit_retry(id, now),
                Timer::Close => {
                    if self.conns.get(&id).map(|c| c.state) == Some(ConnState::Closing) {
                        self.reset_conn(id);
                    }
                }
            }
        }
    }

    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        self.timers.first().map(|&(at, ..)| at)
    }

    pub(crate) fn listen(&mut self, port: u32) -> Result<(), VsockError> {
        check_port(port)?;
        self.check_up()?;
        if self.listeners.contains_key(&port) {
            return Err(VsockError::new(
                VsockCode::Eaddrinuse,
                format!("vsock port {port} is already listening"),
            ));
        }
        self.listeners.insert(port, VecDeque::new());
        Ok(())
    }

    /// Stops listening on `port`; the connections that wait for `accept` there are reset and
    /// released, since nobody took them.
    pub(crate) fn unlisten(&mut self, port: u32) {
        for id in self.listeners.remove(&port).unwrap_or_default() {
            self.reset_conn(id);
            self.release(id);
        }
    }

    /// The oldest connection that waits on `port`.
    pub(crate) fn accept(&mut self, port: u32) -> Option<ConnId> {
        self.listeners.get_mut(&port)?.pop_front()
    }

    /// Sends REQUEST from the next free host port; Established or ConnectFailed follows.
    pub(crate) fn connect(
        &mut self,
        port: u32,
        timeout: Duration,
        now: Instant,
    ) -> Result<ConnId, VsockError> {
        check_port(port)?;
        self.check_up()?;
        if self.conn_count() >= self.limits.conns {
            return Err(VsockError::new(
                VsockCode::Enobufs,
                format!(
                    "vsock connect to port {port}: the limit of {} connections is reached",
                    self.limits.conns
                ),
            ));
        }
        let mut local = self.next_port;
        while self.listeners.contains_key(&local) || self.by_ports.contains_key(&(local, port)) {
            local = after(local);
        }
        self.next_port = after(local);
        let id = self.add_conn(local, port, ConnState::Connecting);
        if let Some(c) = self.conns.get_mut(&id) {
            c.timeout = timeout;
        }
        // A timeout past the clock's range never ends.
        if let Some(at) = now.checked_add(timeout) {
            self.arm(id, Timer::Connect, at);
        }
        self.send(id, OP_REQUEST);
        Ok(id)
    }

    /// (host port, guest port).
    pub(crate) fn ports(&self, id: ConnId) -> Option<(u32, u32)> {
        self.held(id).map(|c| (c.local, c.remote))
    }

    /// Closed for an id the host does not know.
    pub(crate) fn state(&self, id: ConnId) -> ConnState {
        self.held(id).map_or(ConnState::Closed, |c| c.state)
    }

    /// What ended the connection: a reset or the kernel's exit; None while open or after an
    /// orderly end.
    pub(crate) fn reset_error(&self, id: ConnId) -> Option<VsockError> {
        self.held(id).and_then(|c| c.reset.clone())
    }

    #[cfg(test)]
    pub(crate) fn readable(&self, id: ConnId) -> usize {
        self.held(id).map_or(0, |c| c.rx.len())
    }

    /// At most `max` unread bytes; only what is taken here gives the guest credit again.
    pub(crate) fn read(&mut self, id: ConnId, max: usize, now: Instant) -> Got {
        let Some(c) = self.held_mut(id) else {
            return Got::Reset(host_reset());
        };
        if c.rx.is_empty() {
            if !c.read_done {
                if !c.peer_shut_send && c.state != ConnState::Closed {
                    return Got::Wait;
                }
                // After the data: EOF, unless a reset came before the guest's SEND shutdown.
                c.read_done = true;
                if !c.peer_shut_send {
                    c.read_err = c.reset.clone();
                }
                let end = c.read_err.clone();
                self.maybe_finish(id, now);
                return end.map_or(Got::Eof, Got::Reset);
            }
            return c.read_err.clone().map_or(Got::Eof, Got::Reset);
        }
        let n = max.min(c.rx.len());
        let (a, b) = c.rx.as_slices();
        let k = a.len().min(n);
        let mut bytes = Vec::with_capacity(n);
        bytes.extend_from_slice(&a[..k]);
        bytes.extend_from_slice(&b[..n - k]);
        c.rx.drain(..n);
        self.consume(id, n);
        Got::Bytes(bytes)
    }

    /// Sends what the guest's credit and the budget let go now; returns how many bytes that is.
    pub(crate) fn write(
        &mut self,
        id: ConnId,
        data: &[u8],
        now: Instant,
    ) -> Result<usize, VsockError> {
        let Some(c) = self.held(id) else {
            return Err(host_reset());
        };
        if let Some(e) = &c.reset {
            return Err(e.clone());
        }
        if c.peer_shut_rcv {
            return Err(VsockError::new(
                VsockCode::Epipe,
                "the guest shut down its receiving side",
            ));
        }
        if c.state == ConnState::Closed || c.shut_sent & SHUT_SEND != 0 {
            return Err(VsockError::new(
                VsockCode::Epipe,
                "the connection is closed",
            ));
        }
        if c.state == ConnState::Connecting {
            return Ok(0);
        }
        let mut taken = 0;
        while taken < data.len() {
            let Some(c) = self.conns.get_mut(&id) else {
                break;
            };
            let credit = c.credit();
            if credit <= 0 {
                if !c.stalled {
                    c.stalled = true;
                    self.ask_credit(id, now);
                }
                break;
            }
            if self.budget == 0 {
                self.starved.insert(id);
                break;
            }
            let n = (data.len() - taken)
                .min(self.max_payload)
                .min(credit as usize);
            let h = c.header(OP_RW, self.guest_cid, self.limits.vsock_buffer);
            c.tx_cnt = c.tx_cnt.wrapping_add(n as u32);
            self.stats.bytes_out += n as u64;
            self.push(encode_packet(&h, &data[taken..taken + n]));
            taken += n;
        }
        Ok(taken)
    }

    /// The writer is done: SHUTDOWN(SEND) with the flags sent before; while connecting, a reset.
    pub(crate) fn shutdown_write(&mut self, id: ConnId, now: Instant) {
        if self.held(id).is_some() {
            self.stop_writer(id, false);
            self.shut(id, SHUT_SEND, now);
        }
    }

    /// Node's cancel of the reader: what is unread and what comes counts as read and goes.
    pub(crate) fn stop_reading(&mut self, id: ConnId, now: Instant) {
        let Some(c) = self.held_mut(id) else {
            return;
        };
        if c.read_done {
            return;
        }
        self.drop_unread(id);
        self.shut(id, SHUT_RCV, now);
    }

    /// Both ways, in order: unread bytes go, SHUTDOWN(RCV|SEND), then the wait for the guest's RST.
    pub(crate) fn close(&mut self, id: ConnId, now: Instant) {
        let Some(c) = self.held(id) else {
            return;
        };
        if c.state == ConnState::Closed {
            return;
        }
        if !c.read_done {
            self.drop_unread(id);
        }
        self.stop_writer(id, false);
        self.shut(id, SHUT_RCV | SHUT_SEND, now);
    }

    /// RST now; unread bytes go and the reader gets the reset at once.
    pub(crate) fn reset(&mut self, id: ConnId, _now: Instant) {
        if self.held(id).is_some() {
            self.reset_conn(id);
        }
    }

    /// The user is done with `id`; one not closed yet is reset first, and the record goes once
    /// it owes nothing.
    pub(crate) fn release(&mut self, id: ConnId) {
        let Some(c) = self.held(id) else {
            return;
        };
        let local = c.local;
        if c.state != ConnState::Closed {
            self.reset_conn(id);
        }
        if let Some(waiting) = self.listeners.get_mut(&local) {
            waiting.retain(|&w| w != id);
        }
        if let Some(c) = self.conns.get_mut(&id) {
            c.released = true;
            c.rx = VecDeque::new();
        }
        self.forget_if_done(id);
    }

    /// The kernel exited: every connection ends with ECONNABORTED and `reason`, nothing more goes
    /// out, and input is ignored.
    pub(crate) fn shutdown(&mut self, reason: &str) {
        if self.down.is_some() {
            return;
        }
        self.down = Some(reason.to_string());
        let aborted = VsockError::new(VsockCode::Econnaborted, reason);
        let mut open: Vec<ConnId> = self.by_ports.values().copied().collect();
        open.sort();
        for id in open {
            if self.state(id) == ConnState::Connecting {
                self.events.push(Event::ConnectFailed(id, aborted.clone()));
            }
            self.end(id, Some(aborted.clone()), true);
        }
        self.listeners.clear();
        for id in std::mem::take(&mut self.owed) {
            if let Some(c) = self.conns.get_mut(&id) {
                c.owed = 0;
            }
            self.forget_if_done(id);
        }
        self.starved.clear();
        self.timers.clear();
        self.out.clear();
    }

    pub(crate) fn stats(&self) -> HostStats {
        HostStats {
            open: self.conn_count() as u64,
            ..self.stats
        }
    }

    /// The connection cap's count: connections not closed, and closed ones that still owe a packet.
    pub(crate) fn conn_count(&self) -> usize {
        let owing = self
            .owed
            .iter()
            .filter(|id| {
                self.conns
                    .get(id)
                    .is_some_and(|c| c.state == ConnState::Closed)
            })
            .count();
        self.by_ports.len() + owing
    }

    /// A snapshot keeps `id`: its counters, or why not now (Node's saveState): "the connection is
    /// S", "data on the way" or "a shutdown on the way".
    pub(crate) fn save_conn(&self, id: ConnId) -> Result<ConnSave, String> {
        let Some(c) = self.held(id) else {
            return Err("the connection is closed".into());
        };
        if c.state != ConnState::Established {
            return Err(format!("the connection is {}", c.state.word()));
        }
        // Node's pending writes are here a stalled or starved writer; an owed packet is one
        // Node would have queued for the guest already.
        let owed = c.owed & !bit(OP_SHUTDOWN) != 0;
        if !c.rx.is_empty() || c.stalled || self.starved.contains(&id) || owed {
            return Err("data on the way".into());
        }
        if c.shut_sent != 0 || c.peer_shut_send || c.peer_shut_rcv {
            return Err("a shutdown on the way".into());
        }
        Ok(ConnSave {
            local_port: c.local,
            remote_port: c.remote,
            rx_cnt: c.rx_cnt,
            fwd_cnt: c.fwd_cnt,
            sent_fwd: c.sent_fwd,
            peer_buf_alloc: c.peer_buf_alloc,
            peer_fwd_cnt: c.peer_fwd_cnt,
            tx_cnt: c.tx_cnt,
        })
    }

    /// A restore, before the kernel runs: takes over a connection the snapshot kept, established
    /// with its counters (Node's adopt).
    pub(crate) fn adopt(&mut self, s: &ConnSave) -> Result<ConnId, VsockError> {
        self.check_up()?;
        if self.by_ports.contains_key(&(s.local_port, s.remote_port)) {
            return Err(VsockError::new(
                VsockCode::Eaddrinuse,
                format!("vsock connection {}:{} exists", s.local_port, s.remote_port),
            ));
        }
        let id = self.add_conn(s.local_port, s.remote_port, ConnState::Established);
        if let Some(c) = self.conns.get_mut(&id) {
            c.rx_cnt = s.rx_cnt;
            c.fwd_cnt = s.fwd_cnt;
            c.sent_fwd = s.sent_fwd;
            c.peer_buf_alloc = s.peer_buf_alloc;
            c.peer_fwd_cnt = s.peer_fwd_cnt;
            c.tx_cnt = s.tx_cnt;
        }
        Ok(id)
    }

    /// (guest port, host port) of every connection not closed: across a JIT reset the host's end
    /// goes on, so the kernel keeps them all.
    pub(crate) fn established(&self) -> Vec<(u32, u32)> {
        self.by_ports
            .keys()
            .map(|&(local, remote)| (remote, local))
            .collect()
    }

    /// The record of `id` while its user holds it.
    fn held(&self, id: ConnId) -> Option<&Conn> {
        self.conns.get(&id).filter(|c| !c.released)
    }

    fn held_mut(&mut self, id: ConnId) -> Option<&mut Conn> {
        self.conns.get_mut(&id).filter(|c| !c.released)
    }

    fn check_up(&self) -> Result<(), VsockError> {
        match &self.down {
            Some(reason) => Err(VsockError::new(VsockCode::Econnaborted, reason.clone())),
            None => Ok(()),
        }
    }

    /// Open connections of host port `port`.
    fn port_conns(&self, port: u32) -> usize {
        self.by_ports.range((port, 0)..=(port, u32::MAX)).count()
    }

    fn add_conn(&mut self, local: u32, remote: u32, state: ConnState) -> ConnId {
        self.last_id += 1;
        let id = ConnId(self.last_id);
        self.conns.insert(id, Conn::new(local, remote, state));
        self.by_ports.insert((local, remote), id);
        id
    }

    /// A packet on a connection (vsock.ts:541-591).
    fn receive(&mut self, id: ConnId, h: &Header, payload: &[u8], now: Instant) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        let before = c.credit();
        c.peer_buf_alloc = h.buf_alloc;
        c.peer_fwd_cnt = h.fwd_cnt;
        let connecting = c.state == ConnState::Connecting;
        match h.op {
            OP_RESPONSE if connecting => {
                c.state = ConnState::Established;
                self.disarm(id, Timer::Connect);
                self.stats.connected += 1;
                self.events.push(Event::Established(id));
            }
            OP_RESPONSE => return self.violation(id, "an unexpected RESPONSE"),
            OP_RW => self.data(id, payload),
            // Ignored before RESPONSE: in Node both of its flags end the connection and leave the
            // connect without an answer.
            OP_SHUTDOWN if connecting => {}
            OP_SHUTDOWN => self.peer_shutdown(id, h.flags, now),
            OP_RST => {
                if connecting {
                    let e = VsockError::new(
                        VsockCode::Econnrefused,
                        format!("vsock connect to port {}: refused by the guest", c.remote),
                    );
                    self.stats.refused += 1;
                    self.events.push(Event::ConnectFailed(id, e));
                    self.end(id, Some(guest_reset()), true);
                } else {
                    // After both SEND shutdowns, or while closing, the guest's RST ends in order.
                    let orderly = (c.peer_shut_send && c.shut_sent & SHUT_SEND != 0)
                        || c.state == ConnState::Closing;
                    self.end(id, (!orderly).then(guest_reset), true);
                }
                return;
            }
            OP_CREDIT_REQUEST => {
                self.send(id, OP_CREDIT_UPDATE);
            }
            OP_CREDIT_UPDATE => {}
            op => return self.violation(id, &format!("op {op}")),
        }
        // Only a credit that grew ends a stall, so an unchanged answer starts no ping-pong.
        if self
            .conns
            .get(&id)
            .is_some_and(|c| c.stalled && c.credit() > before)
        {
            self.unstall(id);
        }
    }

    fn data(&mut self, id: ConnId, bytes: &[u8]) {
        let buffer = self.limits.vsock_buffer as usize;
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if bytes.is_empty() || !matches!(c.state, ConnState::Established | ConnState::Closing) {
            return;
        }
        if c.rx.len() + bytes.len() > buffer {
            let what = format!("{} bytes beyond the credit given", bytes.len());
            return self.violation(id, &what);
        }
        c.rx_cnt = c.rx_cnt.wrapping_add(bytes.len() as u32);
        self.stats.bytes_in += bytes.len() as u64;
        if c.read_done {
            self.consume(id, bytes.len());
            return;
        }
        let was_empty = c.rx.is_empty();
        c.rx.extend(bytes);
        if was_empty {
            self.events.push(Event::Readable(id));
        }
    }

    /// The guest's SHUTDOWN (vsock.ts:557-570): end of file, failed writes, or both and an RST.
    fn peer_shutdown(&mut self, id: ConnId, flags: u32, now: Instant) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        let eof = flags & SHUT_SEND != 0 && !c.peer_shut_send;
        c.peer_shut_send |= flags & SHUT_SEND != 0;
        let rcv = flags & SHUT_RCV != 0 && !c.peer_shut_rcv;
        c.peer_shut_rcv |= rcv;
        if c.peer_shut_send && c.peer_shut_rcv {
            // As Linux does when both of the peer's sides are shut.
            self.send(id, OP_RST);
            self.end(id, None, false);
            return;
        }
        if eof && c.rx.is_empty() && !c.read_done {
            self.events.push(Event::Readable(id));
        }
        if rcv {
            self.stop_writer(id, true);
        }
        self.maybe_finish(id, now);
    }

    /// Node's #violation: counted, logged in its form, and reset.
    fn violation(&mut self, id: ConnId, what: &str) {
        self.stats.violations += 1;
        if let Some(c) = self.conns.get(&id) {
            (self.log)(&format!(
                "[vsock] port {}<-{}: {what}; resetting",
                c.local, c.remote
            ));
        }
        self.reset_conn(id);
    }

    /// The reader took `n` bytes: the guest is told once its view of our room runs low.
    fn consume(&mut self, id: ConnId, n: usize) {
        let ours = self.limits.vsock_buffer;
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        c.fwd_cnt = c.fwd_cnt.wrapping_add(n as u32);
        if c.state != ConnState::Established {
            return;
        }
        // Linux sends at most its own buf_alloc and never asks, so the smaller window decides.
        let buf = match c.peer_buf_alloc {
            0 => i64::from(ours),
            peer => i64::from(ours.min(peer)),
        };
        let peer_free = buf - i64::from(c.rx_cnt.wrapping_sub(c.sent_fwd));
        if 2 * peer_free < buf && c.fwd_cnt != c.sent_fwd {
            self.send(id, OP_CREDIT_UPDATE);
        }
    }

    /// The reader stops: unread bytes count as read and go, and so do later ones.
    fn drop_unread(&mut self, id: ConnId) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        c.read_done = true;
        let n = c.rx.len();
        c.rx = VecDeque::new();
        self.consume(id, n);
    }

    /// Nothing more is written: a stall ends, and with `wake` a writer that waited hears of it.
    fn stop_writer(&mut self, id: ConnId, wake: bool) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        let waited = c.stalled || self.starved.contains(&id);
        c.stalled = false;
        c.owed &= !bit(OP_CREDIT_REQUEST);
        if c.owed == 0 {
            self.owed.remove(&id);
        }
        self.starved.remove(&id);
        self.disarm(id, Timer::Credit);
        if wake && waited {
            self.events.push(Event::Writable(id));
        }
    }

    /// Node's #shutdown: the flags `flags` join those sent; while connecting, a reset.
    fn shut(&mut self, id: ConnId, flags: u32, now: Instant) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        match c.state {
            ConnState::Closed => return,
            ConnState::Connecting => return self.reset_conn(id),
            ConnState::Established | ConnState::Closing => {}
        }
        let add = flags & !c.shut_sent;
        if add == 0 {
            return;
        }
        c.shut_sent |= add;
        self.send(id, OP_SHUTDOWN);
        self.maybe_finish(id, now);
    }

    /// Both directions done: SHUTDOWN(RCV|SEND) if not sent, Closing, and the wait for the RST.
    fn maybe_finish(&mut self, id: ConnId, now: Instant) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        let sending = c.shut_sent & SHUT_SEND == 0 && !c.peer_shut_rcv;
        if c.state != ConnState::Established || sending || !c.read_done {
            return;
        }
        c.state = ConnState::Closing;
        if c.shut_sent != SHUT_RCV | SHUT_SEND {
            c.shut_sent = SHUT_RCV | SHUT_SEND;
            self.send(id, OP_SHUTDOWN);
        }
        self.arm(id, Timer::Close, now + CLOSE_WAIT);
    }

    /// A control packet of `id`: out now while the budget lasts, else owed as a flag; true if out.
    fn send(&mut self, id: ConnId, op: u16) -> bool {
        let Some(c) = self.conns.get_mut(&id) else {
            return false;
        };
        if self.budget == 0 {
            c.owe(op);
            self.owed.insert(id);
            return false;
        }
        let h = c.header(op, self.guest_cid, self.limits.vsock_buffer);
        self.push(encode_packet(&h, &[]));
        true
    }

    /// CREDIT_REQUEST; a stalled writer asks again after CREDIT_RETRY.
    fn ask_credit(&mut self, id: ConnId, now: Instant) {
        if self.send(id, OP_CREDIT_REQUEST) && self.conns.get(&id).is_some_and(|c| c.stalled) {
            self.arm(id, Timer::Credit, now + CREDIT_RETRY);
        }
    }

    /// Owed control packets of `id`, while the budget lasts, with the header values of now.
    fn pay(&mut self, id: ConnId, now: Instant) {
        for op in OWED_ORDER {
            let Some(c) = self.conns.get_mut(&id) else {
                break;
            };
            if self.budget == 0 {
                break;
            }
            if c.owed & bit(op) != 0 {
                c.owed &= !bit(op);
                if op == OP_CREDIT_REQUEST {
                    self.ask_credit(id, now);
                } else {
                    self.send(id, op);
                }
            }
        }
        if self.conns.get(&id).is_none_or(|c| c.owed == 0) {
            self.owed.remove(&id);
            self.forget_if_done(id);
        }
    }

    /// RST for a packet no connection owns; it goes whatever the budget, having nowhere to wait.
    fn refuse(&mut self, h: &Header) {
        if h.op == OP_RST {
            return;
        }
        let rst = Header {
            src_cid: HOST_CID,
            dst_cid: h.src_cid,
            src_port: h.dst_port,
            dst_port: h.src_port,
            len: 0,
            kind: h.kind,
            op: OP_RST,
            flags: 0,
            buf_alloc: 0,
            fwd_cnt: 0,
        };
        self.push(encode_packet(&rst, &[]));
    }

    fn push(&mut self, pkt: Vec<u8>) {
        self.budget = self.budget.saturating_sub(pkt.len());
        self.out.push(pkt);
    }

    fn connect_timed_out(&mut self, id: ConnId) {
        let Some(c) = self.conns.get(&id) else {
            return;
        };
        if c.state != ConnState::Connecting {
            return;
        }
        let e = VsockError::new(
            VsockCode::Etimedout,
            format!(
                "vsock connect to port {}: no answer from the guest in {} ms",
                c.remote,
                c.timeout.as_millis()
            ),
        );
        self.events.push(Event::ConnectFailed(id, e));
        self.rst(id);
    }

    fn credit_retry(&mut self, id: ConnId, now: Instant) {
        if self.conns.get(&id).is_some_and(|c| c.stalled) {
            self.ask_credit(id, now);
        }
    }

    /// The guest gave credit again: the writer hears of it.
    fn unstall(&mut self, id: ConnId) {
        if let Some(c) = self.conns.get_mut(&id) {
            c.stalled = false;
        }
        self.disarm(id, Timer::Credit);
        self.events.push(Event::Writable(id));
    }

    /// Node's reset(): an RST; a connect in flight fails with ECONNABORTED.
    fn reset_conn(&mut self, id: ConnId) {
        match self.conns.get(&id).map(|c| c.state) {
            None | Some(ConnState::Closed) => return,
            Some(ConnState::Connecting) => {
                let e = VsockError::new(VsockCode::Econnaborted, "connect aborted");
                self.events.push(Event::ConnectFailed(id, e));
            }
            Some(ConnState::Established | ConnState::Closing) => {}
        }
        self.rst(id);
    }

    /// RST from the host's side; the connection ends at once.
    fn rst(&mut self, id: ConnId) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if c.state == ConnState::Closed {
            return;
        }
        if c.state == ConnState::Connecting && c.owed & bit(OP_REQUEST) != 0 {
            // The REQUEST never went out: the guest knows nothing to reset.
            c.owed = 0;
            self.owed.remove(&id);
        } else {
            self.send(id, OP_RST);
        }
        self.end(id, Some(host_reset()), false);
    }

    /// The connection is gone, reset or in order (vsock.ts:780-802); its record stays. An end by
    /// the guest's RST or the kernel's exit leaves nothing owed.
    fn end(&mut self, id: ConnId, reset: Option<VsockError>, by_peer: bool) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if c.state == ConnState::Closed {
            return;
        }
        let was_established = c.state != ConnState::Connecting;
        c.state = ConnState::Closed;
        c.stalled = false;
        if by_peer {
            c.owed = 0;
            self.owed.remove(&id);
        }
        match &reset {
            // A reset here drops what is unread; the guest's leaves it to be read first.
            Some(e) if !by_peer => {
                c.rx = VecDeque::new();
                if !c.read_done {
                    c.read_done = true;
                    c.read_err = Some(e.clone());
                }
            }
            Some(_) => {}
            // An orderly end: EOF after the data.
            None => c.peer_shut_send = true,
        }
        if reset.is_some() && was_established {
            self.stats.resets += 1;
        }
        c.reset = reset;
        let key = (c.local, c.remote);
        self.by_ports.remove(&key);
        self.disarm(id, Timer::Connect);
        self.disarm(id, Timer::Credit);
        self.disarm(id, Timer::Close);
        self.starved.remove(&id);
        self.events.push(Event::Closed(id));
    }

    /// A released record goes once it owes nothing.
    fn forget_if_done(&mut self, id: ConnId) {
        if self.conns.get(&id).is_some_and(|c| c.released) && !self.owed.contains(&id) {
            self.conns.remove(&id);
        }
    }

    fn arm(&mut self, id: ConnId, t: Timer, at: Instant) {
        self.disarm(id, t);
        if let Some(c) = self.conns.get_mut(&id) {
            *c.timer(t) = Some(at);
            self.timers.insert((at, id, t));
        }
    }

    fn disarm(&mut self, id: ConnId, t: Timer) {
        if let Some(at) = self.conns.get_mut(&id).and_then(|c| c.timer(t).take()) {
            self.timers.remove(&(at, id, t));
        }
    }
}

/// The error of a reset by the guest.
fn guest_reset() -> VsockError {
    VsockError::new(VsockCode::Econnreset, "the guest reset the connection")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vsocktest::*;

    fn wire() -> Wire {
        Wire::new(ChannelLimits::closed())
    }

    /// Guest port 1000 connected to host port 7 and accepted.
    fn accepted_on_7() -> (Wire, GuestSock, ConnId) {
        let mut w = wire();
        let mut g = GuestSock::new(1000, 7);
        let id = w.accepted(&mut g);
        (w, g, id)
    }

    fn err(code: VsockCode, message: &str) -> VsockError {
        VsockError {
            code,
            message: message.to_string(),
        }
    }

    /// A packet of host port 7 for guest port 1000, with the full buffer.
    fn on_7(op: u16, flags: u32, fwd_cnt: u32) -> Pkt {
        Pkt {
            h: Header {
                flags,
                fwd_cnt,
                ..reply(7, 1000, op, 262_144).h
            },
            data: Vec::new(),
        }
    }

    fn reply(src_port: u32, dst_port: u32, op: u16, buf_alloc: u32) -> Pkt {
        Pkt {
            h: Header {
                src_cid: HOST_CID,
                dst_cid: GUEST_CID,
                src_port,
                dst_port,
                len: 0,
                kind: TYPE_STREAM,
                op,
                flags: 0,
                buf_alloc,
                fwd_cnt: 0,
            },
            data: Vec::new(),
        }
    }

    #[test]
    fn the_header_is_44_bytes_little_endian() {
        let h = Header {
            src_cid: 0x0102_0304_0506_0708,
            dst_cid: 0x1112_1314_1516_1718,
            src_port: 0x2122_2324,
            dst_port: 0x3132_3334,
            len: 99,
            kind: 0x4142,
            op: 0x5152,
            flags: 0x6162_6364,
            buf_alloc: 0x7172_7374,
            fwd_cnt: 0x8182_8384,
        };
        let p = encode_packet(&h, b"abc");
        assert_eq!(p.len(), HEADER + 3);
        let u64_at = |i: usize| u64::from_le_bytes(p[i..i + 8].try_into().unwrap());
        let u32_at = |i: usize| u32::from_le_bytes(p[i..i + 4].try_into().unwrap());
        let u16_at = |i: usize| u16::from_le_bytes(p[i..i + 2].try_into().unwrap());
        assert_eq!(p[0], 0x08, "little-endian");
        assert_eq!(u64_at(0), h.src_cid);
        assert_eq!(u64_at(8), h.dst_cid);
        assert_eq!(u32_at(16), h.src_port);
        assert_eq!(u32_at(20), h.dst_port);
        assert_eq!(u32_at(24), 3, "len is the payload's size");
        assert_eq!(u16_at(28), h.kind);
        assert_eq!(u16_at(30), h.op);
        assert_eq!(u32_at(32), h.flags);
        assert_eq!(u32_at(36), h.buf_alloc);
        assert_eq!(u32_at(40), h.fwd_cnt);
        assert_eq!(&p[HEADER..], b"abc");
        assert_eq!(decode_header(&p), Some(Header { len: 3, ..h }));
        assert_eq!(decode_header(&p[..HEADER]), Some(Header { len: 3, ..h }));
        assert_eq!(decode_header(&p[..HEADER - 1]), None);
    }

    #[test]
    fn a_request_to_a_listener_is_accepted() {
        let mut w = wire();
        w.host.listen(7).unwrap();
        let g = GuestSock::new(1000, 7);
        assert_eq!(w.raw(&g.request()), [reply(7, 1000, OP_RESPONSE, 262_144)]);
        assert_eq!(w.events(), [Event::Incoming(7)]);
        let id = w.host.accept(7).expect("a connection waits for accept");
        assert_eq!(w.host.accept(7), None);
        assert_eq!(w.host.ports(id), Some((7, 1000)));
        assert_eq!(w.host.state(id), ConnState::Established);
        let s = w.host.stats();
        assert_eq!((s.accepted, s.open, s.refused), (1, 1, 0));
        assert_eq!(w.host.conn_count(), 1);
        assert_eq!(
            w.host.listen(7),
            Err(err(
                VsockCode::Eaddrinuse,
                "vsock port 7 is already listening"
            ))
        );
    }

    #[test]
    fn a_packet_nobody_owns_gets_an_rst() {
        let mut w = wire();
        let g = GuestSock::new(1000, 9);
        assert_eq!(w.raw(&g.request()), [reply(9, 1000, OP_RST, 0)]);
        assert_eq!(w.host.stats().refused, 1);
        assert_eq!(w.raw(&g.pkt(OP_RW, 0, b"hi")), [reply(9, 1000, OP_RST, 0)]);
        assert!(w.raw(&g.pkt(OP_RST, 0, &[])).is_empty());
        let s = w.host.stats();
        assert_eq!((s.refused, s.open, s.violations), (1, 0, 0));
        assert!(w.events().is_empty());
    }

    #[test]
    fn packets_that_do_not_parse_are_dropped_and_counted() {
        let mut w = wire();
        w.host.listen(7).unwrap();
        let g = GuestSock::new(1000, 7);
        let req = g.request();
        assert!(w.raw(&req[..HEADER - 1]).is_empty());
        let mut other_cid = req.clone();
        other_cid[8..16].copy_from_slice(&5u64.to_le_bytes());
        assert!(w.raw(&other_cid).is_empty());
        let mut long = g.pkt(OP_RW, 0, b"abc");
        long[24..28].copy_from_slice(&10u32.to_le_bytes());
        assert!(w.raw(&long).is_empty());
        assert_eq!(w.host.stats().violations, 3);
        let mut dgram = req.clone();
        dgram[28..30].copy_from_slice(&2u16.to_le_bytes());
        let sent = w.raw(&dgram);
        assert_eq!(sent.len(), 1);
        assert_eq!((sent[0].h.op, sent[0].h.kind), (OP_RST, 2));
        let s = w.host.stats();
        assert_eq!((s.violations, s.open, s.accepted), (4, 0, 0));
        assert!(w.events().is_empty());
        assert!(w.log().is_empty());
    }

    #[test]
    fn a_host_connect_takes_ports_from_49152() {
        let mut w = wire();
        let id = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(w.host.state(id), ConnState::Connecting);
        assert_eq!(w.sent(), [reply(49_152, 1022, OP_REQUEST, 262_144)]);
        let g = GuestSock::new(1022, 49_152);
        assert!(w.raw(&g.pkt(OP_RESPONSE, 0, &[])).is_empty());
        assert_eq!(w.events(), [Event::Established(id)]);
        assert_eq!(w.host.state(id), ConnState::Established);
        assert_eq!(w.host.stats().connected, 1);
        assert_eq!(w.host.next_deadline(), None);
        let second = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(w.host.ports(second), Some((49_153, 1022)));
        w.host.listen(49_154).unwrap();
        let third = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(w.host.ports(third), Some((49_155, 1022)));
        assert_eq!(ops(&w.sent()), [OP_REQUEST, OP_REQUEST]);
    }

    #[test]
    fn a_refused_connect_is_econnrefused_and_a_silent_one_times_out() {
        let mut w = wire();
        let id = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        w.sent();
        let g = GuestSock::new(1022, 49_152);
        assert!(w.raw(&g.pkt(OP_RST, 0, &[])).is_empty());
        let refused = err(
            VsockCode::Econnrefused,
            "vsock connect to port 1022: refused by the guest",
        );
        assert_eq!(
            w.events(),
            [Event::ConnectFailed(id, refused), Event::Closed(id)]
        );
        assert_eq!(w.host.state(id), ConnState::Closed);
        let s = w.host.stats();
        assert_eq!((s.refused, s.resets, s.open), (1, 0, 0));
        assert_eq!(w.host.next_deadline(), None);

        let id = w.host.connect(9, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(ops(&w.sent()), [OP_REQUEST]);
        assert_eq!(w.host.next_deadline(), Some(w.now + CONNECT_TIMEOUT));
        assert!(w.advance(Duration::from_millis(9_999)).is_empty());
        assert!(w.events().is_empty());
        assert_eq!(
            w.advance(Duration::from_millis(1)),
            [reply(49_153, 9, OP_RST, 262_144)]
        );
        let timed_out = err(
            VsockCode::Etimedout,
            "vsock connect to port 9: no answer from the guest in 10000 ms",
        );
        assert_eq!(
            w.events(),
            [Event::ConnectFailed(id, timed_out), Event::Closed(id)]
        );
        let s = w.host.stats();
        assert_eq!((s.refused, s.resets, s.open), (1, 0, 0));
        assert_eq!(w.host.next_deadline(), None);
    }

    #[test]
    fn guest_data_is_counted_only_when_it_is_read() {
        let (mut w, mut g, id) = accepted_on_7();
        let data: Vec<u8> = (0..3_000u32).map(|i| (i % 251) as u8).collect();
        for chunk in data.chunks(1_000) {
            assert!(w.raw(&g.data(chunk)).is_empty());
        }
        assert_eq!(w.host.readable(id), 3_000);
        assert_eq!(w.events(), [Event::Readable(id)]);
        assert_eq!(w.host.write(id, b"x", w.now), Ok(1));
        let sent = w.sent();
        assert_eq!(sent[0].h.fwd_cnt, 0);
        assert_eq!(
            w.host.read(id, 1_500, w.now),
            Got::Bytes(data[..1_500].to_vec())
        );
        assert!(w.sent().is_empty(), "plenty of room: no update");
        assert_eq!(w.host.write(id, b"y", w.now), Ok(1));
        let sent = w.sent();
        assert_eq!(sent[0].h.fwd_cnt, 1_500);
        g.take(&sent[0]);
        assert_eq!(g.credit(), 262_144 - 3_000 + 1_500);
        assert_eq!(
            w.host.read(id, 10_000, w.now),
            Got::Bytes(data[1_500..].to_vec())
        );
        assert_eq!(w.host.read(id, 10_000, w.now), Got::Wait);
        assert_eq!(w.host.readable(id), 0);
        assert_eq!(w.host.stats().bytes_in, 3_000);
        assert!(w.events().is_empty());
    }

    #[test]
    fn a_credit_update_goes_out_below_half_of_the_smaller_window() {
        let mut w = wire();
        let mut g = GuestSock::new(1000, 7);
        g.buf_alloc = 65_536;
        let id = w.accepted(&mut g);
        assert!(w.raw(&g.data(&[1; 30_000])).is_empty());
        assert_eq!(read_len(&mut w, id, 10_000), 10_000);
        assert!(w.sent().is_empty(), "the guest sees 35_536 free");
        assert!(w.raw(&g.data(&[2; 5_000])).is_empty());
        assert_eq!(read_len(&mut w, id, 1_000), 1_000);
        let sent = w.sent();
        assert_eq!(ops(&sent), [OP_CREDIT_UPDATE], "30_536 < 32_768");
        assert_eq!((sent[0].h.fwd_cnt, sent[0].h.buf_alloc), (11_000, 262_144));
        assert_eq!(read_len(&mut w, id, 1_000), 1_000);
        assert!(w.sent().is_empty(), "the guest sees 41_536 free");

        let mut w = Wire::new(ChannelLimits {
            vsock_buffer: 4_096,
            ..ChannelLimits::closed()
        });
        let mut g = GuestSock::new(1000, 7);
        let id = w.accepted(&mut g);
        assert!(w.raw(&g.data(&[3; 3_000])).is_empty());
        assert_eq!(read_len(&mut w, id, 3_000), 3_000);
        let sent = w.sent();
        assert_eq!(ops(&sent), [OP_CREDIT_UPDATE], "1_096 < 2_048");
        assert_eq!((sent[0].h.fwd_cnt, sent[0].h.buf_alloc), (3_000, 4_096));
    }

    #[test]
    fn writes_keep_to_the_guests_credit() {
        let mut w = wire();
        let mut g = GuestSock::new(1000, 7);
        g.buf_alloc = 10_000;
        let id = w.accepted(&mut g);
        let data: Vec<u8> = (0..20_000u32).map(|i| (i % 253) as u8).collect();
        assert_eq!(w.host.write(id, &data, w.now), Ok(10_000));
        let sent = w.sent();
        assert_eq!(ops(&sent), [OP_RW, OP_CREDIT_REQUEST]);
        for p in &sent {
            g.take(p);
        }
        assert_eq!(g.rx, data[..10_000]);
        assert_eq!(w.host.write(id, &data[10_000..], w.now), Ok(0));
        assert!(w.sent().is_empty(), "no second CREDIT_REQUEST");
        assert_eq!(g.app_read(10_000), data[..10_000]);
        assert!(w.raw(&g.pkt(OP_CREDIT_UPDATE, 0, &[])).is_empty());
        assert_eq!(w.events(), [Event::Writable(id)]);
        assert_eq!(w.host.write(id, &data[10_000..], w.now), Ok(10_000));
        let sent = w.sent();
        assert_eq!(ops(&sent), [OP_RW]);
        g.take(&sent[0]);
        assert_eq!(g.rx, data[10_000..]);
        assert_eq!(w.host.stats().bytes_out, 20_000);
    }

    #[test]
    fn a_credit_request_repeats_every_500_ms_while_stalled() {
        let mut w = wire();
        let mut g = GuestSock::new(1000, 7);
        g.buf_alloc = 1_000;
        let id = w.accepted(&mut g);
        assert_eq!(w.host.write(id, &[0; 2_000], w.now), Ok(1_000));
        for p in &w.sent() {
            g.take(p);
        }
        assert_eq!(w.host.next_deadline(), Some(w.now + CREDIT_RETRY));
        assert!(w.advance(Duration::from_millis(499)).is_empty());
        assert_eq!(
            ops(&w.advance(Duration::from_millis(1))),
            [OP_CREDIT_REQUEST]
        );
        assert_eq!(w.host.next_deadline(), Some(w.now + CREDIT_RETRY));
        assert!(w.raw(&g.pkt(OP_CREDIT_UPDATE, 0, &[])).is_empty());
        assert!(w.events().is_empty(), "the credit did not change");
        assert!(w.advance(Duration::from_millis(499)).is_empty());
        assert_eq!(
            ops(&w.advance(Duration::from_millis(1))),
            [OP_CREDIT_REQUEST]
        );
        g.app_read(1_000);
        assert!(w.raw(&g.pkt(OP_CREDIT_UPDATE, 0, &[])).is_empty());
        assert_eq!(w.events(), [Event::Writable(id)]);
        assert_eq!(w.host.next_deadline(), None);
        assert!(w.advance(Duration::from_secs(5)).is_empty());
    }

    #[test]
    fn the_payload_follows_the_kernels_rx_max() {
        let (mut w, _g, id) = accepted_on_7();
        assert_eq!(w.host.max_payload(), 16_384);
        assert_eq!(w.host.write(id, &[0; 40_000], w.now), Ok(40_000));
        assert_eq!(sizes(&w.sent()), [16_384, 16_384, 7_232]);
        w.host.device_ready(3, 32_768);
        assert_eq!(w.host.max_payload(), 32_724);
        assert_eq!(w.host.write(id, &[0; 40_000], w.now), Ok(40_000));
        assert_eq!(sizes(&w.sent()), [32_724, 7_276]);
        w.host.device_ready(3, 200_000);
        assert_eq!(w.host.max_payload(), 65_536);
        assert_eq!(w.host.write(id, &[0; 70_000], w.now), Ok(70_000));
        assert_eq!(sizes(&w.sent()), [65_536, 4_464]);
        w.host.device_ready(3, 44);
        assert_eq!(w.host.max_payload(), 65_536);
    }

    #[test]
    fn a_guest_credit_request_gets_an_update() {
        let (mut w, mut g, id) = accepted_on_7();
        assert!(w.raw(&g.data(&[5; 500])).is_empty());
        assert_eq!(w.host.read(id, 500, w.now), Got::Bytes(vec![5; 500]));
        assert!(w.sent().is_empty());
        let sent = w.raw(&g.pkt(OP_CREDIT_REQUEST, 0, &[]));
        assert_eq!(
            sent,
            [Pkt {
                h: Header {
                    fwd_cnt: 500,
                    ..reply(7, 1000, OP_CREDIT_UPDATE, 262_144).h
                },
                data: Vec::new(),
            }]
        );
    }

    #[test]
    fn packets_stop_at_the_budget_and_control_packets_wait_as_flags() {
        let (mut w, mut g, id) = accepted_on_7();
        for _ in 0..4 {
            assert!(w.raw(&g.data(&[1; 50_000])).is_empty());
        }
        assert_eq!(w.events(), [Event::Readable(id)]);
        w.host.set_budget(100, w.now);
        assert_eq!(w.host.write(id, &[2; 1_000], w.now), Ok(1_000));
        assert_eq!(sizes(&w.sent()), [1_000], "one packet may pass the budget");
        assert_eq!(w.host.budget(), 0);
        assert_eq!(w.host.write(id, &[2; 1_000], w.now), Ok(0));
        assert!(w.sent().is_empty(), "no CREDIT_REQUEST");
        assert_eq!(read_len(&mut w, id, 100_000), 100_000);
        assert_eq!(read_len(&mut w, id, 50_000), 50_000);
        assert!(w.sent().is_empty(), "the update waits as a flag");
        let other = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(w.host.state(other), ConnState::Connecting);
        assert!(w.sent().is_empty(), "the REQUEST waits as a flag");
        assert!(w.events().is_empty());
        w.host.set_budget(1 << 20, w.now);
        let sent = w.sent();
        assert_eq!(ops(&sent), [OP_CREDIT_UPDATE, OP_REQUEST]);
        assert_eq!((sent[0].h.dst_port, sent[0].h.fwd_cnt), (1000, 150_000));
        assert_eq!((sent[1].h.src_port, sent[1].h.dst_port), (49_152, 1022));
        assert_eq!(w.events(), [Event::Writable(id)]);
        assert_eq!(w.host.budget(), (1 << 20) - 2 * HEADER);
    }

    #[test]
    fn a_closed_connection_stops_counting_once_its_rst_is_out() {
        let mut w = wire();
        let id = w.host.connect(9, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(ops(&w.sent()), [OP_REQUEST]);
        w.host.set_budget(0, w.now);
        assert!(
            w.advance(CONNECT_TIMEOUT).is_empty(),
            "the RST waits as a flag"
        );
        assert_eq!(w.host.state(id), ConnState::Closed);
        assert_eq!(w.host.conn_count(), 1);
        w.host.set_budget(HEADER, w.now);
        assert_eq!(w.sent(), [reply(49_152, 9, OP_RST, 262_144)]);
        assert_eq!(w.host.budget(), 0);
        assert_eq!(w.host.conn_count(), 0);
        assert_eq!(w.host.stats().open, 0);
    }

    #[test]
    fn the_buffer_size_is_clamped() {
        let mut w = Wire::new(ChannelLimits {
            vsock_buffer: 100,
            ..ChannelLimits::closed()
        });
        w.host.listen(7).unwrap();
        let sent = w.raw(&GuestSock::new(1000, 7).request());
        assert_eq!(sent, [reply(7, 1000, OP_RESPONSE, 4_096)]);
    }

    #[test]
    fn closing_the_writing_side_sends_shutdown_send() {
        let (mut w, mut g, id) = accepted_on_7();
        w.host.shutdown_write(id, w.now);
        let sent = w.sent();
        assert_eq!(sent, [on_7(OP_SHUTDOWN, SHUT_SEND, 0)]);
        g.take(&sent[0]);
        assert_eq!(g.peer_shut, SHUT_SEND);
        assert_eq!(
            w.host.write(id, b"x", w.now),
            Err(err(VsockCode::Epipe, "the connection is closed"))
        );
        assert_eq!(w.host.state(id), ConnState::Established);
        assert!(w.raw(&g.data(b"in")).is_empty(), "the reader goes on");
        assert_eq!(w.host.read(id, 10, w.now), Got::Bytes(b"in".to_vec()));
        w.host.shutdown_write(id, w.now);
        assert!(w.sent().is_empty(), "SEND is sent once");
    }

    #[test]
    fn the_guests_shutdown_send_is_end_of_file_after_the_data() {
        let (mut w, mut g, id) = accepted_on_7();
        assert!(w.raw(&g.data(&[7; 100])).is_empty());
        assert!(w.raw(&g.pkt(OP_SHUTDOWN, SHUT_SEND, &[])).is_empty());
        assert_eq!(w.events(), [Event::Readable(id)]);
        assert_eq!(w.host.read(id, 1_000, w.now), Got::Bytes(vec![7; 100]));
        assert_eq!(w.host.read(id, 1_000, w.now), Got::Eof);
        assert_eq!(w.host.read(id, 1_000, w.now), Got::Eof);
        assert_eq!(w.host.state(id), ConnState::Established);
        assert_eq!(
            w.host.write(id, b"ok", w.now),
            Ok(2),
            "the host may still send"
        );
        w.sent();
        // An end of file over an empty buffer wakes the reader.
        let mut g2 = GuestSock::new(1001, 7);
        let id2 = w.accepted(&mut g2);
        assert!(w.raw(&g2.pkt(OP_SHUTDOWN, SHUT_SEND, &[])).is_empty());
        assert_eq!(w.events(), [Event::Readable(id2)]);
        assert_eq!(w.host.read(id2, 10, w.now), Got::Eof);
    }

    #[test]
    fn the_guests_shutdown_rcv_fails_writes_with_epipe() {
        let (mut w, mut g, id) = accepted_on_7();
        assert!(w.raw(&g.pkt(OP_SHUTDOWN, SHUT_RCV, &[])).is_empty());
        let epipe = err(VsockCode::Epipe, "the guest shut down its receiving side");
        assert_eq!(w.host.write(id, b"x", w.now), Err(epipe.clone()));
        assert_eq!(w.host.state(id), ConnState::Established);
        assert!(w.raw(&g.data(b"in")).is_empty(), "the guest still sends");
        assert_eq!(w.host.read(id, 10, w.now), Got::Bytes(b"in".to_vec()));
        assert!(w.sent().is_empty());
        assert_eq!(w.events(), [Event::Readable(id)]);
        // A writer that waits for credit hears of it, and the retries stop.
        let mut g2 = GuestSock::new(1001, 7);
        g2.buf_alloc = 10;
        let id2 = w.accepted(&mut g2);
        assert_eq!(w.host.write(id2, &[0; 20], w.now), Ok(10));
        assert_eq!(ops(&w.sent()), [OP_RW, OP_CREDIT_REQUEST]);
        assert!(w.raw(&g2.pkt(OP_SHUTDOWN, SHUT_RCV, &[])).is_empty());
        assert_eq!(w.events(), [Event::Writable(id2)]);
        assert_eq!(w.host.write(id2, &[0; 10], w.now), Err(epipe));
        assert_eq!(w.host.next_deadline(), None);
        // With the reader stopped, both directions are done.
        let mut g3 = GuestSock::new(1002, 7);
        let id3 = w.accepted(&mut g3);
        w.host.stop_reading(id3, w.now);
        assert_eq!(ops(&w.sent()), [OP_SHUTDOWN]);
        let shut = Pkt {
            h: Header {
                flags: SHUT_RCV | SHUT_SEND,
                ..reply(7, 1002, OP_SHUTDOWN, 262_144).h
            },
            data: Vec::new(),
        };
        assert_eq!(w.raw(&g3.pkt(OP_SHUTDOWN, SHUT_RCV, &[])), [shut]);
        assert_eq!(w.host.state(id3), ConnState::Closing);
        assert_eq!(w.host.next_deadline(), Some(w.now + CLOSE_WAIT));
    }

    #[test]
    fn both_guest_shutdowns_get_an_rst_and_an_orderly_end() {
        let (mut w, mut g, id) = accepted_on_7();
        let sent = w.raw(&g.pkt(OP_SHUTDOWN, SHUT_RCV | SHUT_SEND, &[]));
        assert_eq!(sent, [on_7(OP_RST, 0, 0)]);
        g.take(&sent[0]);
        assert!(g.was_reset);
        assert_eq!(w.host.read(id, 10, w.now), Got::Eof);
        assert_eq!(w.events(), [Event::Closed(id)]);
        assert_eq!(w.host.state(id), ConnState::Closed);
        let s = w.host.stats();
        assert_eq!((s.resets, s.open), (0, 0));
        // Before RESPONSE they are ignored, so the connect still settles.
        let c = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        w.sent();
        let g = GuestSock::new(1022, 49_152);
        assert!(
            w.raw(&g.pkt(OP_SHUTDOWN, SHUT_RCV | SHUT_SEND, &[]))
                .is_empty()
        );
        assert_eq!(w.host.state(c), ConnState::Connecting);
        assert!(w.raw(&g.pkt(OP_RESPONSE, 0, &[])).is_empty());
        assert_eq!(w.events(), [Event::Established(c)]);
        assert_eq!(w.host.write(c, b"x", w.now), Ok(1));
    }

    /// Guest port 1000 shut its sending side, the host read to Eof and shut its own.
    fn both_done() -> (Wire, GuestSock, ConnId) {
        let (mut w, g, id) = accepted_on_7();
        assert!(w.raw(&g.pkt(OP_SHUTDOWN, SHUT_SEND, &[])).is_empty());
        assert_eq!(w.host.read(id, 100, w.now), Got::Eof);
        assert!(w.sent().is_empty(), "the host still sends");
        w.host.shutdown_write(id, w.now);
        assert_eq!(
            w.sent(),
            [
                on_7(OP_SHUTDOWN, SHUT_SEND, 0),
                on_7(OP_SHUTDOWN, SHUT_RCV | SHUT_SEND, 0)
            ]
        );
        assert_eq!(w.host.state(id), ConnState::Closing);
        assert_eq!(w.host.next_deadline(), Some(w.now + CLOSE_WAIT));
        assert_eq!(w.events(), [Event::Readable(id)]);
        (w, g, id)
    }

    #[test]
    fn after_both_sides_are_done_the_host_waits_8_s_for_the_rst() {
        let (mut w, g, id) = both_done();
        assert!(w.raw(&g.pkt(OP_RST, 0, &[])).is_empty());
        assert_eq!(w.events(), [Event::Closed(id)]);
        assert_eq!(w.host.state(id), ConnState::Closed);
        assert_eq!(w.host.read(id, 10, w.now), Got::Eof);
        assert_eq!(w.host.stats().resets, 0);
        assert_eq!(w.host.next_deadline(), None);

        let (mut w, _g, id) = both_done();
        assert!(w.advance(CLOSE_WAIT - Duration::from_millis(1)).is_empty());
        assert_eq!(w.advance(Duration::from_millis(1)), [on_7(OP_RST, 0, 0)]);
        assert_eq!(w.events(), [Event::Closed(id)]);
        assert_eq!(w.host.stats().resets, 1);
        assert_eq!(
            w.host.read(id, 10, w.now),
            Got::Eof,
            "the reader saw its end"
        );
    }

    #[test]
    fn close_drops_unread_data_and_shuts_both_sides() {
        let (mut w, mut g, id) = accepted_on_7();
        assert!(w.raw(&g.data(&[3; 1_000])).is_empty());
        w.host.close(id, w.now);
        assert_eq!(w.sent(), [on_7(OP_SHUTDOWN, SHUT_RCV | SHUT_SEND, 1_000)]);
        assert_eq!(w.host.state(id), ConnState::Closing);
        assert_eq!(w.host.next_deadline(), Some(w.now + CLOSE_WAIT));
        assert_eq!(w.host.readable(id), 0);
        assert_eq!(w.host.read(id, 10, w.now), Got::Eof);
        assert_eq!(
            w.host.write(id, b"x", w.now),
            Err(err(VsockCode::Epipe, "the connection is closed"))
        );
        assert!(w.raw(&g.data(&[4; 500])).is_empty());
        assert_eq!(w.host.readable(id), 0);
        assert_eq!(
            w.raw(&g.pkt(OP_CREDIT_REQUEST, 0, &[])),
            [on_7(OP_CREDIT_UPDATE, 0, 1_500)],
            "the late bytes count as read"
        );
        assert_eq!(w.host.stats().bytes_in, 1_500);
        assert_eq!(w.events(), [Event::Readable(id)]);
        assert!(w.raw(&g.pkt(OP_RST, 0, &[])).is_empty());
        assert_eq!(w.events(), [Event::Closed(id)]);
        assert_eq!(
            w.host.stats().resets,
            0,
            "an RST while closing ends in order"
        );
    }

    #[test]
    fn stop_reading_sends_shutdown_rcv_and_keeps_the_writer() {
        let (mut w, mut g, id) = accepted_on_7();
        assert!(w.raw(&g.data(&[5; 200])).is_empty());
        w.host.stop_reading(id, w.now);
        assert_eq!(w.sent(), [on_7(OP_SHUTDOWN, SHUT_RCV, 200)]);
        assert_eq!(w.host.write(id, b"out", w.now), Ok(3));
        let sent = w.sent();
        assert_eq!(
            (ops(&sent), sent[0].data.clone()),
            (vec![OP_RW], b"out".to_vec())
        );
        assert_eq!(w.host.state(id), ConnState::Established);
        assert!(w.raw(&g.data(&[6; 300])).is_empty());
        assert_eq!(w.host.readable(id), 0);
        assert_eq!(w.host.read(id, 10, w.now), Got::Eof);
        assert_eq!(
            w.raw(&g.pkt(OP_CREDIT_REQUEST, 0, &[])),
            [on_7(OP_CREDIT_UPDATE, 0, 500)]
        );
        assert_eq!(w.events(), [Event::Readable(id)]);
        // The writer's end then finishes the connection.
        w.host.shutdown_write(id, w.now);
        assert_eq!(w.sent(), [on_7(OP_SHUTDOWN, SHUT_RCV | SHUT_SEND, 500)]);
        assert_eq!(w.host.state(id), ConnState::Closing);
    }

    #[test]
    fn a_reset_by_the_guest_delivers_unread_data_first() {
        let (mut w, mut g, id) = accepted_on_7();
        assert!(w.raw(&g.data(&[8; 100])).is_empty());
        assert!(w.raw(&g.pkt(OP_RST, 0, &[])).is_empty());
        assert_eq!(w.events(), [Event::Readable(id), Event::Closed(id)]);
        let reset = err(VsockCode::Econnreset, "the guest reset the connection");
        assert_eq!(w.host.read(id, 1_000, w.now), Got::Bytes(vec![8; 100]));
        assert_eq!(w.host.read(id, 1_000, w.now), Got::Reset(reset.clone()));
        assert_eq!(w.host.write(id, b"x", w.now), Err(reset));
        let s = w.host.stats();
        assert_eq!((s.resets, s.open), (1, 0));
        assert!(w.sent().is_empty());
    }

    #[test]
    fn a_reset_here_drops_unread_data_and_sends_rst() {
        let (mut w, mut g, id) = accepted_on_7();
        assert!(w.raw(&g.data(&[9; 100])).is_empty());
        w.host.reset(id, w.now);
        let sent = w.sent();
        assert_eq!(sent, [on_7(OP_RST, 0, 0)]);
        g.take(&sent[0]);
        assert!(g.was_reset);
        assert_eq!(w.events(), [Event::Readable(id), Event::Closed(id)]);
        assert_eq!(w.host.readable(id), 0);
        let reset = err(VsockCode::Econnreset, "the connection was reset");
        assert_eq!(w.host.read(id, 1_000, w.now), Got::Reset(reset.clone()));
        assert_eq!(w.host.write(id, b"x", w.now), Err(reset));
        assert_eq!(w.host.stats().resets, 1);
        assert_eq!(
            w.raw(&g.data(b"late")),
            [reply(7, 1000, OP_RST, 0)],
            "nobody owns the pair now"
        );
    }

    #[test]
    fn a_reset_while_connecting_is_econnaborted() {
        let mut w = wire();
        let id = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(ops(&w.sent()), [OP_REQUEST]);
        w.host.reset(id, w.now);
        assert_eq!(w.sent(), [reply(49_152, 1022, OP_RST, 262_144)]);
        assert_eq!(
            w.events(),
            [
                Event::ConnectFailed(id, err(VsockCode::Econnaborted, "connect aborted")),
                Event::Closed(id)
            ]
        );
        let s = w.host.stats();
        assert_eq!((s.resets, s.refused, s.open), (0, 0, 0));
        assert_eq!(w.host.next_deadline(), None);
    }

    #[test]
    fn violations_reset_and_log_in_nodes_form() {
        let mut w = Wire::new(ChannelLimits {
            vsock_buffer: 4_096,
            ..ChannelLimits::closed()
        });
        let mut g = GuestSock::new(1000, 7);
        let id = w.accepted(&mut g);
        assert!(w.raw(&g.data(&[1; 4_096])).is_empty());
        assert_eq!(w.raw(&g.data(&[2])), [reply(7, 1000, OP_RST, 4_096)]);
        assert_eq!(
            w.log(),
            ["[vsock] port 7<-1000: 1 bytes beyond the credit given; resetting"]
        );
        assert_eq!(w.host.stats().violations, 1);
        assert_eq!(w.events(), [Event::Readable(id), Event::Closed(id)]);
        assert_eq!(
            w.host.read(id, 10, w.now),
            Got::Reset(err(VsockCode::Econnreset, "the connection was reset"))
        );

        let mut g = GuestSock::new(1001, 7);
        let id = w.accepted(&mut g);
        assert_eq!(ops(&w.raw(&g.pkt(9, 0, &[]))), [OP_RST]);
        assert_eq!(w.events(), [Event::Closed(id)]);
        let mut g = GuestSock::new(1002, 7);
        let id = w.accepted(&mut g);
        assert_eq!(ops(&w.raw(&g.pkt(OP_RESPONSE, 0, &[]))), [OP_RST]);
        assert_eq!(w.events(), [Event::Closed(id)]);
        assert_eq!(
            w.log(),
            [
                "[vsock] port 7<-1000: 1 bytes beyond the credit given; resetting",
                "[vsock] port 7<-1001: op 9; resetting",
                "[vsock] port 7<-1002: an unexpected RESPONSE; resetting",
            ]
        );
        let s = w.host.stats();
        assert_eq!((s.violations, s.resets, s.open), (3, 3, 0));
    }

    #[test]
    fn a_request_on_an_open_connection_resets_it() {
        let (mut w, g, id) = accepted_on_7();
        assert_eq!(w.raw(&g.request()), [on_7(OP_RST, 0, 0)]);
        assert_eq!(w.events(), [Event::Closed(id)]);
        assert!(w.log().is_empty());
        let s = w.host.stats();
        assert_eq!((s.violations, s.resets, s.open), (0, 1, 0));
        assert_eq!(
            ops(&w.raw(&g.request())),
            [OP_RESPONSE],
            "the pair is free again"
        );
    }

    #[test]
    fn the_backlog_refuses_the_request_past_it() {
        let mut w = Wire::new(ChannelLimits {
            backlog: 2,
            ..ChannelLimits::closed()
        });
        w.host.listen(7).unwrap();
        for port in [1000, 1001] {
            assert_eq!(
                ops(&w.raw(&GuestSock::new(port, 7).request())),
                [OP_RESPONSE]
            );
        }
        assert_eq!(
            w.raw(&GuestSock::new(1002, 7).request()),
            [reply(7, 1002, OP_RST, 0)]
        );
        assert_eq!(w.host.stats().refused, 1);
        let first = w.host.accept(7).unwrap();
        assert_eq!(w.host.ports(first), Some((7, 1000)));
        assert_eq!(
            ops(&w.raw(&GuestSock::new(1003, 7).request())),
            [OP_RESPONSE]
        );
        assert_eq!(ops(&w.raw(&GuestSock::new(1004, 7).request())), [OP_RST]);
        let s = w.host.stats();
        assert_eq!((s.refused, s.accepted, s.open), (2, 3, 3));
        // A waiting one that the guest resets frees its place once released at its Closed.
        w.events();
        assert!(
            w.raw(&GuestSock::new(1001, 7).pkt(OP_RST, 0, &[]))
                .is_empty()
        );
        assert_eq!(w.events(), [Event::Closed(ConnId(2))]);
        assert_eq!(ops(&w.raw(&GuestSock::new(1004, 7).request())), [OP_RST]);
        w.host.release(ConnId(2));
        assert_eq!(
            ops(&w.raw(&GuestSock::new(1004, 7).request())),
            [OP_RESPONSE]
        );
        assert_eq!(w.host.accept(7), Some(ConnId(3)));
    }

    #[test]
    fn connection_caps_refuse_with_rst() {
        let mut w = Wire::new(ChannelLimits {
            conns_per_listener: 2,
            ..ChannelLimits::closed()
        });
        let mut g = GuestSock::new(1000, 7);
        w.accepted(&mut g);
        w.host.listen(8).unwrap();
        assert_eq!(
            ops(&w.raw(&GuestSock::new(1001, 7).request())),
            [OP_RESPONSE]
        );
        assert_eq!(
            w.raw(&GuestSock::new(1002, 7).request()),
            [reply(7, 1002, OP_RST, 0)],
            "two are open on port 7, one accepted and one not"
        );
        assert_eq!(w.host.stats().refused, 1);
        assert_eq!(
            ops(&w.raw(&GuestSock::new(1002, 8).request())),
            [OP_RESPONSE]
        );
        assert!(w.raw(&g.pkt(OP_RST, 0, &[])).is_empty());
        assert_eq!(
            ops(&w.raw(&GuestSock::new(1003, 7).request())),
            [OP_RESPONSE],
            "one of the two ended"
        );

        let mut w = Wire::new(ChannelLimits {
            conns: 3,
            ..ChannelLimits::closed()
        });
        w.host.listen(7).unwrap();
        w.host.listen(8).unwrap();
        for (local, peer) in [(1000, 7), (1001, 7), (1000, 8)] {
            let sent = w.raw(&GuestSock::new(local, peer).request());
            assert_eq!(ops(&sent), [OP_RESPONSE]);
        }
        assert_eq!(
            w.raw(&GuestSock::new(1001, 8).request()),
            [reply(8, 1001, OP_RST, 0)]
        );
        let s = w.host.stats();
        assert_eq!((s.refused, s.open), (1, 3));
        let e = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap_err();
        assert_eq!(e.code, VsockCode::Enobufs);
        assert!(w.sent().is_empty());
        assert_eq!(w.host.conn_count(), 3);
    }

    #[test]
    fn unlisten_resets_what_waits_for_accept() {
        let mut w = wire();
        w.host.listen(7).unwrap();
        for port in [1000, 1001] {
            assert_eq!(
                ops(&w.raw(&GuestSock::new(port, 7).request())),
                [OP_RESPONSE]
            );
        }
        assert_eq!(w.events(), [Event::Incoming(7), Event::Incoming(7)]);
        w.host.unlisten(7);
        assert_eq!(
            w.sent(),
            [
                reply(7, 1000, OP_RST, 262_144),
                reply(7, 1001, OP_RST, 262_144)
            ]
        );
        assert!(matches!(
            w.events()[..],
            [Event::Closed(_), Event::Closed(_)]
        ));
        assert_eq!(w.host.accept(7), None);
        assert_eq!(
            w.raw(&GuestSock::new(1002, 7).request()),
            [reply(7, 1002, OP_RST, 0)]
        );
        let s = w.host.stats();
        assert_eq!((s.refused, s.resets, s.open), (1, 2, 0));
        assert_eq!(w.host.listen(7), Ok(()));
    }

    #[test]
    fn owed_control_packets_are_one_flag_each() {
        let (mut w, mut g, id) = accepted_on_7();
        for _ in 0..4 {
            assert!(w.raw(&g.data(&[1; 50_000])).is_empty());
        }
        w.host.set_budget(0, w.now);
        assert_eq!(read_len(&mut w, id, 1_000), 1_000);
        assert_eq!(read_len(&mut w, id, 1_000), 1_000);
        assert!(w.sent().is_empty(), "both updates wait as one flag");
        w.host.set_budget(1 << 20, w.now);
        assert_eq!(w.sent(), [on_7(OP_CREDIT_UPDATE, 0, 2_000)]);

        w.host.set_budget(0, w.now);
        w.host.shutdown_write(id, w.now);
        w.host.reset(id, w.now);
        assert!(w.sent().is_empty());
        w.host.set_budget(1 << 20, w.now);
        assert_eq!(w.sent(), [on_7(OP_RST, 0, 2_000)], "only the RST");
        assert_eq!(w.events(), [Event::Readable(id), Event::Closed(id)]);

        // Two shutdowns owed are one SHUTDOWN with the flags of the moment it goes.
        let mut g = GuestSock::new(1001, 7);
        let id = w.accepted(&mut g);
        w.host.set_budget(0, w.now);
        w.host.stop_reading(id, w.now);
        w.host.shutdown_write(id, w.now);
        assert_eq!(w.host.state(id), ConnState::Closing);
        w.host.set_budget(1 << 20, w.now);
        let sent = w.sent();
        assert_eq!(ops(&sent), [OP_SHUTDOWN]);
        assert_eq!(
            (sent[0].h.dst_port, sent[0].h.flags),
            (1001, SHUT_RCV | SHUT_SEND)
        );

        // The guest's RST leaves nothing owed: an update for it would be noise.
        let mut g = GuestSock::new(1002, 7);
        let id = w.accepted(&mut g);
        for _ in 0..4 {
            assert!(w.raw(&g.data(&[1; 50_000])).is_empty());
        }
        w.host.set_budget(0, w.now);
        assert_eq!(read_len(&mut w, id, 1_000), 1_000);
        assert_eq!(w.host.conn_count(), 2);
        assert!(w.raw(&g.pkt(OP_RST, 0, &[])).is_empty());
        assert_eq!(w.host.conn_count(), 1, "only 1001, still closing");
        w.host.set_budget(1 << 20, w.now);
        assert!(w.sent().is_empty());
    }

    #[test]
    fn a_closed_connection_that_owes_a_packet_still_counts() {
        let mut w = Wire::new(ChannelLimits {
            conns: 1,
            ..ChannelLimits::closed()
        });
        let mut g = GuestSock::new(1000, 7);
        let id = w.accepted(&mut g);
        w.host.set_budget(0, w.now);
        w.host.reset(id, w.now);
        assert_eq!(w.host.state(id), ConnState::Closed);
        assert_eq!((w.host.conn_count(), w.host.stats().open), (1, 1));
        let e = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap_err();
        assert_eq!(e.code, VsockCode::Enobufs);
        w.host.release(id);
        assert_eq!(
            w.host.conn_count(),
            1,
            "a released record still owes its RST"
        );
        assert_eq!(w.host.ports(id), None, "but its user no longer sees it");
        w.host.set_budget(1 << 20, w.now);
        assert_eq!(w.sent(), [on_7(OP_RST, 0, 0)]);
        assert_eq!(w.host.conn_count(), 0);
        assert!(w.host.conns.is_empty(), "the record went with its RST");
        assert!(w.host.connect(1022, CONNECT_TIMEOUT, w.now).is_ok());
    }

    #[test]
    fn a_connect_whose_request_never_went_out_owes_nothing() {
        let mut w = wire();
        w.host.set_budget(0, w.now);
        let id = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        assert!(w.sent().is_empty());
        assert!(w.advance(CONNECT_TIMEOUT).is_empty());
        let timed_out = err(
            VsockCode::Etimedout,
            "vsock connect to port 1022: no answer from the guest in 10000 ms",
        );
        assert_eq!(
            w.events(),
            [Event::ConnectFailed(id, timed_out), Event::Closed(id)]
        );
        assert_eq!(w.host.conn_count(), 0);
        w.host.set_budget(1 << 20, w.now);
        assert!(w.sent().is_empty());
        w.host.release(id);
        assert_eq!(w.host.conn_count(), 0);
        assert!(w.host.conns.is_empty());
    }

    #[test]
    fn at_the_kernels_exit_everything_ends_econnaborted() {
        let (mut w, mut g, est) = accepted_on_7();
        assert_eq!(
            ops(&w.raw(&GuestSock::new(1001, 7).request())),
            [OP_RESPONSE]
        );
        let connecting = w.host.connect(1022, CONNECT_TIMEOUT, w.now).unwrap();
        w.events();
        w.host.shutdown("the kernel exited");
        assert!(
            w.host.take_packets().is_empty(),
            "the REQUEST was never taken"
        );
        let aborted = err(VsockCode::Econnaborted, "the kernel exited");
        let events = w.events();
        assert!(events.contains(&Event::ConnectFailed(connecting, aborted.clone())));
        assert_eq!(
            events
                .iter()
                .filter(|e| matches!(e, Event::Closed(_)))
                .count(),
            3
        );
        assert_eq!(w.host.read(est, 10, w.now), Got::Reset(aborted.clone()));
        assert_eq!(
            w.host.write(est, b"x", w.now).unwrap_err().code,
            VsockCode::Econnaborted
        );
        assert_eq!(w.host.accept(7), None);
        assert_eq!(w.host.listen(9), Err(aborted.clone()));
        assert_eq!(w.host.connect(1022, CONNECT_TIMEOUT, w.now), Err(aborted));
        let before = w.host.stats();
        assert!(w.raw(&g.data(b"late")).is_empty());
        assert!(w.raw(&GuestSock::new(1002, 7).request()).is_empty());
        assert_eq!(w.host.stats(), before, "input is ignored");
        assert!(w.events().is_empty());
        assert_eq!((before.open, before.resets), (0, 2));
        assert_eq!(w.host.next_deadline(), None);
        w.host.set_budget(1 << 20, w.now);
        assert!(w.host.take_packets().is_empty());
    }

    #[test]
    fn release_forgets_a_closed_connection() {
        let (mut w, _g, id) = accepted_on_7();
        w.host.reset(id, w.now);
        w.sent();
        w.events();
        w.host.release(id);
        assert_eq!(w.host.conn_count(), 0);
        assert_eq!(w.host.state(id), ConnState::Closed);
        assert!(matches!(w.host.read(id, 10, w.now), Got::Reset(_)));
        assert!(w.host.write(id, b"x", w.now).is_err());
        assert_eq!((w.host.ports(id), w.host.readable(id)), (None, 0));
        assert!(w.host.conns.is_empty());
        // One that is not closed yet is reset first: nothing stays open.
        let mut g = GuestSock::new(1001, 7);
        let open = w.accepted(&mut g);
        w.host.release(open);
        assert_eq!(w.sent(), [reply(7, 1001, OP_RST, 262_144)]);
        assert_eq!(w.events(), [Event::Closed(open)]);
        assert_eq!(w.host.conn_count(), 0);
        assert!(w.host.conns.is_empty());
    }

    /// A seed for the fuzz to replay (from a failure's `[test] seed N` line); None draws one.
    const FUZZ_SEED: Option<u64> = None;

    /// The caps' bound on the table, the buffers and the packets of one step, from seed `seed`.
    fn fuzz(seed: u64, steps: usize) {
        const PAIRS: [(u32, u32); 8] = [
            (7, 1000),
            (7, 1001),
            (7, 1002),
            (7, 1003),
            (8, 1000),
            (8, 1001),
            (49_152, 1000),
            (49_153, 1001),
        ];
        let mut w = Wire::new(ChannelLimits::closed());
        w.host.device_ready(3, (HEADER + MAX_PAYLOAD) as u32);
        let mut rng = Rng::new(seed);
        let zeros = vec![0u8; 3 * MAX_PAYLOAD];
        let mut ids: Vec<ConnId> = Vec::new();
        let mut most = 0;
        // First, so that a panic in the host still shows the seed (the harness prints stdout).
        println!("[test] seed {seed}");
        for step in 0..steps {
            let mut bound = w.host.budget();
            // Calm blocks fill the table up to the caps; the others are storms.
            let calm = step / 2_000 % 2 == 1;
            // A connection the test knows, sometimes any id up to the last (released ones too).
            let last = w.host.last_id;
            let pick = |rng: &mut Rng| match (rng.below(16), ids.len()) {
                (0, _) | (_, 0) => ConnId(rng.below(last + 2)),
                (_, n) => ids[rng.below(n as u64) as usize],
            };
            let kind = match rng.below(32) {
                0 | 1 | 25 | 26 if calm => 2,
                k => k,
            };
            match kind {
                0 | 1 => {
                    let n = rng.below(120) as usize;
                    let bytes: Vec<u8> = (0..n).map(|_| rng.next() as u8).collect();
                    w.host.input(&bytes, w.now);
                }
                2..=17 => {
                    let known = pick(&mut rng);
                    let wide = if calm { 5 } else { 3 };
                    let ((host, guest), many) = match rng.below(8) {
                        0 | 1 => (w.host.ports(known).unwrap_or(PAIRS[0]), false),
                        // Guest ports of many, so the caps bind.
                        k if k < wide => {
                            let guest = 2_000 + rng.below(400) as u32;
                            ((7 + rng.below(4) as u32, guest), true)
                        }
                        _ => (PAIRS[rng.below(8) as usize], false),
                    };
                    let op = match rng.below(16) {
                        _ if many && (calm || rng.below(2) == 0) => OP_REQUEST,
                        _ if calm && w.host.state(known) == ConnState::Connecting => OP_RESPONSE,
                        k if calm => [OP_RW, OP_CREDIT_UPDATE, OP_CREDIT_REQUEST][k as usize % 3],
                        0 => rng.below(12) as u16,
                        1..=3 => OP_REQUEST,
                        4 | 5 => OP_RESPONSE,
                        6 => OP_RST,
                        7 | 8 => OP_SHUTDOWN,
                        9..=12 => OP_RW,
                        13 | 14 => OP_CREDIT_UPDATE,
                        _ => OP_CREDIT_REQUEST,
                    };
                    let len = match (op, rng.below(32)) {
                        (OP_RW, 0) => rng.below(MAX_PAYLOAD as u64 + 5_000) as usize,
                        (OP_RW, _) => rng.below(4_000) as usize,
                        _ => 0,
                    };
                    let buf_alloc = match rng.below(4) {
                        0 => 0,
                        1 => rng.below(100_000) as u32,
                        2 => rng.next() as u32,
                        _ => 262_144,
                    };
                    let h = Header {
                        src_cid: GUEST_CID,
                        dst_cid: HOST_CID,
                        src_port: guest,
                        dst_port: host,
                        len: 0,
                        kind: TYPE_STREAM,
                        op,
                        flags: rng.below(4) as u32,
                        buf_alloc,
                        fwd_cnt: rng.below(600_000) as u32,
                    };
                    let mut pkt = encode_packet(&h, &zeros[..len]);
                    if !calm && rng.below(4) == 0 {
                        // Valid but for one field.
                        let fields = [(0, 8), (8, 8), (16, 4), (20, 4), (24, 4), (28, 2)];
                        let more = [(30, 2), (32, 4), (36, 4), (40, 4)];
                        let (at, size) = match rng.below(10) as usize {
                            i @ 0..6 => fields[i],
                            i => more[i - 6],
                        };
                        let r = rng.next().to_le_bytes();
                        pkt[at..at + size].copy_from_slice(&r[..size]);
                    }
                    w.host.input(&pkt, w.now);
                }
                18 => {
                    let _ = w.host.listen(7 + rng.below(4) as u32);
                }
                19 => {
                    let port = 7 + rng.below(4) as u32;
                    if rng.below(8) == 0 {
                        w.host.unlisten(port);
                    } else if let Some(id) = w.host.accept(port) {
                        ids.push(id);
                    }
                }
                20 => {
                    let port = 1000 + rng.below(4) as u32;
                    let timeout = Duration::from_millis(1 + rng.below(20_000));
                    if let Ok(id) = w.host.connect(port, timeout, w.now) {
                        ids.push(id);
                    }
                }
                21 | 22 => {
                    let id = pick(&mut rng);
                    let max = rng.below(300_000) as usize;
                    let _ = w.host.read(id, max, w.now);
                }
                23 | 24 => {
                    let id = pick(&mut rng);
                    let n = rng.below(zeros.len() as u64) as usize;
                    let _ = w.host.write(id, &zeros[..n], w.now);
                }
                25 => {
                    let id = pick(&mut rng);
                    match rng.below(4) {
                        0 => w.host.shutdown_write(id, w.now),
                        1 => w.host.stop_reading(id, w.now),
                        2 => w.host.close(id, w.now),
                        _ => w.host.reset(id, w.now),
                    }
                }
                26 => w.host.release(pick(&mut rng)),
                27..=29 => {
                    let b = match rng.below(4) {
                        0 => 0,
                        1 => rng.below(200) as usize,
                        2 => 1 << 20,
                        _ => rng.below(4 << 20) as usize,
                    };
                    w.host.set_budget(b, w.now);
                    bound = b;
                }
                _ => {
                    let ms = match rng.below(8) {
                        0 => 10_000 + rng.below(10_000),
                        _ => rng.below(600),
                    };
                    w.now += Duration::from_millis(ms);
                    w.host.on_timer(w.now);
                }
            }
            let sent: usize = w.host.take_packets().iter().map(Vec::len).sum();
            assert!(
                sent <= bound + HEADER + MAX_PAYLOAD,
                "seed {seed} step {step}: {sent} bytes out with a budget of {bound}"
            );
            // As the loop does: a closed connection is released, and a waiting one often accepted.
            for e in w.host.take_events() {
                match e {
                    Event::Closed(id) => w.host.release(id),
                    Event::Incoming(port) if rng.below(2) == 0 => {
                        ids.extend(w.host.accept(port));
                    }
                    _ => {}
                }
            }
            if step % 64 == 0 {
                ids.retain(|&id| w.host.state(id) != ConnState::Closed);
            }
            let open = w.host.conn_count();
            assert!(open <= 256, "seed {seed} step {step}: {open} connections");
            most = most.max(open);
            // Every record's readable(); a released one holds no bytes.
            let unread: usize = w.host.conns.values().map(|c| c.rx.len()).sum();
            assert!(
                unread <= open * 262_144,
                "seed {seed} step {step}: {unread} unread bytes in {open} connections"
            );
            assert_eq!(
                w.host.conns.len(),
                open,
                "seed {seed} step {step}: a record the cap does not count"
            );
        }
        let s = w.host.stats();
        println!(
            "[test] seed {seed}: {} accepted, {} connected, {} refused, {} resets, {} violations, \
             at most {most} open",
            s.accepted, s.connected, s.refused, s.resets, s.violations
        );
    }

    #[test]
    fn random_packets_never_panic_and_stay_within_the_caps() {
        fuzz(FUZZ_SEED.unwrap_or_else(Rng::seed), 200_000);
    }

    #[test]
    fn a_busy_connection_refuses_with_nodes_texts() {
        let busy = |w: &Wire, id| w.host.save_conn(id).unwrap_err();
        let (mut w, mut g, id) = accepted_on_7();
        assert!(w.host.save_conn(id).is_ok(), "quiet");
        // Bytes from the guest that the host has not read.
        assert!(w.raw(&g.data(b"abc")).is_empty());
        assert_eq!(busy(&w, id), "data on the way");
        assert_eq!(read_len(&mut w, id, 3), 3);
        assert!(w.host.save_conn(id).is_ok());
        // A write that waits for the budget of the queue to the guest.
        w.host.set_budget(0, w.now);
        assert_eq!(w.host.write(id, b"x", w.now), Ok(0));
        assert_eq!(busy(&w, id), "data on the way");
        w.host.set_budget(1 << 30, w.now);
        assert_eq!(w.host.write(id, b"x", w.now), Ok(1));
        assert!(w.host.save_conn(id).is_ok());
        assert_eq!(ops(&w.sent()), [OP_RW]);
        // The guest's end of file, and the host's.
        assert!(w.raw(&g.pkt(OP_SHUTDOWN, SHUT_SEND, &[])).is_empty());
        assert_eq!(busy(&w, id), "a shutdown on the way");
        w.events();
        let mut g2 = GuestSock::new(1001, 7);
        let id2 = w.accepted(&mut g2);
        w.host.shutdown_write(id2, w.now);
        assert_eq!(busy(&w, id2), "a shutdown on the way");
        w.host.close(id2, w.now);
        assert_eq!(busy(&w, id2), "the connection is closing");

        // A write past the guest's credit waits for more.
        let mut w = wire();
        let mut g = GuestSock::new(1000, 7);
        g.buf_alloc = 100;
        let id = w.accepted(&mut g);
        assert_eq!(w.host.write(id, &[1; 200], w.now), Ok(100));
        assert_eq!(busy(&w, id), "data on the way");
        // A connect the guest has not answered, and connections that ended.
        let c = w.host.connect(9, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(busy(&w, c), "the connection is connecting");
        w.host.reset(id, w.now);
        assert_eq!(busy(&w, id), "the connection is closed");
        w.host.release(id);
        assert_eq!(busy(&w, id), "the connection is closed");
        assert_eq!(busy(&w, ConnId(999)), "the connection is closed");
    }

    #[test]
    fn save_conn_and_adopt_keep_the_credit_counters() {
        let mut w = wire();
        let mut g = GuestSock::new(1000, 7);
        g.buf_alloc = 65_536;
        let id = w.accepted(&mut g);
        // Traffic both ways first, so every counter has moved.
        assert!(w.raw(&g.data(&[1; 10_240])).is_empty());
        assert_eq!(read_len(&mut w, id, 10_240), 10_240);
        assert_eq!(w.host.write(id, &[2; 6_144], w.now), Ok(6_144));
        for p in w.sent() {
            g.take(&p);
        }
        assert_eq!(g.app_read(6_144).len(), 6_144);
        assert!(w.raw(&g.pkt(OP_CREDIT_UPDATE, 0, &[])).is_empty());
        let s = w.host.save_conn(id).expect("a quiet connection");
        let want = ConnSave {
            local_port: 7,
            remote_port: 1000,
            rx_cnt: 10_240,
            fwd_cnt: 10_240,
            sent_fwd: 10_240,
            peer_buf_alloc: 65_536,
            peer_fwd_cnt: 6_144,
            tx_cnt: 6_144,
        };
        assert_eq!(s, want);
        let j = s.to_json();
        let keys: Vec<&str> = j.as_object().unwrap().keys().map(String::as_str).collect();
        let mut node = CONN_KEYS.to_vec();
        node.sort_unstable();
        assert_eq!(keys, node, "Node's keys");
        assert_eq!(j["peerBufAlloc"], 65_536);
        assert_eq!(ConnSave::from_json(&j), Ok(s.clone()));
        let mut bad = j.clone();
        bad["txCnt"] = (-1).into();
        assert_eq!(
            ConnSave::from_json(&bad),
            Err("txCnt: not a number from 0 to 2^32 - 1".to_string())
        );

        // A new host takes it over: established, counters as saved.
        let mut w2 = wire();
        let id2 = w2.host.adopt(&s).expect("adopted");
        assert_eq!(w2.host.state(id2), ConnState::Established);
        assert_eq!(w2.host.ports(id2), Some((7, 1000)));
        assert_eq!(w2.host.save_conn(id2), Ok(want.clone()));
        assert_eq!(w2.host.established(), [(1000, 7)]);
        // 4 KiB from each side goes on the saved credit: no stall, no reset.
        assert!(w2.raw(&g.data(&[3; 4_096])).is_empty());
        assert_eq!(read_len(&mut w2, id2, 4_096), 4_096);
        assert_eq!(w2.host.write(id2, &[4; 4_096], w2.now), Ok(4_096));
        let sent = w2.sent();
        assert_eq!(ops(&sent), [OP_RW], "no CREDIT_REQUEST");
        assert_eq!(
            sent[0].h.fwd_cnt,
            10_240 + 4_096,
            "the guest's view goes on"
        );
        for p in &sent {
            g.take(p);
        }
        assert!(g.established && !g.was_reset);
        let after = w2.host.save_conn(id2).unwrap();
        assert_eq!(
            (after.rx_cnt, after.tx_cnt),
            (want.rx_cnt + 4_096, want.tx_cnt + 4_096)
        );
        assert_eq!(w2.host.stats().violations, 0);
        // The pair is taken, and a host that is down adopts nothing.
        let taken = w2.host.adopt(&s).unwrap_err();
        assert_eq!(
            taken,
            err(VsockCode::Eaddrinuse, "vsock connection 7:1000 exists")
        );
        w2.host.shutdown("the kernel exited");
        let down = w2.host.adopt(&s).unwrap_err();
        assert_eq!(down, err(VsockCode::Econnaborted, "the kernel exited"));
    }

    #[test]
    fn established_lists_every_connection_not_closed() {
        let (mut w, _g, id) = accepted_on_7();
        let c = w.host.connect(9, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(ops(&w.sent()), [OP_REQUEST]);
        let mut g2 = GuestSock::new(1001, 7);
        let closed = w.accepted(&mut g2);
        w.host.reset(closed, w.now);
        let mut all = w.host.established();
        all.sort_unstable();
        assert_eq!(all, [(9, FIRST_HOST_PORT), (1000, 7)]);
        assert_eq!(w.host.ports(c), Some((FIRST_HOST_PORT, 9)));
        assert_eq!(w.host.ports(id), Some((7, 1000)));
    }

    #[test]
    fn a_connect_skips_ports_in_use_and_wraps_after_the_last() {
        let mut w = wire();
        let from = |w: &mut Wire, guest_port: u32| {
            let id = w.host.connect(guest_port, CONNECT_TIMEOUT, w.now).unwrap();
            w.host.ports(id).map(|(local, _)| local)
        };
        // A port the host listens on, and a pair already open, are skipped.
        w.host.listen(FIRST_HOST_PORT).unwrap();
        assert_eq!(from(&mut w, 9), Some(FIRST_HOST_PORT + 1));
        w.host.next_port = FIRST_HOST_PORT + 1;
        assert_eq!(from(&mut w, 9), Some(FIRST_HOST_PORT + 2));
        // The same host port to another guest port is a pair of its own.
        w.host.next_port = FIRST_HOST_PORT + 1;
        assert_eq!(from(&mut w, 10), Some(FIRST_HOST_PORT + 1));
        // After 2^32 - 2 the next is 49,152 again, past the ports in use there.
        w.host.next_port = LAST_PORT;
        assert_eq!(from(&mut w, 9), Some(LAST_PORT));
        assert_eq!(from(&mut w, 9), Some(FIRST_HOST_PORT + 3));
    }

    #[test]
    fn an_unlisten_releases_the_connections_it_resets() {
        let mut w = wire();
        w.host.listen(7).unwrap();
        for port in [1000, 1001] {
            assert_eq!(
                ops(&w.raw(&GuestSock::new(port, 7).request())),
                [OP_RESPONSE]
            );
        }
        w.events();
        w.host.unlisten(7);
        assert_eq!(ops(&w.sent()), [OP_RST, OP_RST]);
        w.events();
        assert_eq!(
            w.host.conns.len(),
            0,
            "records left: {:?}",
            w.host.conns.keys()
        );
        assert_eq!(w.host.conn_count(), 0);
    }

    #[test]
    fn a_restored_host_connects_from_another_port() {
        let mut w = wire();
        assert_eq!(w.host.next_port, FIRST_HOST_PORT);
        w.host.restored(12_345);
        assert_eq!(w.host.next_port, FIRST_HOST_PORT + 12_345);
        let c = w.host.connect(9, CONNECT_TIMEOUT, w.now).unwrap();
        assert_eq!(w.host.ports(c), Some((FIRST_HOST_PORT + 12_345, 9)));
        w.host.restored(u32::MAX);
        assert!((FIRST_HOST_PORT..LAST_PORT).contains(&w.host.next_port));
    }
}
