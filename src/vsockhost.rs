// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The host end of the vsock protocol (Node's VsockHost in js/core/vsock.ts) as a pure state
//! machine: packets in and out, events for the caller, a clock passed in; no I/O of its own.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::time::{Duration, Instant};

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
const OWED_ORDER: [u16; 5] = [
    OP_RST,
    OP_REQUEST,
    OP_RESPONSE,
    OP_CREDIT_UPDATE,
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
pub(crate) enum VsockCode {
    Econnrefused,
    Etimedout,
    Econnaborted,
    Econnreset,
    Epipe,
    Eaddrinuse,
    Einval,
    Enobufs,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct VsockError {
    pub code: VsockCode,
    pub message: String,
}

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
    /// Bytes landed in an empty buffer.
    Readable(ConnId),
    /// A write that stopped for credit or budget can go on.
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
}

/// One connection; a closed one keeps its record (and the bytes the guest sent before an RST).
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
    /// A connect's timeout, for its message.
    timeout: Duration,
    connect_at: Option<Instant>,
    retry_at: Option<Instant>,
    reset: Option<VsockError>,
}

fn bit(op: u16) -> u8 {
    1 << op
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
            timeout: CONNECT_TIMEOUT,
            connect_at: None,
            retry_at: None,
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
            flags: 0,
            buf_alloc,
            fwd_cnt: self.fwd_cnt,
        }
    }

    fn timer(&mut self, t: Timer) -> &mut Option<Instant> {
        match t {
            Timer::Connect => &mut self.connect_at,
            Timer::Credit => &mut self.retry_at,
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

/// What an id the host does not know answers.
fn unknown() -> VsockError {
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
    by_ports: HashMap<(u32, u32), ConnId>,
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
            by_ports: HashMap::new(),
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
        }
    }

    /// The kernel's driver started: its CID, and the largest packet it takes.
    pub(crate) fn device_ready(&mut self, guest_cid: u32, rx_max: u32) {
        self.guest_cid = u64::from(guest_cid);
        if rx_max as usize > HEADER {
            self.max_payload = (rx_max as usize - HEADER).min(MAX_PAYLOAD);
        }
    }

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
            self.receive(id, &h, payload, now);
            return;
        }
        if h.op != OP_REQUEST {
            self.refuse(&h);
            return;
        }
        if !self.listeners.contains_key(&h.dst_port) {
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
        self.send(id, OP_RESPONSE, now);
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
                Timer::Connect => self.connect_timed_out(id, now),
                Timer::Credit => self.credit_retry(id, now),
            }
        }
    }

    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        self.timers.first().map(|&(at, ..)| at)
    }

    pub(crate) fn listen(&mut self, port: u32) -> Result<(), VsockError> {
        check_port(port)?;
        if self.listeners.contains_key(&port) {
            return Err(VsockError::new(
                VsockCode::Eaddrinuse,
                format!("vsock port {port} is already listening"),
            ));
        }
        self.listeners.insert(port, VecDeque::new());
        Ok(())
    }

    pub(crate) fn unlisten(&mut self, port: u32) {
        self.listeners.remove(&port);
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
        self.send(id, OP_REQUEST, now);
        Ok(id)
    }

    /// (host port, guest port).
    pub(crate) fn ports(&self, id: ConnId) -> Option<(u32, u32)> {
        self.conns.get(&id).map(|c| (c.local, c.remote))
    }

    /// Closed for an id the host does not know.
    pub(crate) fn state(&self, id: ConnId) -> ConnState {
        self.conns.get(&id).map_or(ConnState::Closed, |c| c.state)
    }

    pub(crate) fn readable(&self, id: ConnId) -> usize {
        self.conns.get(&id).map_or(0, |c| c.rx.len())
    }

    /// At most `max` unread bytes; only what is taken here gives the guest credit again.
    pub(crate) fn read(&mut self, id: ConnId, max: usize, now: Instant) -> Got {
        let Some(c) = self.conns.get_mut(&id) else {
            return Got::Reset(unknown());
        };
        if c.rx.is_empty() {
            return match (c.state, &c.reset) {
                (ConnState::Closed, Some(e)) => Got::Reset(e.clone()),
                (ConnState::Closed, None) => Got::Eof,
                _ => Got::Wait,
            };
        }
        let n = max.min(c.rx.len());
        let (a, b) = c.rx.as_slices();
        let k = a.len().min(n);
        let mut bytes = Vec::with_capacity(n);
        bytes.extend_from_slice(&a[..k]);
        bytes.extend_from_slice(&b[..n - k]);
        c.rx.drain(..n);
        self.consume(id, n, now);
        Got::Bytes(bytes)
    }

    /// Sends what the guest's credit and the budget let go now; returns how many bytes that is.
    pub(crate) fn write(
        &mut self,
        id: ConnId,
        data: &[u8],
        now: Instant,
    ) -> Result<usize, VsockError> {
        let Some(c) = self.conns.get(&id) else {
            return Err(unknown());
        };
        match c.state {
            ConnState::Closed => {
                return Err(c.reset.clone().unwrap_or_else(|| {
                    VsockError::new(VsockCode::Epipe, "the connection is closed")
                }));
            }
            ConnState::Connecting => return Ok(0),
            ConnState::Established | ConnState::Closing => {}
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
                    self.send(id, OP_CREDIT_REQUEST, now);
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
            .filter(|&&id| self.state(id) == ConnState::Closed)
            .count();
        self.by_ports.len() + owing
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
            OP_RW => self.data(id, payload),
            OP_RST => {
                if connecting {
                    let e = VsockError::new(
                        VsockCode::Econnrefused,
                        format!("vsock connect to port {}: refused by the guest", c.remote),
                    );
                    self.stats.refused += 1;
                    self.events.push(Event::ConnectFailed(id, e));
                }
                self.end(id, true, true);
                return;
            }
            OP_CREDIT_REQUEST => self.send(id, OP_CREDIT_UPDATE, now),
            // A CREDIT_UPDATE carries only the counters taken above.
            _ => {}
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
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if bytes.is_empty() || !matches!(c.state, ConnState::Established | ConnState::Closing) {
            return;
        }
        c.rx_cnt = c.rx_cnt.wrapping_add(bytes.len() as u32);
        self.stats.bytes_in += bytes.len() as u64;
        let was_empty = c.rx.is_empty();
        c.rx.extend(bytes);
        if was_empty {
            self.events.push(Event::Readable(id));
        }
    }

    /// The reader took `n` bytes: the guest is told once its view of our room runs low.
    fn consume(&mut self, id: ConnId, n: usize, now: Instant) {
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
            self.send(id, OP_CREDIT_UPDATE, now);
        }
    }

    /// A control packet of `id`: out now while the budget lasts, else owed as a flag.
    fn send(&mut self, id: ConnId, op: u16, now: Instant) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if self.budget == 0 {
            c.owe(op);
            self.owed.insert(id);
            return;
        }
        let h = c.header(op, self.guest_cid, self.limits.vsock_buffer);
        let stalled = c.stalled;
        self.push(encode_packet(&h, &[]));
        if op == OP_CREDIT_REQUEST && stalled {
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
                self.send(id, op, now);
            }
        }
        if self.conns.get(&id).is_none_or(|c| c.owed == 0) {
            self.owed.remove(&id);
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

    fn connect_timed_out(&mut self, id: ConnId, now: Instant) {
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
        self.rst(id, now);
    }

    fn credit_retry(&mut self, id: ConnId, now: Instant) {
        if self.conns.get(&id).is_some_and(|c| c.stalled) {
            self.send(id, OP_CREDIT_REQUEST, now);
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

    /// RST from the host's side; the connection ends at once.
    fn rst(&mut self, id: ConnId, now: Instant) {
        if self.state(id) == ConnState::Closed {
            return;
        }
        self.send(id, OP_RST, now);
        self.end(id, true, false);
    }

    /// The connection is gone, reset or in order (vsock.ts:780-802); its record stays.
    fn end(&mut self, id: ConnId, reset: bool, by_peer: bool) {
        let Some(c) = self.conns.get_mut(&id) else {
            return;
        };
        if c.state == ConnState::Closed {
            return;
        }
        let was_established = c.state != ConnState::Connecting;
        c.state = ConnState::Closed;
        c.stalled = false;
        if reset {
            let why = if by_peer {
                "the guest reset the connection"
            } else {
                "the connection was reset"
            };
            c.reset = Some(VsockError::new(VsockCode::Econnreset, why));
            // A reset here drops what is unread; the guest's leaves it to be read first.
            if !by_peer {
                c.rx = VecDeque::new();
            }
        }
        let key = (c.local, c.remote);
        self.by_ports.remove(&key);
        self.disarm(id, Timer::Connect);
        self.disarm(id, Timer::Credit);
        self.starved.remove(&id);
        if reset && was_established {
            self.stats.resets += 1;
        }
        self.events.push(Event::Closed(id));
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
}
