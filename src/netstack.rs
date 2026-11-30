// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The guest's network stack (Node's js/core/net.ts without its tunnel): it answers the guest's
//! frames and reaches the host only through `Backend`, so it does no I/O of its own.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt::Write;
use std::net::{Ipv4Addr, SocketAddrV4};
use std::time::{Duration, Instant};

use crate::disk::Log;
use crate::netpolicy::{Kind, Policy, Refusals};

pub(crate) const GATEWAY: Ipv4Addr = Ipv4Addr::new(10, 0, 2, 2);
pub(crate) const DNS: Ipv4Addr = Ipv4Addr::new(10, 0, 2, 3);
/// The address DHCP hands out, in the subnet 10.0.2.0/24.
pub(crate) const GUEST: Ipv4Addr = Ipv4Addr::new(10, 0, 2, 15);
pub(crate) const GATEWAY_MAC: [u8; 6] = [0x52, 0x55, 0x0a, 0x00, 0x02, 0x02];
pub(crate) const DEFAULT_MAC: [u8; 6] = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
pub(crate) const MAX_FRAME: usize = 14 + 65535;
/// DNS lookups in flight; a query past it gets SERVFAIL at once.
pub(crate) const MAX_LOOKUPS: usize = 256;
/// The longest DNS label in bytes (RFC 1035 2.3.4); a query with a longer one is dropped.
pub(crate) const MAX_LABEL: usize = 63;
/// The longest dotted DNS name in bytes; a query for a longer one is dropped.
pub(crate) const MAX_NAME: usize = 255;

/// A flow with no datagram either way for this long is closed.
const UDP_IDLE: Duration = Duration::from_secs(60);

/// Guest-to-host bytes the backend may hold; the window and what is taken stop there.
pub(crate) const RCVBUF: usize = 256 * 1024;
/// Host-to-guest bytes queued before the backend is paused.
pub(crate) const SNDBUF_HIGH: usize = 512 * 1024;

/// The retransmit timeout starts here and doubles on each retry, up to `RTO_MAX`.
const RTO_MIN: Duration = Duration::from_secs(1);
const RTO_MAX: Duration = Duration::from_secs(8);
/// Retransmits without an ACK before the connection is reset.
const MAX_RETRIES: u32 = 8;
/// A connect the backend has not answered this long after the SYN is reset.
const CONNECT_TIMEOUT: Duration = Duration::from_secs(30);
/// The MSS of our SYN-ACK; the guest's segments may be larger (TSO).
const MSS: u16 = 1460;
/// Our window scale, sent when the guest offered scaling.
const WSCALE: u8 = 4;
/// The largest shift the guest may ask for (RFC 7323).
const MAX_WSCALE: u8 = 14;
/// The guest's MSS without the option.
const DEFAULT_MSS: u16 = 536;
/// The guest's MSS is kept at least Linux's `tcp_min_snd_mss` and at most what one packet holds.
const MIN_MSS: usize = 48;
const MAX_SEGMENT: usize = 65535 - 40;
/// Ethernet, IPv4 and TCP headers without options.
const TCP_HEADERS: usize = 54;
const NO_DATA: (&[u8], &[u8]) = (&[], &[]);

const FIN: u8 = 1;
const SYN: u8 = 2;
const RST: u8 = 4;
const PSH: u8 = 8;
const ACK: u8 = 16;

const SUBNET: u32 = 0x0a00_0200;
const NETMASK: u32 = 0xffff_ff00;
const ETH_ARP: u16 = 0x0806;
const ETH_IP: u16 = 0x0800;
const PROTO_ICMP: u8 = 1;
const PROTO_TCP: u8 = 6;
const PROTO_UDP: u8 = 17;
const DHCP_MAGIC: u32 = 0x6382_5363;
const LEASE_SECS: u32 = 86400;
const DNS_TTL: u32 = 60;
const NOERROR: u8 = 0;
const SERVFAIL: u8 = 2;
const NXDOMAIN: u8 = 3;
/// The largest UDP payload an IPv4 packet carries.
const MAX_UDP_PAYLOAD: usize = 65535 - 20 - 8;

/// A TCP connection, numbered from 1; never reused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ConnId(pub u64);

/// A UDP flow, numbered from 1; never reused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct FlowId(pub u64);

/// A DNS lookup, numbered from 1; never reused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct QueryId(pub u64);

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct NetError {
    /// ECONNREFUSED: the remote port is closed.
    pub refused: bool,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum LookupError {
    /// NXDOMAIN.
    NotFound,
    /// SERVFAIL, with the reason for the log.
    Failed(String),
}

/// What a backend reports, through the loop, for its connections, flows and lookups.
#[derive(Debug, PartialEq)]
pub(crate) enum Event {
    Connected(ConnId),
    Data(ConnId, Vec<u8>),
    /// The remote side half-closed.
    End(ConnId),
    /// Data written earlier was sent; `buffered` went down.
    Drained(ConnId),
    /// The last event of a connection; None for a clean close.
    Closed(ConnId, Option<NetError>),
    Datagram(FlowId, Vec<u8>),
    /// The last event of a flow.
    FlowClosed(FlowId, Option<NetError>),
    Lookup(QueryId, Result<Vec<Ipv4Addr>, LookupError>),
}

/// Node's NetBackend (net.ts:102-123). Calls never block; answers come back as `Event`s, never
/// inside the call. A call with an unknown or closed id does nothing.
pub(crate) trait Backend {
    fn connect(&mut self, id: ConnId, to: SocketAddrV4);
    fn write(&mut self, id: ConnId, data: &[u8]);
    /// Half-close.
    fn end(&mut self, id: ConnId);
    /// No events follow.
    fn destroy(&mut self, id: ConnId);
    /// After it, at most one more `Data` (the read in progress) until `resume`; the stack resets
    /// a connection that gets a second.
    fn pause(&mut self, id: ConnId);
    fn resume(&mut self, id: ConnId);
    /// Bytes written, not yet sent.
    fn buffered(&self, id: ConnId) -> usize;
    fn has_udp(&self) -> bool;
    fn udp_open(&mut self, id: FlowId, to: SocketAddrV4);
    fn udp_send(&mut self, id: FlowId, data: &[u8]);
    fn udp_close(&mut self, id: FlowId);
    fn lookup(&mut self, id: QueryId, name: &str);
    /// The address stands for a name the backend resolves itself (Wisp's): no address rule applies.
    fn is_name_address(&self, _a: Ipv4Addr) -> bool {
        false
    }
    fn close_all(&mut self);
}

/// The receive queue, as the stack sees it.
pub(crate) trait Output {
    /// False: over the cap, dropped and counted.
    fn push(&mut self, frame: Vec<u8>) -> bool;
    fn fits(&self, len: usize) -> bool;
    /// TCP held back: call `NetStack::on_room` after the guest takes frames.
    fn want_room(&mut self);
}

#[derive(Clone, Debug)]
pub(crate) struct StackConfig {
    /// The guest's MAC until its frames say otherwise.
    pub mac: [u8; 6],
    /// Handed out by DHCP (option 26) when set.
    pub mtu: Option<u16>,
    pub policy: Policy,
    /// Seeds the TCP initial sequence numbers.
    pub seed: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct StackStats {
    /// Frames from the guest.
    pub frames: u64,
    /// Frames dropped for a length that does not parse: an IPv4 header's, a DNS name's, a TCP
    /// header's or one of its options'.
    pub malformed: u64,
    pub tcp_opened: u64,
    pub udp_opened: u64,
    /// DNS queries that parsed.
    pub dns: u64,
}

/// What a DNS reply needs of its query.
struct Query {
    /// The header and the question, which the reply repeats.
    head: Vec<u8>,
    guest: Ipv4Addr,
    port: u16,
    /// The address the guest asked, which answers.
    server: Ipv4Addr,
}

struct Pending {
    /// The dotted name as the guest sent it.
    name: Vec<u8>,
    query: Query,
}

/// A guest port's UDP flow to one remote.
struct Flow {
    key: (u16, Ipv4Addr, u16),
    /// The IP header and first 8 bytes of the guest's last datagram, for ICMP.
    quote: Vec<u8>,
    last: Instant,
    /// Position in `lru`.
    tick: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TcpState {
    /// The backend is connecting; the guest has no SYN-ACK yet.
    Connecting,
    SynRcvd,
    Established,
    /// Gone: `put_conn` drops it.
    Closed,
}

/// A TCP header from the guest; `hl` is its length with the options.
struct Segment {
    sport: u16,
    dport: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    win: u16,
    hl: usize,
    mss: Option<u16>,
    wscale: Option<u8>,
}

impl Segment {
    /// None when the header or an option runs past the segment.
    fn parse(t: &[u8]) -> Option<Segment> {
        if t.len() < 20 {
            return None;
        }
        let hl = usize::from(t[12] >> 4) * 4;
        if hl < 20 || hl > t.len() {
            return None;
        }
        let mut s = Segment {
            sport: be16(t, 0),
            dport: be16(t, 2),
            seq: be32(t, 4),
            ack: be32(t, 8),
            flags: t[13],
            win: be16(t, 14),
            hl,
            mss: None,
            wscale: None,
        };
        // 0 ends the options, 1 is one byte, any other is max(2, its length) bytes.
        let mut i = 20;
        while i < hl && t[i] != 0 {
            if t[i] == 1 {
                i += 1;
                continue;
            }
            let n = usize::from(*t[..hl].get(i + 1)?).max(2);
            if i + n > hl {
                return None;
            }
            match (t[i], n) {
                (2, 4..) => s.mss = Some(be16(t, i + 2)),
                (3, 3..) => s.wscale = Some(t[i + 2].min(MAX_WSCALE)),
                _ => {}
            }
            i += n;
        }
        Some(s)
    }
}

/// The fields of a segment to the guest.
#[derive(Clone, Copy)]
struct Head {
    /// The remote, as the guest sees it.
    from: SocketAddrV4,
    gport: u16,
    seq: u32,
    /// Sent only with ACK.
    ack: u32,
    flags: u8,
    wnd: u16,
}

/// A guest connection, terminated here (net.ts's TcpConn).
struct Conn {
    id: ConnId,
    /// The remote, as the guest sees it.
    remote: SocketAddrV4,
    gport: u16,
    irs: u32,
    rcv_nxt: u32,
    iss: u32,
    snd_una: u32,
    snd_nxt: u32,
    /// The highest sequence sent: a go-back rewinds `snd_nxt` only, so ACKs of first copies count.
    snd_max: u32,
    /// Our largest segment: the guest's MSS.
    mss: usize,
    snd_wscale: u8,
    rcv_wscale: u8,
    /// The right edge of the guest's window.
    snd_wl: u32,
    /// From `snd_una`: in flight, then unsent.
    sendq: VecDeque<u8>,
    state: TcpState,
    /// The backend ended: a FIN after the data.
    remote_eof: bool,
    /// The FIN is before `snd_nxt`.
    fin_sent: bool,
    fin_acked: bool,
    guest_fin: bool,
    paused: bool,
    /// A `Data` came while paused: the one read the pause contract allows.
    late_data: bool,
    rto: Duration,
    retries: u32,
    /// The connect deadline while connecting, then the retransmit timer.
    timer: Option<Instant>,
    /// The last window queued for the guest, in bytes.
    last_wnd: usize,
    /// An ACK did not fit in the receive queue: `on_room` sends it.
    ack_owed: bool,
}

impl Conn {
    fn new(id: ConnId, remote: SocketAddrV4, s: &Segment, iss: u32) -> Conn {
        Conn {
            id,
            remote,
            gport: s.sport,
            irs: s.seq,
            rcv_nxt: s.seq.wrapping_add(1),
            iss,
            snd_una: iss,
            snd_nxt: iss,
            snd_max: iss,
            mss: usize::from(s.mss.unwrap_or(DEFAULT_MSS)).clamp(MIN_MSS, MAX_SEGMENT),
            snd_wscale: s.wscale.unwrap_or(0),
            rcv_wscale: if s.wscale.is_some() { WSCALE } else { 0 },
            snd_wl: iss.wrapping_add(1).wrapping_add(u32::from(s.win)),
            sendq: VecDeque::new(),
            state: TcpState::Connecting,
            remote_eof: false,
            fin_sent: false,
            fin_acked: false,
            guest_fin: false,
            paused: false,
            late_data: false,
            rto: RTO_MIN,
            retries: 0,
            timer: None,
            last_wnd: 0,
            ack_owed: false,
        }
    }

    fn key(&self) -> (u16, Ipv4Addr, u16) {
        (self.gport, *self.remote.ip(), self.remote.port())
    }

    /// From `snd_una` to `snd_nxt`, the SYN and FIN included.
    fn in_flight(&self) -> usize {
        self.snd_nxt.wrapping_sub(self.snd_una) as usize
    }

    fn advance(&mut self, n: u32) {
        self.snd_nxt = self.snd_nxt.wrapping_add(n);
        if seq_lt(self.snd_max, self.snd_nxt) {
            self.snd_max = self.snd_nxt;
        }
    }

    fn arm(&mut self, now: Instant) {
        if self.timer.is_none() {
            self.timer = Some(now + self.rto);
        }
    }

    /// A header with the window left by the backend's `buffered` bytes.
    fn head(&self, flags: u8, seq: u32, buffered: usize) -> Head {
        let wnd = (RCVBUF.saturating_sub(buffered) >> self.rcv_wscale).min(0xffff) as u16;
        Head {
            from: self.remote,
            gport: self.gport,
            seq,
            ack: self.rcv_nxt,
            flags,
            wnd,
        }
    }

    /// The length of the first frame the timer sends: a go-back-N resend or a probe.
    fn timer_frame(&self) -> Option<usize> {
        if self.state != TcpState::Established {
            return None;
        }
        if self.snd_nxt != self.snd_una {
            let room = seq_diff(self.snd_wl, self.snd_una).max(0) as usize;
            return Some(TCP_HEADERS + self.sendq.len().min(room).min(self.mss));
        }
        (!self.sendq.is_empty()).then_some(TCP_HEADERS)
    }
}

pub(crate) struct NetStack {
    mtu: Option<u16>,
    policy: Policy,
    log: Log,
    /// Where replies go: the source of the guest's last IPv4 frame, ARP request or DHCP ACK.
    guest_mac: [u8; 6],
    ip_id: u16,
    stats: StackStats,
    refusals: Refusals,
    dns_off_logged: bool,
    last_query: u64,
    lookups: BTreeMap<QueryId, Pending>,
    flows: BTreeMap<FlowId, Flow>,
    flow_keys: HashMap<(u16, Ipv4Addr, u16), FlowId>,
    /// Flows by last activity, oldest first.
    lru: BTreeMap<u64, FlowId>,
    last_flow: u64,
    tick: u64,
    /// The last UDP failure logged, one value for the stack; a datagram clears it.
    udp_error: Option<String>,
    seed: u64,
    /// Open connections; one being worked on is out of `conns` and `timers`.
    conns: BTreeMap<ConnId, Conn>,
    conn_keys: HashMap<(u16, Ipv4Addr, u16), ConnId>,
    /// Retransmit timers, earliest first.
    timers: BTreeSet<(Instant, ConnId)>,
    last_conn: u64,
    tcp_cap_logged: bool,
}

impl NetStack {
    pub(crate) fn new(cfg: StackConfig, log: Log) -> NetStack {
        NetStack {
            mtu: cfg.mtu,
            policy: cfg.policy,
            log,
            guest_mac: cfg.mac,
            ip_id: 1,
            stats: StackStats::default(),
            refusals: Refusals::new(),
            dns_off_logged: false,
            last_query: 0,
            lookups: BTreeMap::new(),
            flows: BTreeMap::new(),
            flow_keys: HashMap::new(),
            lru: BTreeMap::new(),
            last_flow: 0,
            tick: 0,
            udp_error: None,
            seed: cfg.seed,
            conns: BTreeMap::new(),
            conn_keys: HashMap::new(),
            timers: BTreeSet::new(),
            last_conn: 0,
            tcp_cap_logged: false,
        }
    }

    /// A frame from the guest.
    pub(crate) fn input(
        &mut self,
        f: &[u8],
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        self.stats.frames += 1;
        if f.len() < 14 {
            return;
        }
        match be16(f, 12) {
            ETH_ARP => self.arp(f, out),
            ETH_IP => self.ipv4(f, now, out, be),
            _ => {}
        }
    }

    pub(crate) fn event(
        &mut self,
        ev: Event,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        match ev {
            Event::Lookup(id, res) => self.lookup_done(id, res, out, be),
            Event::Datagram(id, d) => self.flow_datagram(id, &d, now, out),
            Event::FlowClosed(id, err) => self.flow_closed(id, err, out),
            ev @ (Event::Connected(_)
            | Event::Data(..)
            | Event::End(_)
            | Event::Drained(_)
            | Event::Closed(..)) => self.conn_event(ev, now, out, be),
        }
    }

    /// Closes idle flows and runs every TCP timer due at `now`.
    pub(crate) fn on_timer(&mut self, now: Instant, out: &mut dyn Output, be: &mut dyn Backend) {
        while let Some((&tick, &id)) = self.lru.first_key_value() {
            let Some(fl) = self.flows.get(&id) else {
                self.lru.remove(&tick);
                continue;
            };
            if fl.last + UDP_IDLE > now {
                break;
            }
            self.close_flow(id, be);
        }
        while let Some(&(at, id)) = self.timers.first() {
            if at > now {
                break;
            }
            self.timers.pop_first();
            let Some(mut c) = self.take_conn(id) else {
                continue;
            };
            c.timer = None;
            self.conn_timer(&mut c, now, out, be);
            self.put_conn(c);
        }
    }

    /// The guest took frames: TCP held back by the receive queue goes on, in id order.
    pub(crate) fn on_room(&mut self, now: Instant, out: &mut dyn Output, be: &mut dyn Backend) {
        let ids: Vec<ConnId> = self.conns.keys().copied().collect();
        for id in ids {
            if let Some(mut c) = self.take_conn(id) {
                self.flush(&mut c, now, out, be);
                if c.ack_owed {
                    self.tcp_control(&mut c, ACK, out, be);
                }
                self.put_conn(c);
            }
        }
    }

    /// The earliest of the UDP idle deadline and the TCP timers.
    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        let udp = self
            .lru
            .first_key_value()
            .and_then(|(_, id)| self.flows.get(id))
            .map(|fl| fl.last + UDP_IDLE);
        let tcp = self.timers.first().map(|&(at, _)| at);
        match (udp, tcp) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
    }

    /// Forgets every lookup in flight, their answers find nothing, and closes every flow and
    /// connection; the guest gets no RST (as Node).
    pub(crate) fn close(&mut self, be: &mut dyn Backend) {
        self.lookups.clear();
        for id in std::mem::take(&mut self.flows).into_keys() {
            be.udp_close(id);
        }
        self.flow_keys.clear();
        self.lru.clear();
        for id in std::mem::take(&mut self.conns).into_keys() {
            be.destroy(id);
        }
        self.conn_keys.clear();
        self.timers.clear();
    }

    pub(crate) fn stats(&self) -> StackStats {
        self.stats
    }

    pub(crate) fn tcp_count(&self) -> usize {
        self.conns.len()
    }

    pub(crate) fn udp_count(&self) -> usize {
        self.flows.len()
    }

    pub(crate) fn lookup_count(&self) -> usize {
        self.lookups.len()
    }

    /// Every TCP send queue together.
    pub(crate) fn queued_bytes(&self) -> usize {
        self.conns.values().map(|c| c.sendq.len()).sum()
    }

    /// The host address for a guest destination; None for what is never remote (net.ts:692-698).
    fn backend_host(&self, dst: Ipv4Addr) -> Option<Ipv4Addr> {
        if dst == GATEWAY {
            return self.policy.host_loopback.then_some(Ipv4Addr::LOCALHOST);
        }
        let first = dst.octets()[0];
        if in_subnet(dst)
            || dst == Ipv4Addr::BROADCAST
            || first >> 4 == 14
            || first == 0
            || first == 127
        {
            return None;
        }
        Some(dst)
    }

    fn log(&self, line: &str) {
        (self.log)(line);
    }

    // --- ARP and IPv4 -------------------------------------------------------------

    fn arp(&mut self, f: &[u8], out: &mut dyn Output) {
        if f.len() < 42 || be16(f, 20) != 1 {
            return;
        }
        let tip = ip_at(f, 38);
        let sip = ip_at(f, 28);
        if tip == sip || tip == GUEST || !in_subnet(tip) {
            return;
        }
        let mut mac = [0u8; 6];
        mac.copy_from_slice(&f[22..28]);
        self.guest_mac = mac;
        let mut r = vec![0u8; 42];
        r[0..6].copy_from_slice(&mac);
        r[6..12].copy_from_slice(&GATEWAY_MAC);
        put16(&mut r, 12, ETH_ARP);
        put16(&mut r, 14, 1);
        put16(&mut r, 16, ETH_IP);
        r[18] = 6;
        r[19] = 4;
        put16(&mut r, 20, 2);
        r[22..28].copy_from_slice(&GATEWAY_MAC);
        r[28..32].copy_from_slice(&tip.octets());
        r[32..38].copy_from_slice(&mac);
        r[38..42].copy_from_slice(&sip.octets());
        out.push(r);
    }

    fn ipv4(&mut self, f: &[u8], now: Instant, out: &mut dyn Output, be: &mut dyn Backend) {
        if f.len() < 34 || f[14] >> 4 != 4 {
            return;
        }
        let ihl = usize::from(f[14] & 15) * 4;
        let total = usize::from(be16(f, 16));
        let end = if total == 0 {
            f.len()
        } else {
            f.len().min(14 + total)
        };
        let l4 = 14 + ihl;
        if ihl < 20 || l4 > end {
            self.stats.malformed += 1;
            return;
        }
        if be16(f, 20) & 0x3fff != 0 {
            return; // fragments: unsupported
        }
        self.guest_mac.copy_from_slice(&f[6..12]);
        let (src, dst) = (ip_at(f, 26), ip_at(f, 30));
        let ip = &f[14..end];
        match f[23] {
            PROTO_UDP => self.udp_input(ip, ihl, (src, dst), now, out, be),
            PROTO_ICMP => self.icmp_input(ip, ihl, src, dst, out),
            PROTO_TCP => self.tcp_input(&ip[ihl..], dst, now, out, be),
            _ => {}
        }
    }

    /// An Ethernet and IPv4 header to `mac` with `l4len` zero bytes after it; None when the
    /// packet would pass 65535 bytes.
    fn ip_frame(
        &mut self,
        src: Ipv4Addr,
        dst: Ipv4Addr,
        proto: u8,
        l4len: usize,
        mac: [u8; 6],
    ) -> Option<Vec<u8>> {
        let total = u16::try_from(20 + l4len).ok()?;
        let mut f = vec![0u8; 34 + l4len];
        f[0..6].copy_from_slice(&mac);
        f[6..12].copy_from_slice(&GATEWAY_MAC);
        put16(&mut f, 12, ETH_IP);
        f[14] = 0x45;
        put16(&mut f, 16, total);
        self.ip_id = self.ip_id.wrapping_add(1);
        put16(&mut f, 18, self.ip_id);
        put16(&mut f, 20, 0x4000); // DF
        f[22] = 64;
        f[23] = proto;
        f[26..30].copy_from_slice(&src.octets());
        f[30..34].copy_from_slice(&dst.octets());
        let c = checksum(&f[14..34], 0);
        put16(&mut f, 24, c);
        Some(f)
    }

    fn send_udp(
        &mut self,
        out: &mut dyn Output,
        (src, sport): (Ipv4Addr, u16),
        (dst, dport): (Ipv4Addr, u16),
        payload: &[u8],
        mac: [u8; 6],
    ) {
        let len = 8 + payload.len();
        let Some(mut f) = self.ip_frame(src, dst, PROTO_UDP, len, mac) else {
            return;
        };
        put16(&mut f, 34, sport);
        put16(&mut f, 36, dport);
        put16(&mut f, 38, len as u16);
        f[42..].copy_from_slice(payload);
        let c = checksum(&f[34..], pseudo(src, dst, PROTO_UDP, len));
        put16(&mut f, 40, if c == 0 { 0xffff } else { c });
        out.push(f);
    }

    // --- ICMP ----------------------------------------------------------------------

    /// `ip` is the packet (to its total length) and `ihl` its header's length.
    fn icmp_input(
        &mut self,
        ip: &[u8],
        ihl: usize,
        src: Ipv4Addr,
        dst: Ipv4Addr,
        out: &mut dyn Output,
    ) {
        let msg = &ip[ihl..];
        if msg.len() < 8 || msg[0] != 8 {
            return; // echo requests only
        }
        if dst == GATEWAY || dst == DNS {
            return self.echo_reply(out, msg, dst, src);
        }
        if self.backend_host(dst).is_none() {
            return;
        }
        // Neither backend can ping: administratively prohibited.
        self.icmp_unreachable(out, GATEWAY, src, 13, &ip[..ihl + 8]);
    }

    /// An echo reply from `from` with the request's id, sequence and data.
    fn echo_reply(&mut self, out: &mut dyn Output, msg: &[u8], from: Ipv4Addr, to: Ipv4Addr) {
        let mac = self.guest_mac;
        let Some(mut f) = self.ip_frame(from, to, PROTO_ICMP, msg.len(), mac) else {
            return;
        };
        f[34..].copy_from_slice(msg);
        f[34] = 0;
        put16(&mut f, 36, 0);
        let c = checksum(&f[34..], 0);
        put16(&mut f, 36, c);
        out.push(f);
    }

    /// Destination unreachable from `from` to `to`; `quote` is the packet's IP header and first
    /// 8 bytes.
    fn icmp_unreachable(
        &mut self,
        out: &mut dyn Output,
        from: Ipv4Addr,
        to: Ipv4Addr,
        code: u8,
        quote: &[u8],
    ) {
        let mac = self.guest_mac;
        let Some(mut f) = self.ip_frame(from, to, PROTO_ICMP, 8 + quote.len(), mac) else {
            return;
        };
        f[34] = 3;
        f[35] = code;
        f[42..].copy_from_slice(quote);
        let c = checksum(&f[34..], 0);
        put16(&mut f, 36, c);
        out.push(f);
    }

    // --- UDP: DHCP and DNS ----------------------------------------------------------

    /// `ip` is the packet (to its total length) and `ihl` its header's length.
    fn udp_input(
        &mut self,
        ip: &[u8],
        ihl: usize,
        (src, dst): (Ipv4Addr, Ipv4Addr),
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let l4 = &ip[ihl..];
        if l4.len() < 8 {
            return;
        }
        let (sport, dport) = (be16(l4, 0), be16(l4, 2));
        let len = usize::from(be16(l4, 4)).clamp(8, l4.len());
        let payload = &l4[8..len];
        if dport == 67 {
            self.dhcp(payload, out);
        } else if dport == 53 && (dst == DNS || dst == GATEWAY) {
            self.dns_query(payload, (src, sport), dst, out, be);
        } else if dst != Ipv4Addr::BROADCAST && dst.octets()[0] >> 4 != 14 {
            let quote = &ip[..ihl + 8];
            self.udp_forward(quote, (sport, dst, dport), payload, now, out, be);
        }
    }

    /// A datagram from the guest through its flow, opened if new (net.ts:986-1065).
    fn udp_forward(
        &mut self,
        quote: &[u8],
        key @ (_, dst, dport): (u16, Ipv4Addr, u16),
        payload: &[u8],
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let host = if be.has_udp() {
            self.backend_host(dst)
        } else {
            None
        };
        let Some(host) = host else {
            self.icmp_unreachable(out, dst, GUEST, 3, quote);
            return;
        };
        if !be.is_name_address(host) && !self.policy.allows(host, dport, Kind::Udp) {
            if self.refusals.first(Kind::Udp, dst, dport) {
                self.log(&format!(
                    "[net] udp {dst}:{dport}: denied by the network policy"
                ));
            }
            self.icmp_unreachable(out, dst, GUEST, 3, quote);
            return;
        }
        let id = match self.flow_keys.get(&key) {
            Some(&id) => id,
            None => {
                let oldest = self.lru.first_key_value().map(|(_, &old)| old);
                if let Some(old) = oldest.filter(|_| self.flows.len() >= self.policy.max_udp_flows)
                {
                    self.close_flow(old, be);
                }
                self.last_flow += 1;
                let id = FlowId(self.last_flow);
                self.flows.insert(
                    id,
                    Flow {
                        key,
                        quote: Vec::new(),
                        last: now,
                        tick: 0,
                    },
                );
                self.flow_keys.insert(key, id);
                self.stats.udp_opened += 1;
                be.udp_open(id, SocketAddrV4::new(host, dport));
                id
            }
        };
        self.touch_flow(id, now);
        if let Some(fl) = self.flows.get_mut(&id) {
            fl.quote = quote.to_vec();
        }
        be.udp_send(id, payload);
    }

    /// Moves the flow to most recently used.
    fn touch_flow(&mut self, id: FlowId, now: Instant) {
        let Some(fl) = self.flows.get_mut(&id) else {
            return;
        };
        self.lru.remove(&fl.tick);
        self.tick += 1;
        (fl.tick, fl.last) = (self.tick, now);
        self.lru.insert(self.tick, id);
    }

    fn close_flow(&mut self, id: FlowId, be: &mut dyn Backend) {
        if self.drop_flow(id) {
            be.udp_close(id);
        }
    }

    /// Forgets a flow; false when there was none.
    fn drop_flow(&mut self, id: FlowId) -> bool {
        let Some(fl) = self.flows.remove(&id) else {
            return false;
        };
        self.flow_keys.remove(&fl.key);
        self.lru.remove(&fl.tick);
        true
    }

    fn flow_datagram(&mut self, id: FlowId, d: &[u8], now: Instant, out: &mut dyn Output) {
        let Some((gport, ip, port)) = self.flows.get(&id).map(|fl| fl.key) else {
            return;
        };
        self.udp_error = None;
        self.touch_flow(id, now);
        let mac = self.guest_mac;
        self.send_udp(out, (ip, port), (GUEST, gport), d, mac);
    }

    fn flow_closed(&mut self, id: FlowId, err: Option<NetError>, out: &mut dyn Output) {
        let Some(fl) = self.flows.get(&id) else {
            return;
        };
        let (_, ip, port) = fl.key;
        let quote = fl.quote.clone();
        self.drop_flow(id);
        let Some(err) = err else {
            return;
        };
        if err.refused {
            self.icmp_unreachable(out, ip, GUEST, 3, &quote);
        } else if self.udp_error.as_deref() != Some(err.text.as_str()) {
            self.log(&format!("[net] udp {ip}:{port}: {}", err.text));
            self.udp_error = Some(err.text);
        }
    }

    fn dhcp(&mut self, p: &[u8], out: &mut dyn Output) {
        if p.len() < 240 || p[0] != 1 || be32(p, 236) != DHCP_MAGIC {
            return;
        }
        let mut ty = 0;
        let mut i = 240;
        while i < p.len() && p[i] != 255 {
            if p[i] == 0 {
                i += 1;
                continue;
            }
            if p[i] == 53 {
                ty = p.get(i + 2).copied().unwrap_or(0);
            }
            let Some(&n) = p.get(i + 1) else { break };
            i += 2 + usize::from(n);
        }
        // DISCOVER -> OFFER, REQUEST and INFORM -> ACK.
        let reply = match ty {
            1 => 2,
            3 | 8 => 5,
            _ => return,
        };
        let inform = ty == 8;
        let mut opts = vec![53, 1, reply, 54, 4];
        opts.extend_from_slice(&GATEWAY.octets());
        if !inform {
            opts.extend_from_slice(&[51, 4]);
            opts.extend_from_slice(&LEASE_SECS.to_be_bytes());
        }
        for (code, v) in [
            (1, NETMASK),
            (3, u32::from(GATEWAY)),
            (6, u32::from(DNS)),
            (28, SUBNET | !NETMASK),
        ] {
            opts.extend_from_slice(&[code, 4]);
            opts.extend_from_slice(&v.to_be_bytes());
        }
        if let Some(mtu) = self.mtu.filter(|&m| m != 0) {
            opts.extend_from_slice(&[26, 2]);
            opts.extend_from_slice(&mtu.to_be_bytes());
        }
        opts.push(255);
        let mut r = vec![0u8; 240];
        r[0] = 2;
        r[1] = 1;
        r[2] = 6;
        r[4..8].copy_from_slice(&p[4..8]); // xid
        r[10..16].copy_from_slice(&p[10..16]); // flags, ciaddr
        if !inform {
            r[16..20].copy_from_slice(&GUEST.octets()); // yiaddr
        }
        r[20..24].copy_from_slice(&GATEWAY.octets()); // siaddr
        r[28..44].copy_from_slice(&p[28..44]); // chaddr
        r[236..240].copy_from_slice(&DHCP_MAGIC.to_be_bytes());
        r.extend_from_slice(&opts);
        self.send_udp(out, (GATEWAY, 67), (Ipv4Addr::BROADCAST, 68), &r, [0xff; 6]);
        if reply == 5 {
            self.guest_mac.copy_from_slice(&p[28..34]);
        }
    }

    /// A query from the guest's address and port to `server`, port 53. A name past `MAX_NAME` or
    /// with a label past `MAX_LABEL` is dropped and counted malformed.
    fn dns_query(
        &mut self,
        q: &[u8],
        (guest, port): (Ipv4Addr, u16),
        server: Ipv4Addr,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        if q.len() < 12 || q[2] & 0x80 != 0 || be16(q, 4) != 1 {
            return; // one question, queries only
        }
        let mut name = Vec::new();
        let mut i = 12;
        while i < q.len() && q[i] != 0 {
            let n = usize::from(q[i]);
            if n & 0xc0 == 0xc0 {
                return; // a compressed name: unsupported
            }
            let dot = usize::from(!name.is_empty());
            if n > MAX_LABEL || name.len() + dot + n > MAX_NAME {
                self.stats.malformed += 1;
                return;
            }
            if i + 1 + n > q.len() {
                return;
            }
            if dot == 1 {
                name.push(b'.');
            }
            name.extend_from_slice(&q[i + 1..i + 1 + n]);
            i += 1 + n;
        }
        if i + 5 > q.len() {
            return;
        }
        let (qtype, qclass) = (be16(q, i + 1), be16(q, i + 3));
        let query = Query {
            head: q[..i + 5].to_vec(),
            guest,
            port,
            server,
        };
        self.stats.dns += 1;
        // Other types and classes (AAAA, ...): NOERROR without answers.
        if qtype != 1 || qclass != 1 {
            return self.dns_answer(out, &query, NOERROR, &[]);
        }
        if !self.policy.dns {
            if !self.dns_off_logged {
                self.dns_off_logged = true;
                self.log("[net] dns: lookups are off by the network policy");
            }
            return self.dns_answer(out, &query, SERVFAIL, &[]);
        }
        if self.lookups.len() >= MAX_LOOKUPS {
            return self.dns_answer(out, &query, SERVFAIL, &[]);
        }
        if name.contains(&0) {
            return self.dns_answer(out, &query, NXDOMAIN, &[]);
        }
        self.last_query += 1;
        let id = QueryId(self.last_query);
        be.lookup(id, &String::from_utf8_lossy(&name));
        self.lookups.insert(id, Pending { name, query });
    }

    fn lookup_done(
        &mut self,
        id: QueryId,
        res: Result<Vec<Ipv4Addr>, LookupError>,
        out: &mut dyn Output,
        be: &dyn Backend,
    ) {
        let Some(Pending { name, query }) = self.lookups.remove(&id) else {
            return;
        };
        let name = escape(&name);
        let (rcode, kept) = match res {
            Ok(addrs) => {
                let mut kept = Vec::new();
                for a in addrs {
                    if be.is_name_address(a) || self.policy.allows(a, 0, Kind::Dns) {
                        kept.push(a);
                    } else if self.refusals.first(Kind::Dns, a, 0) {
                        self.log(&format!(
                            "[net] dns {name}: {a} denied by the network policy"
                        ));
                    }
                }
                (if kept.is_empty() { NXDOMAIN } else { NOERROR }, kept)
            }
            Err(LookupError::NotFound) => (NXDOMAIN, Vec::new()),
            Err(LookupError::Failed(why)) => {
                self.log(&format!("[net] dns {name}: {why}"));
                (SERVFAIL, Vec::new())
            }
        };
        self.dns_answer(out, &query, rcode, &kept);
    }

    /// The reply: the query's header and question, then A records with TTL 60 (as many as fit).
    fn dns_answer(&mut self, out: &mut dyn Output, q: &Query, rcode: u8, addrs: &[Ipv4Addr]) {
        let n = addrs
            .len()
            .min(MAX_UDP_PAYLOAD.saturating_sub(q.head.len()) / 16);
        let mut r = Vec::with_capacity(q.head.len() + n * 16);
        r.extend_from_slice(&q.head);
        // QR, RD copied, RA.
        put16(
            &mut r,
            2,
            0x8000 | (u16::from(q.head[2] & 1) << 8) | 0x80 | u16::from(rcode),
        );
        put16(&mut r, 6, n as u16);
        r[8..12].fill(0);
        for a in &addrs[..n] {
            r.extend_from_slice(&[0xc0, 0x0c, 0, 1, 0, 1]);
            r.extend_from_slice(&DNS_TTL.to_be_bytes());
            r.extend_from_slice(&[0, 4]);
            r.extend_from_slice(&a.octets());
        }
        let mac = self.guest_mac;
        self.send_udp(out, (q.server, 53), (q.guest, q.port), &r, mac);
    }

    // --- TCP ----------------------------------------------------------------------

    /// A segment from the guest to `dst` (net.ts:1166-1204).
    fn tcp_input(
        &mut self,
        t: &[u8],
        dst: Ipv4Addr,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let Some(s) = Segment::parse(t) else {
            self.stats.malformed += 1;
            return;
        };
        let payload = &t[s.hl..];
        let found = self.conn_keys.get(&(s.sport, dst, s.dport)).copied();
        if s.flags & (SYN | ACK) == SYN {
            if let Some(id) = found {
                if self.conns.get(&id).is_some_and(|c| c.irs == s.seq) {
                    return self.conn_input(id, &s, payload, now, out, be);
                }
                if let Some(mut old) = self.take_conn(id) {
                    self.end_conn(&mut old, be, true);
                }
            }
            return self.tcp_open(&s, dst, now, out, be);
        }
        if let Some(id) = found {
            return self.conn_input(id, &s, payload, now, out, be);
        }
        if s.flags & RST != 0 {
            return;
        }
        // No such connection: a reset.
        let mut h = Head {
            from: SocketAddrV4::new(dst, s.dport),
            gport: s.sport,
            seq: s.ack,
            ack: 0,
            flags: RST,
            wnd: 0,
        };
        if s.flags & ACK == 0 {
            let n = payload.len() as u32 + u32::from(s.flags & FIN);
            (h.seq, h.ack, h.flags) = (0, s.seq.wrapping_add(n), RST | ACK);
        }
        self.push_tcp(out, h, &[], NO_DATA);
    }

    /// A SYN for a new connection: the policy's checks, then the backend's connect; the SYN-ACK
    /// waits for its answer.
    fn tcp_open(
        &mut self,
        s: &Segment,
        dst: Ipv4Addr,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let remote = SocketAddrV4::new(dst, s.dport);
        let reset = Head {
            from: remote,
            gport: s.sport,
            seq: 0,
            ack: s.seq.wrapping_add(1),
            flags: RST | ACK,
            wnd: 0,
        };
        let Some(host) = self.backend_host(dst) else {
            self.push_tcp(out, reset, &[], NO_DATA);
            return;
        };
        if !be.is_name_address(host) && !self.policy.allows(host, s.dport, Kind::Tcp) {
            if self.refusals.first(Kind::Tcp, dst, s.dport) {
                self.log(&format!(
                    "[net] tcp connect {remote}: denied by the network policy"
                ));
            }
            self.push_tcp(out, reset, &[], NO_DATA);
            return;
        }
        if let Some(max) = self.policy.max_tcp
            && self.conns.len() >= max
        {
            if !self.tcp_cap_logged {
                self.tcp_cap_logged = true;
                self.log(&format!(
                    "[net] tcp: the network policy allows {max} connections at most"
                ));
            }
            self.push_tcp(out, reset, &[], NO_DATA);
            return;
        }
        self.last_conn += 1;
        let id = ConnId(self.last_conn);
        let iss = (splitmix64(self.seed.wrapping_add(self.last_conn)) >> 32) as u32;
        let mut c = Conn::new(id, remote, s, iss);
        c.timer = Some(now + CONNECT_TIMEOUT);
        self.conn_keys.insert(c.key(), id);
        self.put_conn(c);
        self.stats.tcp_opened += 1;
        be.connect(id, SocketAddrV4::new(host, s.dport));
    }

    /// Takes a connection out to work on it; `put_conn` puts it back with its timer.
    fn take_conn(&mut self, id: ConnId) -> Option<Conn> {
        let c = self.conns.remove(&id)?;
        if let Some(at) = c.timer {
            self.timers.remove(&(at, id));
        }
        Some(c)
    }

    fn put_conn(&mut self, c: Conn) {
        if c.state == TcpState::Closed {
            return;
        }
        if let Some(at) = c.timer {
            self.timers.insert((at, c.id));
        }
        self.conns.insert(c.id, c);
    }

    /// Closes `c`; the backend's side too unless the backend closed it itself.
    fn end_conn(&mut self, c: &mut Conn, be: &mut dyn Backend, destroy: bool) {
        c.state = TcpState::Closed;
        c.timer = None;
        if self.conn_keys.get(&c.key()) == Some(&c.id) {
            self.conn_keys.remove(&c.key());
        }
        if destroy {
            be.destroy(c.id);
        }
    }

    fn conn_input(
        &mut self,
        id: ConnId,
        s: &Segment,
        payload: &[u8],
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        let Some(mut c) = self.take_conn(id) else {
            return;
        };
        self.segment(&mut c, s, payload, now, out, be);
        self.put_conn(c);
    }

    /// A guest segment for `c` (net.ts:512-568).
    fn segment(
        &mut self,
        c: &mut Conn,
        s: &Segment,
        payload: &[u8],
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        if s.flags & RST != 0 {
            return self.end_conn(c, be, true);
        }
        if s.flags & SYN != 0 {
            // A retransmitted SYN: answered again once there is something to say.
            if c.state == TcpState::SynRcvd {
                c.snd_nxt = c.iss;
                c.timer = None;
                self.syn_ack(c, now, out, be);
            }
            return;
        }
        if s.flags & ACK == 0 || c.state == TcpState::Connecting {
            return;
        }
        if seq_lt(c.snd_una, s.ack) && seq_le(s.ack, c.snd_max) {
            let mut n = s.ack.wrapping_sub(c.snd_una) as usize;
            if c.state == TcpState::SynRcvd {
                c.state = TcpState::Established;
                n -= 1;
            }
            // One past the data is the FIN.
            c.fin_acked |= n > c.sendq.len();
            c.sendq.drain(..n.min(c.sendq.len()));
            c.snd_una = s.ack;
            // The guest has first copies a go-back had not sent again yet.
            if seq_lt(c.snd_nxt, s.ack) {
                c.snd_nxt = s.ack;
                c.fin_sent = c.fin_acked;
            }
            c.retries = 0;
            c.rto = RTO_MIN;
            c.timer = None;
            if c.snd_una != c.snd_nxt {
                c.arm(now);
            }
        }
        if c.state == TcpState::SynRcvd {
            return;
        }
        if seq_le(c.snd_una, s.ack) {
            c.snd_wl = s.ack.wrapping_add(u32::from(s.win) << c.snd_wscale);
        }
        if c.snd_una == c.snd_nxt {
            c.retries = 0; // a window probe answered
        }
        let fin = s.flags & FIN != 0;
        // A zero-length segment before rcv_nxt (a window probe, a keepalive) is answered too.
        let need_ack = !payload.is_empty() || fin || seq_lt(s.seq, c.rcv_nxt);
        if need_ack {
            // In order only: a segment past rcv_nxt, or wholly before it, gets a duplicate ACK.
            let skip = seq_diff(c.rcv_nxt, s.seq);
            if skip >= 0 && (skip as usize) < payload.len() + usize::from(fin) {
                take_data(c, &payload[skip as usize..], fin, be);
            }
        }
        let before = c.snd_nxt;
        self.flush(c, now, out, be);
        if need_ack && c.snd_nxt == before {
            self.tcp_control(c, ACK, out, be);
        }
        if c.guest_fin && c.fin_acked {
            self.end_conn(c, be, true);
        }
    }

    /// A backend event for a connection (net.ts:452-498).
    fn conn_event(&mut self, ev: Event, now: Instant, out: &mut dyn Output, be: &mut dyn Backend) {
        let id = match &ev {
            Event::Connected(id)
            | Event::Data(id, _)
            | Event::End(id)
            | Event::Drained(id)
            | Event::Closed(id, _) => *id,
            _ => return,
        };
        let Some(mut conn) = self.take_conn(id) else {
            return;
        };
        let c = &mut conn;
        match ev {
            Event::Connected(_) if c.state == TcpState::Connecting => {
                c.state = TcpState::SynRcvd;
                c.timer = None;
                self.syn_ack(c, now, out, be);
            }
            Event::Data(..) if c.paused && c.late_data => {
                self.log(&format!(
                    "[net] tcp {}: the backend ignored pause, resetting",
                    c.remote
                ));
                self.tcp_control(c, RST | ACK, out, be);
                self.end_conn(c, be, true);
            }
            // Data after the end would follow the FIN: dropped.
            Event::Data(_, d) if !c.remote_eof => {
                c.late_data = c.paused;
                c.sendq.extend(&d);
                if !c.paused && c.sendq.len() >= SNDBUF_HIGH {
                    c.paused = true;
                    be.pause(id);
                }
                self.flush(c, now, out, be);
            }
            Event::End(_) => {
                c.remote_eof = true;
                self.flush(c, now, out, be);
            }
            Event::Drained(_) if c.state == TcpState::Established && c.last_wnd < RCVBUF / 2 => {
                self.tcp_control(c, ACK, out, be);
            }
            Event::Closed(_, err) if c.state == TcpState::Connecting => {
                if let Some(e) = err {
                    self.log(&format!("[net] tcp connect {}: {}", c.remote, e.text));
                }
                self.refuse(c, out);
                self.end_conn(c, be, false);
            }
            Event::Closed(_, Some(e)) => {
                self.log(&format!("[net] tcp {}: {}", c.remote, e.text));
                self.tcp_control(c, RST | ACK, out, be);
                self.end_conn(c, be, false);
            }
            Event::Closed(_, None) => {
                c.remote_eof = true;
                self.flush(c, now, out, be);
            }
            _ => {}
        }
        self.put_conn(conn);
    }

    /// The connect deadline, or the retransmit timer (net.ts:426-450). A resend or probe that
    /// finds the receive queue full waits one more RTO, not counted as a retry.
    fn conn_timer(
        &mut self,
        c: &mut Conn,
        now: Instant,
        out: &mut dyn Output,
        be: &mut dyn Backend,
    ) {
        if c.state == TcpState::Connecting {
            self.log(&format!("[net] tcp connect {}: timed out", c.remote));
            self.refuse(c, out);
            return self.end_conn(c, be, true);
        }
        if let Some(len) = c.timer_frame()
            && !out.fits(len)
        {
            out.want_room();
            c.arm(now);
            return;
        }
        c.retries += 1;
        if c.retries > MAX_RETRIES {
            self.log(&format!(
                "[net] tcp {}: guest unresponsive, resetting",
                c.remote
            ));
            self.tcp_control(c, RST | ACK, out, be);
            return self.end_conn(c, be, true);
        }
        c.rto = (c.rto * 2).min(RTO_MAX);
        if c.state == TcpState::SynRcvd {
            c.snd_nxt = c.iss;
            self.syn_ack(c, now, out, be);
        } else if c.snd_nxt != c.snd_una {
            // Go back N: the link loses nothing, but the guest may drop frames.
            c.snd_nxt = c.snd_una;
            c.fin_sent = false;
            self.flush(c, now, out, be);
        } else if !c.sendq.is_empty() {
            // A zero-window probe: a byte before the window makes the guest ACK.
            let h = c.head(ACK, c.snd_una.wrapping_sub(1), be.buffered(c.id));
            self.conn_push(c, h, &[], (0, 0), out);
            c.arm(now);
        }
    }

    /// Sends what the guest's window allows, then the FIN when due (net.ts:390-414). It stops at
    /// the first frame the receive queue has no room for.
    fn flush(&mut self, c: &mut Conn, now: Instant, out: &mut dyn Output, be: &mut dyn Backend) {
        if c.state != TcpState::Established {
            return;
        }
        let mut sent = false;
        let mut held = false;
        loop {
            let off = c.in_flight();
            let unsent = c.sendq.len().saturating_sub(off);
            let room = seq_diff(c.snd_wl, c.snd_nxt);
            if unsent == 0 || room <= 0 {
                break;
            }
            let n = unsent.min(room as usize).min(c.mss);
            if !out.fits(TCP_HEADERS + n) {
                held = true;
                break;
            }
            let h = c.head(ACK | PSH, c.snd_nxt, be.buffered(c.id));
            self.conn_push(c, h, &[], (off, n), out);
            c.advance(n as u32);
            sent = true;
        }
        if c.remote_eof && !c.fin_sent && !held && c.in_flight() == c.sendq.len() {
            if out.fits(TCP_HEADERS) {
                self.tcp_control(c, FIN | ACK, out, be);
                c.advance(1);
                c.fin_sent = true;
                sent = true;
            } else {
                held = true;
            }
        }
        if held {
            out.want_room();
        }
        if sent || (!c.sendq.is_empty() && seq_diff(c.snd_wl, c.snd_nxt) <= 0) {
            c.arm(now);
        }
        if c.paused && c.sendq.len() < SNDBUF_HIGH / 2 {
            c.paused = false;
            c.late_data = false;
            be.resume(c.id);
        }
    }

    /// The SYN-ACK: MSS 1460, then our window scale when either side scales.
    fn syn_ack(&mut self, c: &mut Conn, now: Instant, out: &mut dyn Output, be: &dyn Backend) {
        let [m0, m1] = MSS.to_be_bytes();
        let opts = [2, 4, m0, m1, 1, 3, 3, c.rcv_wscale];
        let n = if c.snd_wscale != 0 || c.rcv_wscale != 0 {
            8
        } else {
            4
        };
        let h = c.head(SYN | ACK, c.iss, be.buffered(c.id));
        self.conn_push(c, h, &opts[..n], (0, 0), out);
        c.snd_nxt = c.iss;
        c.advance(1);
        c.arm(now);
    }

    /// The RST|ACK for a SYN whose connect failed (net.ts's refuse).
    fn refuse(&mut self, c: &Conn, out: &mut dyn Output) {
        let h = Head {
            from: c.remote,
            gport: c.gport,
            seq: 0,
            ack: c.rcv_nxt,
            flags: RST | ACK,
            wnd: 0,
        };
        self.push_tcp(out, h, &[], NO_DATA);
    }

    /// A segment without data at `snd_nxt`: an ACK, a FIN or a RST. An ACK that does not fit
    /// is owed until the guest takes frames.
    fn tcp_control(&mut self, c: &mut Conn, flags: u8, out: &mut dyn Output, be: &dyn Backend) {
        let h = c.head(flags, c.snd_nxt, be.buffered(c.id));
        if !self.conn_push(c, h, &[], (0, 0), out) && flags == ACK {
            c.ack_owed = true;
            out.want_room();
        }
    }

    /// A segment of `c` with `data` = (offset, length) of its send queue. Only a queued frame
    /// tells the guest its window and ACK.
    fn conn_push(
        &mut self,
        c: &mut Conn,
        h: Head,
        opts: &[u8],
        (off, n): (usize, usize),
        out: &mut dyn Output,
    ) -> bool {
        if !self.push_tcp(out, h, opts, queued(&c.sendq, off, n)) {
            return false;
        }
        c.last_wnd = usize::from(h.wnd) << c.rcv_wscale;
        c.ack_owed = false;
        true
    }

    /// A segment to the guest; `data` is its payload in two parts (the halves of a send queue).
    fn push_tcp(
        &mut self,
        out: &mut dyn Output,
        h: Head,
        opts: &[u8],
        data: (&[u8], &[u8]),
    ) -> bool {
        let hl = 20 + opts.len();
        let len = hl + data.0.len() + data.1.len();
        let mac = self.guest_mac;
        let from = *h.from.ip();
        let Some(mut f) = self.ip_frame(from, GUEST, PROTO_TCP, len, mac) else {
            return false;
        };
        put16(&mut f, 34, h.from.port());
        put16(&mut f, 36, h.gport);
        f[38..42].copy_from_slice(&h.seq.to_be_bytes());
        let ack = if h.flags & ACK != 0 { h.ack } else { 0 };
        f[42..46].copy_from_slice(&ack.to_be_bytes());
        f[46] = ((hl / 4) << 4) as u8;
        f[47] = h.flags;
        put16(&mut f, 48, h.wnd);
        f[54..54 + opts.len()].copy_from_slice(opts);
        let d = 34 + hl;
        f[d..d + data.0.len()].copy_from_slice(data.0);
        f[d + data.0.len()..].copy_from_slice(data.1);
        let c = checksum(&f[34..], pseudo(from, GUEST, PROTO_TCP, len));
        put16(&mut f, 50, c);
        out.push(f)
    }
}

/// In-order data and FIN from the guest. Data goes to the backend up to the free buffer; the
/// FIN only after all of it.
fn take_data(c: &mut Conn, data: &[u8], fin: bool, be: &mut dyn Backend) {
    if c.guest_fin {
        return;
    }
    let n = data.len().min(RCVBUF.saturating_sub(be.buffered(c.id)));
    if n > 0 {
        be.write(c.id, &data[..n]);
        c.rcv_nxt = c.rcv_nxt.wrapping_add(n as u32);
    }
    if fin && n == data.len() {
        c.guest_fin = true;
        c.rcv_nxt = c.rcv_nxt.wrapping_add(1);
        be.end(c.id);
    }
}

/// `len` bytes of `q` from `off`, as the two parts of its ring; empty when out of range.
fn queued(q: &VecDeque<u8>, off: usize, len: usize) -> (&[u8], &[u8]) {
    let (a, b) = q.as_slices();
    let Some(end) = off.checked_add(len).filter(|&e| e <= q.len()) else {
        return NO_DATA;
    };
    if off >= a.len() {
        (&b[off - a.len()..end - a.len()], &[])
    } else if end <= a.len() {
        (&a[off..end], &[])
    } else {
        (&a[off..], &b[..end - a.len()])
    }
}

/// `a - b` in sequence space (net.ts:224-227).
fn seq_diff(a: u32, b: u32) -> i32 {
    a.wrapping_sub(b) as i32
}

fn seq_lt(a: u32, b: u32) -> bool {
    seq_diff(a, b) < 0
}

fn seq_le(a: u32, b: u32) -> bool {
    seq_diff(a, b) <= 0
}

/// splitmix64's step: the initial sequence numbers from the seed and the connection count.
fn splitmix64(x: u64) -> u64 {
    let mut z = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Guest-supplied bytes for a log line: control characters (`char::is_control`, C1 too) and bytes
/// that are not UTF-8 as `\xNN` per UTF-8 byte (U+0085 is `\xc2\x85`); the rest as it is.
pub(crate) fn escape(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len());
    for chunk in b.utf8_chunks() {
        for c in chunk.valid().chars() {
            if c.is_control() {
                for x in c.encode_utf8(&mut [0; 4]).bytes() {
                    let _ = write!(s, "\\x{x:02x}");
                }
            } else {
                s.push(c);
            }
        }
        for x in chunk.invalid() {
            let _ = write!(s, "\\x{x:02x}");
        }
    }
    s
}

fn in_subnet(a: Ipv4Addr) -> bool {
    u32::from(a) & NETMASK == SUBNET
}

// The readers index without checks: their callers check the length first.
fn be16(b: &[u8], i: usize) -> u16 {
    u16::from_be_bytes([b[i], b[i + 1]])
}

fn be32(b: &[u8], i: usize) -> u32 {
    u32::from_be_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]])
}

fn ip_at(b: &[u8], i: usize) -> Ipv4Addr {
    Ipv4Addr::from(be32(b, i))
}

fn put16(b: &mut [u8], i: usize, v: u16) {
    b[i..i + 2].copy_from_slice(&v.to_be_bytes());
}

/// The internet checksum of `b` on top of the partial sum `s`.
fn checksum(b: &[u8], mut s: u64) -> u16 {
    let (words, rest) = b.as_chunks::<2>();
    for w in words {
        s += u64::from(u16::from_be_bytes(*w));
    }
    if let [last] = rest {
        s += u64::from(*last) << 8;
    }
    while s > 0xffff {
        s = (s & 0xffff) + (s >> 16);
    }
    !(s as u16)
}

/// The pseudo-header's sum for a TCP or UDP checksum.
fn pseudo(src: Ipv4Addr, dst: Ipv4Addr, proto: u8, len: usize) -> u64 {
    let (s, d) = (u32::from(src), u32::from(dst));
    u64::from(s >> 16)
        + u64::from(s & 0xffff)
        + u64::from(d >> 16)
        + u64::from(d & 0xffff)
        + u64::from(proto)
        + len as u64
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::netpolicy::Range;
    use crate::nettest::*;
    use std::net::Ipv4Addr;
    use std::time::Duration;

    fn ip(a: u8, b: u8, c: u8, d: u8) -> Ipv4Addr {
        Ipv4Addr::new(a, b, c, d)
    }

    fn be16(b: &[u8], i: usize) -> u16 {
        u16::from_be_bytes([b[i], b[i + 1]])
    }

    fn open() -> Harness<FakeBackend> {
        Harness::new(FakeBackend::default(), Policy::open())
    }

    /// The DHCP options of a reply, as (code, value) pairs.
    fn options(payload: &[u8]) -> Vec<(u8, Vec<u8>)> {
        let mut out = Vec::new();
        let mut i = 240;
        while payload[i] != 255 {
            let n = usize::from(payload[i + 1]);
            out.push((payload[i], payload[i + 2..i + 2 + n].to_vec()));
            i += 2 + n;
        }
        out
    }

    #[test]
    fn arp_answers_the_gateway_not_the_guest() {
        let mut h = open();
        h.send(&arp_request(GATEWAY));
        h.send(&arp_request(GUEST));
        let r = h.take();
        assert_eq!(r.len(), 1);
        let f = &r[0].f;
        assert_eq!(f.len(), 42);
        assert_eq!(f[0..6], GUEST_MAC);
        assert_eq!(be16(f, 20), 2);
        assert_eq!(f[22..28], GATEWAY_MAC);
        assert_eq!(f[28..32], [10, 0, 2, 2]);
        assert_eq!(f[32..38], GUEST_MAC);
        assert_eq!(f[38..42], GUEST.octets());
        h.send(&arp_request(ip(10, 0, 2, 9)));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].f[22..32], [0x52, 0x55, 10, 0, 2, 2, 10, 0, 2, 9]);
        h.send(&arp_request(ip(192, 168, 1, 1)));
        assert!(h.take().is_empty());
    }

    #[test]
    fn dhcp_discover_gets_an_offer() {
        let mut h = open();
        h.send(&dhcp(1));
        let r = h.take();
        assert_eq!(r.len(), 1);
        let r = &r[0];
        assert_eq!(r.f[0..6], [0xff; 6]);
        assert_eq!((r.src, r.sport), (Some(GATEWAY), Some(67)));
        assert_eq!((r.dst, r.dport), (Some(Ipv4Addr::BROADCAST), Some(68)));
        assert_eq!(r.f[34 + 8 + 16..34 + 8 + 20], [10, 0, 2, 15]);
        assert_eq!(r.payload[4..8], [1, 2, 3, 4], "xid");
        assert_eq!(r.payload[28..34], GUEST_MAC, "chaddr");
        let opts = &r.payload[240..];
        assert_eq!(opts[..3], [53, 1, 2]);
        let i = opts.iter().position(|&b| b == 6).unwrap();
        assert_eq!(opts[i..i + 6], [6, 4, 10, 0, 2, 3]);
    }

    #[test]
    fn dhcp_request_and_inform_get_acks() {
        let mut h = open();
        h.send(&dhcp(3));
        let r = h.take();
        assert_eq!(r.len(), 1);
        let o = options(&r[0].payload);
        assert_eq!(o[0], (53, vec![5]));
        assert!(o.contains(&(51, vec![0, 1, 81, 128])));
        assert_eq!(r[0].payload[16..20], GUEST.octets());
        assert!(o.iter().all(|(c, _)| *c != 26));

        h.send(&dhcp(8));
        let r = h.take();
        assert_eq!(r.len(), 1);
        let o = options(&r[0].payload);
        assert_eq!(o[0], (53, vec![5]));
        assert!(o.iter().all(|(c, _)| *c != 51));
        assert_eq!(r[0].payload[16..20], [0; 4]);

        let cfg = StackConfig {
            mac: DEFAULT_MAC,
            mtu: Some(1400),
            policy: Policy::open(),
            seed: 1,
        };
        let mut h = Harness::with_config(FakeBackend::default(), cfg);
        h.send(&dhcp(1));
        let r = h.take();
        assert!(r[0].payload.ends_with(&[26, 2, 5, 120, 255]));

        h.send(&dhcp_with(&[53, 1]));
        h.send(&dhcp_with(&[53]));
        h.send(&dhcp_with(&[0, 0, 53, 1, 2]));
        assert!(h.take().is_empty());
        h.send(&dhcp_with(&[0, 0, 53, 1, 1]));
        assert_eq!(
            h.take().len(),
            1,
            "padding is skipped and the payload's end stops the walk"
        );
    }

    #[test]
    fn a_dhcp_ack_sets_the_guests_mac() {
        let mut h = open();
        h.send(&udp(5353, DNS, 53, &dns_query("a.test", 1, 1)));
        let mut req = dhcp(3);
        let chaddr = [2, 0, 0, 0, 0, 9];
        req[42 + 28..42 + 34].copy_from_slice(&chaddr);
        h.send(&req);
        assert_eq!(h.take()[0].f[0..6], [0xff; 6]);
        h.event(Event::Lookup(QueryId(1), Ok(vec![ip(1, 2, 3, 4)])));
        assert_eq!(h.take()[0].f[0..6], chaddr);
    }

    #[test]
    fn dns_answers_from_the_backend_and_maps_failures() {
        let mut h = open();
        h.send(&udp(5353, DNS, 53, &dns_query("example.com", 1, 7)));
        assert_eq!(h.be.lookups, [(QueryId(1), "example.com".to_string())]);
        assert!(h.take().is_empty());
        h.event(Event::Lookup(QueryId(1), Ok(vec![ip(93, 184, 215, 14)])));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].src, r[0].sport), (Some(DNS), Some(53)));
        assert_eq!((r[0].dst, r[0].dport), (Some(GUEST), Some(5353)));
        let a = &r[0].payload;
        assert_eq!(be16(a, 0), 7);
        assert_eq!(be16(a, 2), 0x8180, "QR, RD copied, RA, NOERROR");
        assert_eq!(
            [be16(a, 4), be16(a, 6), be16(a, 8), be16(a, 10)],
            [1, 1, 0, 0]
        );
        let n = a.len();
        assert_eq!(
            a[n - 16..n - 4],
            [0xc0, 0x0c, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4]
        );
        assert_eq!(a[n - 4..], [93, 184, 215, 14]);

        h.send(&udp(5353, DNS, 53, &dns_query("example.com", 28, 8)));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].payload[3] & 15, 0);
        assert_eq!(be16(&r[0].payload, 6), 0);
        assert_eq!(h.be.lookups.len(), 1);

        h.send(&udp(5353, DNS, 53, &dns_query("nope.invalid", 1, 9)));
        h.event(Event::Lookup(QueryId(2), Err(LookupError::NotFound)));
        let r = h.take();
        assert_eq!((be16(&r[0].payload, 0), r[0].payload[3] & 15), (9, 3));

        h.send(&udp(5353, DNS, 53, &dns_query("x.test", 1, 10)));
        h.event(Event::Lookup(
            QueryId(3),
            Err(LookupError::Failed("boom".into())),
        ));
        let r = h.take();
        assert_eq!((be16(&r[0].payload, 0), r[0].payload[3] & 15), (10, 2));
        assert_eq!(h.lines(), ["[net] dns x.test: boom"]);

        h.send(&udp(5353, GATEWAY, 53, &dns_query("gw.test", 1, 11)));
        h.event(Event::Lookup(QueryId(4), Ok(vec![ip(1, 1, 1, 1)])));
        let r = h.take();
        assert_eq!((r[0].src, r[0].sport), (Some(GATEWAY), Some(53)));

        let mut compressed = dns_query("a.test", 1, 12);
        compressed[12] = 0xc0;
        let mut two = dns_query("a.test", 1, 13);
        two[5] = 2;
        let mut answer = dns_query("a.test", 1, 14);
        answer[2] |= 0x80;
        let long = dns_query("a.test", 1, 15);
        let past = &long[..long.len() - 1];
        let label = &long[..15];
        for q in [
            &compressed[..],
            &two[..],
            &answer[..],
            past,
            label,
            &long[..11],
        ] {
            h.send(&udp(5353, DNS, 53, q));
        }
        assert!(h.take().is_empty());
        assert_eq!(h.be.lookups.len(), 4);
        assert_eq!(h.stack.stats().dns, 5);
        h.event(Event::Lookup(QueryId(1), Ok(vec![ip(1, 1, 1, 1)])));
        h.event(Event::Lookup(QueryId(99), Ok(vec![ip(1, 1, 1, 1)])));
        assert!(h.take().is_empty(), "answered or unknown ids do nothing");
    }

    #[test]
    fn dns_follows_the_policy() {
        let mut p = Policy::open();
        p.deny = vec![Range::parse("10.0.0.0/8").unwrap()];
        let mut h = Harness::new(FakeBackend::default(), p.clone());
        h.send(&udp(5353, DNS, 53, &dns_query("a.test", 1, 1)));
        h.event(Event::Lookup(
            QueryId(1),
            Ok(vec![ip(10, 1, 1, 1), ip(93, 184, 215, 14)]),
        ));
        let r = h.take();
        let a = &r[0].payload;
        assert_eq!((a[3] & 15, be16(a, 6)), (0, 1));
        assert_eq!(a[a.len() - 4..], [93, 184, 215, 14]);
        assert_eq!(
            h.lines(),
            ["[net] dns a.test: 10.1.1.1 denied by the network policy"]
        );
        h.send(&udp(5353, DNS, 53, &dns_query("b.test", 1, 2)));
        h.event(Event::Lookup(QueryId(2), Ok(vec![ip(10, 1, 1, 1)])));
        h.send(&udp(5353, DNS, 53, &dns_query("c.test", 1, 3)));
        h.event(Event::Lookup(QueryId(3), Ok(vec![])));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(
            r.iter()
                .all(|r| r.payload[3] & 15 == 3 && be16(&r.payload, 6) == 0)
        );
        assert_eq!(h.lines().len(), 1, "logged once per address");

        p.dns = false;
        let mut h = Harness::new(FakeBackend::default(), p);
        h.send(&udp(5353, DNS, 53, &dns_query("a.test", 1, 1)));
        h.send(&udp(5353, DNS, 53, &dns_query("b.test", 1, 2)));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|r| r.payload[3] & 15 == 2));
        assert!(h.be.lookups.is_empty());
        assert_eq!(
            h.lines(),
            ["[net] dns: lookups are off by the network policy"]
        );

        let mut h = open();
        h.send(&udp(5353, DNS, 53, &dns_query("localhost", 1, 1)));
        h.event(Event::Lookup(QueryId(1), Ok(vec![Ipv4Addr::LOCALHOST])));
        let a = &h.take()[0].payload;
        assert_eq!(a[a.len() - 4..], [127, 0, 0, 1]);

        let be = FakeBackend {
            names: vec![ip(198, 18, 0, 1)],
            ..FakeBackend::default()
        };
        let mut h = Harness::new(be, Policy::closed());
        h.send(&udp(5353, DNS, 53, &dns_query("echo.test", 1, 1)));
        h.event(Event::Lookup(QueryId(1), Ok(vec![ip(198, 18, 0, 1)])));
        let a = &h.take()[0].payload;
        assert_eq!((a[3] & 15, be16(a, 6)), (0, 1));
        assert_eq!(a[a.len() - 4..], [198, 18, 0, 1]);
        assert!(h.lines().is_empty());
    }

    #[test]
    fn guest_names_are_escaped_in_log_lines() {
        assert_eq!(escape("ok.test é".as_bytes()), "ok.test é");
        assert_eq!(escape(b"a\x00\x7f\\b\xff\xc3"), "a\\x00\\x7f\\b\\xff\\xc3");
        assert_eq!(
            escape("a\u{85}b\u{9b}".as_bytes()),
            "a\\xc2\\x85b\\xc2\\x9b"
        );
        let mut q = dns_query("a\nb\x1bX.test", 1, 1);
        let x = q.iter().position(|&b| b == b'X').unwrap();
        q[x] = 0xff;
        let shown = "a\\x0ab\\x1b\\xff.test";
        let mut p = Policy::open();
        p.deny = vec![Range::parse("10.0.0.0/8").unwrap()];
        let mut h = Harness::new(FakeBackend::default(), p);
        h.send(&udp(5353, DNS, 53, &q));
        h.send(&udp(5353, DNS, 53, &q));
        assert_eq!(
            h.be.lookups[0].1, "a\nb\x1b\u{fffd}.test",
            "the backend gets the name"
        );
        h.event(Event::Lookup(
            QueryId(1),
            Err(LookupError::Failed("boom".into())),
        ));
        h.event(Event::Lookup(QueryId(2), Ok(vec![ip(10, 1, 1, 1)])));
        let lines = h.lines();
        assert_eq!(
            lines,
            [
                format!("[net] dns {shown}: boom"),
                format!("[net] dns {shown}: 10.1.1.1 denied by the network policy"),
            ]
        );
        assert!(lines.iter().all(|l| !l.chars().any(char::is_control)));
    }

    #[test]
    fn dns_names_past_the_limits_are_dropped() {
        let mut h = open();
        let l63 = "a".repeat(63);
        let exact = [l63.as_str(); 4].join(".");
        assert_eq!(exact.len(), MAX_NAME);
        let over = format!("{l63}.{l63}.{l63}.{}.b", "a".repeat(62));
        assert_eq!(over.len(), MAX_NAME + 1);
        let label64 = format!("{}.test", "a".repeat(64));
        h.send(&udp(5353, DNS, 53, &dns_query(&label64, 1, 1)));
        h.send(&udp(5353, DNS, 53, &dns_query(&over, 1, 2)));
        assert!(h.take().is_empty());
        assert!(h.be.lookups.is_empty());
        let s = h.stack.stats();
        assert_eq!((s.malformed, s.dns), (2, 0));
        h.send(&udp(5353, DNS, 53, &dns_query(&exact, 1, 3)));
        assert_eq!(h.be.lookups, [(QueryId(1), exact)]);
        h.event(Event::Lookup(QueryId(1), Ok(vec![ip(1, 2, 3, 4)])));
        let r = h.take();
        assert_eq!((be16(&r[0].payload, 0), be16(&r[0].payload, 6)), (3, 1));
    }

    #[test]
    fn a_name_with_a_nul_byte_is_nxdomain() {
        let mut h = open();
        h.send(&udp(5353, DNS, 53, &dns_query("a\0b.test", 1, 1)));
        let r = h.take();
        assert_eq!(r[0].payload[3] & 15, 3);
        assert!(h.be.lookups.is_empty());
    }

    #[test]
    fn a_long_answer_is_cut_to_one_datagram() {
        let mut h = open();
        let q = dns_query("many.test", 1, 1);
        h.send(&udp(5353, DNS, 53, &q));
        let addrs = (0..5000u32)
            .map(|i| Ipv4Addr::from(0x0800_0000 + i))
            .collect();
        h.event(Event::Lookup(QueryId(1), Ok(addrs)));
        let r = h.take();
        let n = (65535 - 20 - 8 - q.len()) / 16;
        assert_eq!(usize::from(be16(&r[0].payload, 6)), n);
        assert_eq!(r[0].payload.len(), q.len() + n * 16);
    }

    #[test]
    fn lookups_in_flight_are_capped() {
        let mut h = open();
        for i in 0..300u16 {
            h.send(&udp(5353, DNS, 53, &dns_query("a.test", 1, i)));
        }
        assert_eq!(h.be.lookups.len(), MAX_LOOKUPS);
        assert_eq!(h.stack.lookup_count(), 256);
        let r = h.take();
        assert_eq!(r.len(), 44);
        assert!(r.iter().all(|r| r.payload[3] & 15 == 2));
        assert_eq!(be16(&r[0].payload, 0), 256);
        h.event(Event::Lookup(QueryId(1), Err(LookupError::NotFound)));
        assert_eq!(h.stack.lookup_count(), 255);
        h.send(&udp(5353, DNS, 53, &dns_query("a.test", 1, 300)));
        assert_eq!(h.be.lookups.last().unwrap().0, QueryId(257));
        h.stack.close(&mut h.be);
        assert_eq!(h.stack.lookup_count(), 0);
    }

    #[test]
    fn ping_the_gateway_and_the_dns_address() {
        let mut h = open();
        for (n, a) in [GATEWAY, DNS].into_iter().enumerate() {
            h.send(&echo_request(a, 0x1234, n as u16, &[1, 2, 3, 4]));
            let r = h.take();
            assert_eq!(r.len(), 1);
            assert_eq!(r[0].icmp_type, Some(0));
            assert_eq!((r[0].src, r[0].dst), (Some(a), Some(GUEST)));
            assert_eq!(r[0].f[38..], [0x12, 0x34, 0, n as u8, 1, 2, 3, 4]);
        }
    }

    #[test]
    fn ping_elsewhere_is_prohibited() {
        let mut h = open();
        h.send(&echo_request(ip(192, 0, 2, 1), 0x1234, 6, &[9, 8, 7, 6, 5]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        let u = &r[0];
        assert_eq!(u.icmp_type, Some(3));
        assert_eq!(u.f[35], 13, "administratively prohibited");
        assert_eq!((u.src, u.dst), (Some(GATEWAY), Some(GUEST)));
        assert_eq!(u.f[42 + 16..42 + 20], [192, 0, 2, 1], "quotes the request");
        assert_eq!(be16(&u.f, 42 + 20 + 6), 6, "and its sequence");
        assert_eq!(u.f.len(), 42 + 28);
        for d in [GUEST, ip(224, 0, 0, 1), ip(10, 0, 2, 9), ip(127, 0, 0, 1)] {
            h.send(&echo_request(d, 1, 1, &[]));
        }
        assert!(h.take().is_empty());
    }

    #[test]
    fn the_gateway_is_the_hosts_loopback_only_with_host_loopback() {
        let h = open();
        assert_eq!(h.stack.backend_host(GATEWAY), Some(Ipv4Addr::LOCALHOST));
        let mut p = Policy::open();
        p.host_loopback = false;
        let h = Harness::new(FakeBackend::default(), p);
        assert_eq!(h.stack.backend_host(GATEWAY), None);
        for a in [
            DNS,
            GUEST,
            ip(0, 1, 2, 3),
            ip(127, 0, 0, 2),
            ip(239, 1, 1, 1),
        ] {
            assert_eq!(h.stack.backend_host(a), None, "{a}");
        }
        assert_eq!(h.stack.backend_host(Ipv4Addr::BROADCAST), None);
        for a in [ip(10, 0, 3, 1), ip(240, 0, 0, 1), ip(8, 8, 8, 8)] {
            assert_eq!(h.stack.backend_host(a), Some(a));
        }
    }

    #[test]
    fn bad_frames_are_dropped() {
        let mut h = open();
        let good = echo_request(GATEWAY, 1, 1, &[1, 2, 3]);
        h.send(&good);
        assert_eq!(h.take().len(), 1);
        let mut ihl4 = good.clone();
        ihl4[14] = 0x44;
        let mut total10 = good.clone();
        total10[16..18].copy_from_slice(&10u16.to_be_bytes());
        let mut more = good.clone();
        more[20] = 0x20;
        let mut offset = good.clone();
        offset[21] = 1;
        let mut v6 = good.clone();
        v6[14] = 0x65;
        let short_icmp = ipv4(1, GUEST, GATEWAY, &[8, 0, 0, 0, 0, 1, 0]);
        let frames: [&[u8]; 10] = [
            &[0; 13],
            &eth(0x86dd, &[0x60; 60], GATEWAY_MAC),
            &ihl4,
            &total10,
            &more,
            &offset,
            &v6,
            &good[..33],
            &arp_request(GATEWAY)[..41],
            &short_icmp,
        ];
        for f in frames {
            h.send(f);
        }
        assert!(h.take().is_empty());
        let s = h.stack.stats();
        assert_eq!((s.frames, s.malformed), (11, 2));
    }

    fn udp_open_backend() -> Harness<FakeBackend> {
        let be = FakeBackend {
            udp: true,
            ..FakeBackend::default()
        };
        Harness::new(be, Policy::open())
    }

    fn addrs(h: &Harness<FakeBackend>) -> Vec<String> {
        h.be.flows.iter().map(|(_, a)| a.to_string()).collect()
    }

    fn sent_to(h: &Harness<FakeBackend>, i: u64) -> Vec<Vec<u8>> {
        h.be.sent.get(&FlowId(i)).cloned().unwrap_or_default()
    }

    #[test]
    fn udp_without_a_backend_udp_is_port_unreachable() {
        let mut h = open();
        h.send(&udp(1234, ip(1, 1, 1, 1), 123, &[0; 48]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].icmp_type, Some(3));
        assert_eq!(r[0].f[35], 3);
        assert_eq!((r[0].src, r[0].dst), (Some(ip(1, 1, 1, 1)), Some(GUEST)));
        assert!(h.be.flows.is_empty());
    }

    #[test]
    fn udp_flows_per_guest_port_and_remote() {
        let mut h = udp_open_backend();
        let remote = ip(1, 1, 1, 1);
        h.send(&udp(5000, remote, 123, b"a"));
        h.send(&udp(5000, remote, 123, b"b"));
        h.send(&udp(5001, remote, 123, b"c"));
        h.send(&udp(5000, GATEWAY, 9999, b"d"));
        assert_eq!(addrs(&h), ["1.1.1.1:123", "1.1.1.1:123", "127.0.0.1:9999"]);
        assert_eq!(sent_to(&h, 1), [b"a".to_vec(), b"b".to_vec()]);
        assert_eq!(sent_to(&h, 2), [b"c".to_vec()]);
        assert_eq!(sent_to(&h, 3), [b"d".to_vec()]);
        assert_eq!(h.stack.stats().udp_opened, 3);
        assert!(h.take().is_empty());

        h.event(Event::Datagram(FlowId(1), b"pong".to_vec()));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].proto, Some(17));
        assert_eq!((r[0].src, r[0].sport), (Some(remote), Some(123)));
        assert_eq!((r[0].dst, r[0].dport), (Some(GUEST), Some(5000)));
        assert_eq!(r[0].payload, b"pong");

        // The subnet and the DNS address on another port are not the backend's.
        h.send(&udp(5000, ip(10, 0, 2, 9), 7, b"x"));
        h.send(&udp(5000, DNS, 7, b"x"));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|p| p.icmp_type == Some(3)));
        h.send(&udp(5000, Ipv4Addr::BROADCAST, 7, b"x"));
        h.send(&udp(5000, ip(224, 0, 0, 251), 5353, b"x"));
        assert!(h.take().is_empty());
        assert_eq!(h.stack.udp_count(), 3);

        h.event(Event::FlowClosed(
            FlowId(2),
            Some(NetError {
                refused: true,
                text: "refused".into(),
            }),
        ));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].icmp_type, r[0].f[35]), (Some(3), 3));
        assert_eq!((r[0].src, r[0].dst), (Some(remote), Some(GUEST)));
        assert_eq!(be16(&r[0].f, 42 + 20), 5001, "quotes the guest's datagram");
        assert_eq!(h.stack.udp_count(), 2);
        assert!(h.be.flows_closed.is_empty(), "the backend closed it itself");

        h.send(&udp(5001, remote, 123, b"e"));
        assert_eq!(h.be.flows.len(), 4);
        assert_eq!(h.stack.udp_count(), 3);
        h.stack.close(&mut h.be);
        assert_eq!(h.be.flows_closed, [FlowId(1), FlowId(3), FlowId(4)]);
        assert_eq!(h.stack.udp_count(), 0);
        assert!(h.take().is_empty());
    }

    #[test]
    fn idle_flows_expire_and_the_least_recently_used_goes() {
        let mut h = udp_open_backend();
        let dns = ip(8, 8, 8, 8);
        h.send(&udp(6000, dns, 53, b"x"));
        h.advance(Duration::from_secs(30));
        h.send(&udp(6001, dns, 53, b"x"));
        assert_eq!(
            h.stack.next_deadline(),
            Some(h.now - Duration::from_secs(30) + Duration::from_secs(60))
        );
        h.advance(Duration::from_secs(29));
        assert!(h.be.flows_closed.is_empty());
        h.advance(Duration::from_secs(1));
        assert_eq!(h.be.flows_closed, [FlowId(1)], "60 s idle");
        assert_eq!(h.stack.udp_count(), 1);

        for p in 6002..=6256 {
            h.send(&udp(p, dns, 53, b"x"));
        }
        assert_eq!(h.stack.udp_count(), 256);
        h.send(&udp(6001, dns, 53, b"x"));
        h.event(Event::Datagram(FlowId(3), b"x".to_vec()));
        h.send(&udp(7000, dns, 53, b"x"));
        assert_eq!(h.stack.udp_count(), 256);
        assert_eq!(h.be.flows_closed, [FlowId(1), FlowId(4)], "6003 went");
        assert!(h.stack.next_deadline().is_some());
        h.stack.close(&mut h.be);
        assert_eq!(h.stack.next_deadline(), None);
    }

    #[test]
    fn udp_failures_are_logged_once() {
        let mut h = udp_open_backend();
        let down = || {
            Some(NetError {
                refused: false,
                text: "down".into(),
            })
        };
        for p in 5000..5010 {
            h.send(&udp(p, ip(1, 1, 1, 1), 53, b"x"));
            h.event(Event::FlowClosed(FlowId(u64::from(p) - 4999), down()));
        }
        assert_eq!(h.lines(), ["[net] udp 1.1.1.1:53: down"]);
        assert_eq!(h.stack.udp_count(), 0);
        assert!(h.take().is_empty());
        h.send(&udp(5100, ip(1, 1, 1, 1), 53, b"x"));
        h.event(Event::Datagram(FlowId(11), b"y".to_vec()));
        h.event(Event::FlowClosed(FlowId(11), down()));
        assert_eq!(h.lines().len(), 2);
        // A clean close and an unknown flow say nothing.
        h.event(Event::FlowClosed(FlowId(99), down()));
        h.send(&udp(5101, ip(1, 1, 1, 1), 53, b"x"));
        h.event(Event::FlowClosed(FlowId(12), None));
        assert_eq!(h.lines().len(), 2);
    }

    #[test]
    fn udp_follows_the_policy() {
        let be = || FakeBackend {
            udp: true,
            ..FakeBackend::default()
        };
        let mut p = Policy::open();
        p.deny = vec![Range::parse("8.8.8.0/24").unwrap()];
        let mut h = Harness::new(be(), p);
        h.send(&udp(5000, ip(8, 8, 8, 8), 53, b"x"));
        h.send(&udp(5001, ip(8, 8, 8, 8), 53, b"x"));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|x| x.icmp_type == Some(3) && x.f[35] == 3));
        assert!(h.be.flows.is_empty());
        assert_eq!(
            h.lines(),
            ["[net] udp 8.8.8.8:53: denied by the network policy"]
        );

        let mut p = Policy::open();
        p.deny = vec![Range::parse("127.0.0.0/8").unwrap()];
        let mut h = Harness::new(be(), p.clone());
        h.send(&udp(5000, GATEWAY, 9999, b"x"));
        assert_eq!(h.take().len(), 1);
        assert!(h.be.flows.is_empty());
        assert_eq!(
            h.lines(),
            ["[net] udp 10.0.2.2:9999: denied by the network policy"]
        );
        p.host_loopback = false;
        let mut h = Harness::new(be(), p);
        h.send(&udp(5000, GATEWAY, 9999, b"x"));
        assert_eq!(h.take().len(), 1);
        assert!(h.be.flows.is_empty());

        let mut h = Harness::new(be(), Policy::closed());
        for port in 1000..1065 {
            h.send(&udp(port, ip(8, 8, 8, 8), 53, b"x"));
        }
        assert_eq!(h.stack.udp_count(), 64);
        assert_eq!(h.be.flows_closed, [FlowId(1)]);
        h.be.names = vec![ip(198, 18, 0, 1)];
        h.send(&udp(2000, ip(198, 18, 0, 1), 53, b"x"));
        assert!(h.take().is_empty());
        assert_eq!(h.be.flows.last().unwrap().1.to_string(), "198.18.0.1:53");
    }

    #[test]
    fn short_and_oversized_udp_is_handled() {
        let mut h = udp_open_backend();
        h.send(&ipv4(17, GUEST, ip(1, 1, 1, 1), &[0; 7]));
        assert!(h.be.flows.is_empty() && h.take().is_empty());
        // The UDP length field cuts the payload.
        let mut f = udp(5000, ip(1, 1, 1, 1), 53, b"abcdef");
        f[14 + 20 + 4 + 1] = 8 + 2;
        h.send(&f);
        assert_eq!(sent_to(&h, 1), [b"ab".to_vec()]);
    }

    // --- TCP ------------------------------------------------------------------------

    const D: Ipv4Addr = Ipv4Addr::new(93, 184, 215, 14);
    const C1: ConnId = ConnId(1);

    /// A SYN from the guest's `port` to D:80.
    fn syn(port: u16, seq: u32, opts: &[u8]) -> Vec<u8> {
        tcp(port, D, 80, seq, 0, SYN, &[], opts)
    }

    /// A segment from guest port 40005 to D:80.
    fn seg(seq: u32, ack: u32, flags: u8, payload: &[u8]) -> Vec<u8> {
        tcp(40005, D, 80, seq, ack, flags, payload, &[])
    }

    /// Opens C1 from guest port 40005 (its ISN 1) to D:80 and ACKs the SYN-ACK with `win`.
    fn established<B: TestBackend>(h: &mut Harness<B>, opts: &[u8], win: u16) -> u32 {
        established_on(h, 40005, C1, opts, win)
    }

    /// Opens `id` from guest `port` (its ISN 1) to D:80 and ACKs the SYN-ACK with `win`.
    fn established_on<B: TestBackend>(
        h: &mut Harness<B>,
        port: u16,
        id: ConnId,
        opts: &[u8],
        win: u16,
    ) -> u32 {
        h.send(&syn(port, 1, opts));
        h.event(Event::Connected(id));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].flags, Some(SYN | ACK));
        let iss = r[0].seq.unwrap();
        let ack = iss.wrapping_add(1);
        h.send(&tcp_win(port, D, 80, 2, ack, ACK, &[], &[], win));
        assert!(h.take().is_empty());
        iss
    }

    fn refused(text: &str) -> Option<NetError> {
        Some(NetError {
            refused: true,
            text: text.into(),
        })
    }

    #[test]
    fn a_refused_connect_and_an_unknown_segment_are_resets() {
        let mut h = open();
        h.send(&tcp(40000, GATEWAY, 8080, 100, 0, SYN, &[], &[]));
        assert!(h.take().is_empty(), "the SYN-ACK waits for the connect");
        let to = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 8080);
        assert_eq!(h.be.connects, [(C1, to)]);
        h.event(Event::Closed(C1, refused("Connection refused")));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq, r[0].ack),
            (Some(20), Some(0), Some(101))
        );
        assert_eq!((r[0].src, r[0].sport), (Some(GATEWAY), Some(8080)));
        assert_eq!((r[0].dst, r[0].dport), (Some(GUEST), Some(40000)));
        assert_eq!(
            h.lines(),
            ["[net] tcp connect 10.0.2.2:8080: Connection refused"]
        );
        assert_eq!(h.stack.tcp_count(), 0);
        assert!(h.be.destroyed.is_empty(), "the backend closed it itself");

        h.send(&tcp(40001, GATEWAY, 8080, 5, 77, ACK, &[], &[]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq, r[0].ack),
            (Some(4), Some(77), Some(0))
        );
        // Without ACK: RST|ACK for the segment's data and FIN; a RST gets nothing.
        h.send(&tcp(40002, GATEWAY, 8080, 5, 0, FIN, b"abc", &[]));
        h.send(&tcp(40003, GATEWAY, 8080, 5, 9, RST | ACK, &[], &[]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq, r[0].ack),
            (Some(20), Some(0), Some(9))
        );
        assert_eq!(h.stack.stats().tcp_opened, 1);
        assert_eq!(h.lines().len(), 1);
    }

    #[test]
    fn tcp_echo_with_handshake_tso_data_and_close() {
        let mut h = Harness::new(EchoBackend::default(), Policy::open());
        let mss_ws = [2, 4, 5, 0xb4, 1, 3, 3, 7];
        h.send(&tcp(40002, GATEWAY, 7, 1000, 0, SYN, &[], &mss_ws));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].flags, r[0].ack), (Some(18), Some(1001)));
        assert_eq!(r[0].f[46], 7 << 4, "8 option bytes");
        assert_eq!(r[0].f[54..62], [2, 4, 5, 0xb4, 1, 3, 3, 4]);
        assert_eq!(r[0].win, Some(16384));
        let mut snd = 1001u32;
        let mut rcv = r[0].seq.unwrap().wrapping_add(1);
        h.send(&tcp(40002, GATEWAY, 7, snd, rcv, ACK, &[], &[]));

        let data: Vec<u8> = (0..300 * 1024).map(|i| ((i * 7) & 255) as u8).collect();
        for chunk in data.chunks(65000) {
            h.send(&tcp(40002, GATEWAY, 7, snd, rcv, ACK, chunk, &[]));
            snd = snd.wrapping_add(chunk.len() as u32);
        }
        h.send(&tcp(40002, GATEWAY, 7, snd, rcv, FIN | ACK, &[], &[]));
        snd = snd.wrapping_add(1);

        let mut got = Vec::new();
        let mut fin = false;
        for _ in 0..1000 {
            let r = h.take();
            if r.is_empty() {
                break;
            }
            for f in r {
                let flags = f.flags.unwrap();
                assert_eq!(flags & RST, 0, "unexpected RST");
                if !f.payload.is_empty() {
                    assert_eq!(f.seq, Some(rcv), "in-order segment");
                    assert!(f.payload.len() <= 1460);
                    got.extend_from_slice(&f.payload);
                    rcv = rcv.wrapping_add(f.payload.len() as u32);
                }
                if flags & FIN != 0 {
                    fin = true;
                    rcv = rcv.wrapping_add(1);
                }
                h.send(&tcp(40002, GATEWAY, 7, snd, rcv, ACK, &[], &[]));
            }
        }
        assert!(fin, "a FIN");
        assert_eq!(got.len(), data.len());
        assert!(got == data, "the data came back");
        assert_eq!(h.stack.tcp_count(), 0);
    }

    #[test]
    fn retransmits_after_the_rto_and_keeps_to_the_window() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4], 65535);
        let t0 = h.now;
        h.event(Event::Data(C1, vec![1; 100 * 1024]));
        let r = h.take();
        // 65535 bytes of window: 44 full segments and one of 1295.
        assert_eq!(r.iter().map(|f| f.payload.len()).sum::<usize>(), 65535);
        assert_eq!(r.len(), 45);
        assert_eq!(r[0].seq, Some(iss.wrapping_add(1)));
        assert_eq!(h.stack.queued_bytes(), 100 * 1024);
        assert_eq!(h.stack.next_deadline(), Some(t0 + Duration::from_secs(1)));
        h.advance(Duration::from_millis(999));
        assert!(h.take().is_empty());
        h.advance(Duration::from_millis(1));
        let r = h.take();
        assert_eq!(r.len(), 45);
        assert_eq!(
            r[0].seq,
            Some(iss.wrapping_add(1)),
            "go back N from snd_una"
        );
        assert_eq!(h.stack.next_deadline(), Some(t0 + Duration::from_secs(3)));
    }

    #[test]
    fn the_rto_doubles_to_8_s_and_resets_after_8_retries() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4], 65535);
        h.event(Event::Data(C1, vec![7; 100]));
        assert_eq!(h.take().len(), 1);
        let mut resent = Vec::new();
        let mut reset = Vec::new();
        for s in 1..=60 {
            h.advance(Duration::from_secs(1));
            for f in h.take() {
                if f.flags == Some(RST | ACK) {
                    assert_eq!(f.seq, Some(iss.wrapping_add(101)));
                    reset.push(s);
                } else {
                    assert_eq!((f.seq, f.payload.len()), (Some(iss.wrapping_add(1)), 100));
                    resent.push(s);
                }
            }
        }
        assert_eq!(resent, [1, 3, 7, 15, 23, 31, 39, 47]);
        assert_eq!(reset, [55]);
        assert_eq!(
            h.lines(),
            ["[net] tcp 93.184.215.14:80: guest unresponsive, resetting"]
        );
        assert_eq!(h.be.destroyed, [C1]);
        assert_eq!(h.stack.tcp_count(), 0);
        assert_eq!(h.stack.next_deadline(), None);
    }

    #[test]
    fn a_zero_window_gets_probes() {
        let mut h = open();
        let iss = established(&mut h, &[], 0);
        h.event(Event::Data(C1, b"0123456789".to_vec()));
        assert!(h.take().is_empty(), "no room in the window");
        h.advance(Duration::from_secs(1));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].flags, r[0].seq), (Some(ACK), Some(iss)));
        assert!(r[0].payload.is_empty());
        h.advance(Duration::from_secs(1));
        assert!(h.take().is_empty(), "the RTO doubled");
        h.advance(Duration::from_secs(1));
        assert_eq!(h.take().len(), 1);
        // The window opens: the data goes.
        h.send(&tcp_win(
            40005,
            D,
            80,
            2,
            iss.wrapping_add(1),
            ACK,
            &[],
            &[],
            100,
        ));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].payload, b"0123456789");
    }

    #[test]
    fn half_close_both_ways() {
        let mut h = open();
        let iss = established(&mut h, &[], 65535);
        let at = |n: u32| iss.wrapping_add(n);
        h.send(&seg(2, at(1), FIN | ACK, &[]));
        assert_eq!(h.be.ended, [C1]);
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].flags, r[0].ack), (Some(ACK), Some(3)));
        h.event(Event::Data(C1, b"x".to_vec()));
        h.event(Event::End(C1));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert_eq!(
            (r[0].seq, r[0].payload.as_slice()),
            (Some(at(1)), &b"x"[..])
        );
        assert_eq!((r[1].flags, r[1].seq), (Some(FIN | ACK), Some(at(2))));
        assert_eq!(h.stack.tcp_count(), 1);
        h.send(&seg(3, at(3), ACK, &[]));
        assert_eq!(h.stack.tcp_count(), 0);
        assert_eq!(h.be.destroyed, [C1]);
        assert!(h.take().is_empty());

        // The other way round: the host ends first, the guest still sends, then ends.
        h.send(&syn(40006, 1, &[]));
        h.event(Event::Connected(ConnId(2)));
        let iss = h.take()[0].seq.unwrap();
        let at = |n: u32| iss.wrapping_add(n);
        let seg2 = |seq, ack, flags, p: &[u8]| tcp(40006, D, 80, seq, ack, flags, p, &[]);
        h.send(&seg2(2, at(1), ACK, &[]));
        h.event(Event::Closed(ConnId(2), None));
        let r = h.take();
        assert_eq!(
            (r.len(), r[0].flags, r[0].seq),
            (1, Some(FIN | ACK), Some(at(1)))
        );
        h.send(&seg2(2, at(2), ACK, b"late"));
        assert_eq!(h.be.written[&ConnId(2)], b"late");
        assert_eq!(h.take()[0].ack, Some(6));
        h.send(&seg2(6, at(2), FIN | ACK, &[]));
        assert_eq!(h.be.ended, [C1, ConnId(2)]);
        assert_eq!(h.take()[0].ack, Some(7));
        assert_eq!(h.stack.tcp_count(), 0);
    }

    #[test]
    fn a_retransmitted_syn_is_answered_again() {
        let mut h = open();
        h.send(&syn(40005, 1, &[]));
        h.send(&syn(40005, 1, &[]));
        assert!(h.take().is_empty(), "nothing to say while connecting");
        h.event(Event::Connected(C1));
        let first = h.take();
        h.send(&syn(40005, 1, &[]));
        let again = h.take();
        assert_eq!((first.len(), again.len()), (1, 1));
        assert_eq!(again[0].flags, Some(SYN | ACK));
        assert_eq!(again[0].seq, first[0].seq);
        assert_eq!(h.be.connects.len(), 1);
        h.send(&syn(40005, 99, &[]));
        assert_eq!(h.be.destroyed, [C1]);
        assert_eq!(h.be.connects.len(), 2);
        assert_eq!(h.be.connects[1].0, ConnId(2));
        assert_eq!(h.stack.tcp_count(), 1);
        assert!(h.take().is_empty());
        assert_eq!(h.stack.stats().tcp_opened, 2);
    }

    #[test]
    fn the_send_buffer_pauses_and_resumes_the_backend() {
        let mut h = open();
        established(&mut h, &[2, 4, 5, 0xb4], 65535);
        h.event(Event::Data(C1, vec![3; 600 * 1024]));
        assert_eq!(h.be.paused, [C1]);
        for _ in 0..100 {
            let r = h.take();
            let Some(last) = r.last() else { break };
            let hi = last.seq.unwrap().wrapping_add(last.payload.len() as u32);
            h.send(&tcp_win(40005, D, 80, 2, hi, ACK, &[], &[], 65535));
            let q = h.stack.queued_bytes();
            if q < SNDBUF_HIGH / 2 {
                assert_eq!(h.be.resumed, [C1], "{q}");
            } else {
                assert!(h.be.resumed.is_empty(), "{q}");
            }
        }
        assert_eq!(h.stack.queued_bytes(), 0);
        assert_eq!(h.be.resumed, [C1]);
        assert_eq!(h.be.paused, [C1]);
    }

    #[test]
    fn the_window_follows_the_backends_buffer() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 0], 65535);
        h.send(&seg(2, iss.wrapping_add(1), ACK, b"a"));
        assert_eq!(h.take()[0].win, Some(16384), "RCVBUF >> 4");
        h.be.buffered.insert(C1, 200 * 1024);
        h.send(&seg(3, iss.wrapping_add(1), ACK, b"b"));
        assert_eq!(h.take()[0].win, Some(3584));
        // The last window was under half of RCVBUF: a drain sends the new one.
        h.be.buffered.insert(C1, 0);
        h.event(Event::Drained(C1));
        let r = h.take();
        assert_eq!((r.len(), r[0].flags, r[0].win), (1, Some(ACK), Some(16384)));
        h.event(Event::Drained(C1));
        assert!(h.take().is_empty());
        h.be.buffered.insert(C1, 300 * 1024);
        h.send(&seg(4, iss.wrapping_add(1), ACK, b"c"));
        let r = h.take();
        assert_eq!(
            (r[0].ack, r[0].win),
            (Some(4), Some(0)),
            "nothing taken past RCVBUF"
        );
        h.be.buffered.insert(C1, 0);
        h.event(Event::Drained(C1));
        assert_eq!(h.take()[0].win, Some(16384));
    }

    #[test]
    fn data_past_the_free_buffer_is_not_taken() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        h.be.buffered.insert(C1, 250 * 1024);
        let mut snd = 2u32;
        for c in vec![5u8; 64 * 1024].chunks(16 * 1024) {
            h.send(&seg(snd, iss.wrapping_add(1), ACK, c));
            snd += c.len() as u32;
        }
        assert_eq!(h.be.written[&C1].len(), 6 * 1024);
        let r = h.take();
        assert_eq!(r.len(), 4);
        assert!(r.iter().all(|f| f.ack == Some(2 + 6144)), "{r:?}");
        // A FIN behind data that was not taken waits too.
        h.send(&seg(2 + 6144, iss.wrapping_add(1), FIN | ACK, &[1; 7000]));
        assert!(h.be.ended.is_empty());
        assert_eq!(h.take()[0].ack, Some(2 + 12288));
    }

    #[test]
    fn out_of_order_data_gets_a_duplicate_ack() {
        let mut h = open();
        let iss = established(&mut h, &[], 65535);
        let una = iss.wrapping_add(1);
        h.send(&seg(2, una, ACK, b"abc"));
        assert_eq!(h.take()[0].ack, Some(5));
        h.send(&seg(105, una, ACK, b"zzz"));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((r[0].flags, r[0].ack), (Some(ACK), Some(5)));
        h.send(&seg(2, una, ACK, b"abc"));
        h.send(&seg(3, una, ACK, b"bc"));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|f| f.flags == Some(ACK) && f.ack == Some(5)));
        assert_eq!(h.be.written[&C1], b"abc");
        assert!(h.be.ended.is_empty());
        // Partly old: trimmed to the new part.
        h.send(&seg(3, una, ACK, b"bcde"));
        assert_eq!(h.be.written[&C1], b"abcde");
        assert_eq!(h.take()[0].ack, Some(7));
    }

    #[test]
    fn an_old_segment_that_acks_new_data_releases_the_rest() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4], 1460);
        let abc = |ack: u32| tcp_win(40005, D, 80, 2, ack, ACK, b"abc", &[], 1460);
        h.send(&abc(iss.wrapping_add(1)));
        h.take();
        h.event(Event::Data(C1, vec![9; 3000]));
        let r = h.take();
        assert_eq!((r.len(), r[0].payload.len()), (1, 1460));
        // A resent "abc" carries the ACK of those 1460 bytes: the next segment goes at once.
        h.send(&abc(iss.wrapping_add(1461)));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].seq, r[0].ack),
            (Some(iss.wrapping_add(1461)), Some(5))
        );
        assert_eq!(r[0].payload.len(), 1460);
        assert_eq!(h.be.written[&C1], b"abc");
    }

    #[test]
    fn tcp_follows_the_policy() {
        let mut p = Policy::open();
        p.deny = vec![Range::parse("8.8.8.0/24").unwrap()];
        let mut h = Harness::new(FakeBackend::default(), p);
        let g = ip(8, 8, 8, 8);
        h.send(&tcp(40000, g, 443, 10, 0, SYN, &[], &[]));
        h.send(&tcp(40001, g, 443, 20, 0, SYN, &[], &[]));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|f| f.flags == Some(RST | ACK)));
        assert_eq!((r[0].ack, r[1].ack), (Some(11), Some(21)));
        assert!(h.be.connects.is_empty());
        assert_eq!(
            h.lines(),
            ["[net] tcp connect 8.8.8.8:443: denied by the network policy"]
        );
        assert_eq!(h.stack.stats().tcp_opened, 0);

        let mut p = Policy::open();
        p.max_tcp = Some(2);
        let mut h = Harness::new(FakeBackend::default(), p);
        for port in 40000..40004 {
            h.send(&syn(port, 1, &[]));
        }
        assert_eq!(h.be.connects.len(), 2);
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|f| f.flags == Some(RST | ACK)));
        assert_eq!(
            h.lines(),
            ["[net] tcp: the network policy allows 2 connections at most"]
        );
        assert_eq!(h.stack.tcp_count(), 2);

        let mut p = Policy::open();
        p.deny = vec![Range::parse("127.0.0.0/8").unwrap()];
        let mut h = Harness::new(FakeBackend::default(), p);
        h.send(&tcp(40000, GATEWAY, 80, 1, 0, SYN, &[], &[]));
        h.send(&tcp(40001, DNS, 53, 1, 0, SYN, &[], &[]));
        let r = h.take();
        assert_eq!(r.len(), 2);
        assert!(r.iter().all(|f| f.flags == Some(RST | ACK)));
        assert!(h.be.connects.is_empty());
        assert_eq!(
            h.lines(),
            ["[net] tcp connect 10.0.2.2:80: denied by the network policy"]
        );

        let be = FakeBackend {
            names: vec![ip(198, 18, 0, 1)],
            ..FakeBackend::default()
        };
        let mut h = Harness::new(be, Policy::closed());
        h.send(&tcp(40000, ip(198, 18, 0, 1), 80, 1, 0, SYN, &[], &[]));
        let to = SocketAddrV4::new(ip(198, 18, 0, 1), 80);
        assert_eq!(h.be.connects, [(C1, to)]);
        assert!(h.take().is_empty());
    }

    #[test]
    fn a_full_receive_queue_holds_tcp_and_drops_the_rest() {
        let be = FakeBackend {
            udp: true,
            ..FakeBackend::default()
        };
        let mut h = Harness::new(be, Policy::open());
        h.out.cap = 16384;
        h.send(&udp(5000, ip(1, 1, 1, 1), 53, b"q"));
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        let data: Vec<u8> = (0..1 << 20).map(|i| (i % 251) as u8).collect();
        h.event(Event::Data(C1, data.clone()));
        assert!(h.out.bytes() <= 16384);
        assert!(h.out.wants_room);
        let held = h.out.frames.len();
        for _ in 0..30 {
            h.advance(Duration::from_secs(1));
            assert!(h.out.bytes() <= 16384);
        }
        assert_eq!(h.out.frames.len(), held, "nothing resent into a full queue");
        assert!(h.lines().is_empty());
        let queued: Vec<Parsed> = h.out.frames.iter().map(|f| parse(f)).collect();
        assert!(queued.iter().all(|f| f.flags.unwrap() & RST == 0));
        let seqs: std::collections::BTreeSet<u32> = queued.iter().map(|f| f.seq.unwrap()).collect();
        assert_eq!(seqs.len(), queued.len(), "no two copies of a segment");
        assert_eq!(h.out.dropped, 0);
        h.event(Event::Datagram(FlowId(1), vec![0; 1400]));
        assert_eq!(h.out.dropped, 1);

        let mut got = Vec::new();
        let mut rcv = iss.wrapping_add(1);
        for _ in 0..10_000 {
            if got.len() == data.len() {
                break;
            }
            for f in h.take() {
                assert_eq!(f.flags.unwrap() & RST, 0, "no reset");
                if !f.payload.is_empty() {
                    assert_eq!(f.seq, Some(rcv), "in order");
                    got.extend_from_slice(&f.payload);
                    rcv = rcv.wrapping_add(f.payload.len() as u32);
                }
            }
            h.send(&seg(2, rcv, ACK, &[]));
            h.room();
            assert!(h.out.bytes() <= 16384);
        }
        assert_eq!(got.len(), data.len());
        assert!(got == data);
        assert_eq!(h.stack.tcp_count(), 1);
        assert!(h.lines().is_empty());
    }

    #[test]
    fn bad_tcp_segments_are_dropped_and_counted() {
        let mut h = open();
        let mut off4 = syn(40000, 1, &[]);
        off4[14 + 20 + 12] = 4 << 4;
        let mut past = syn(40000, 1, &[]);
        past[14 + 20 + 12] = 15 << 4;
        let frames = [
            ipv4(6, GUEST, D, &[0; 19]),
            off4,
            past,
            syn(40000, 1, &[2, 8, 5, 0xb4]),
            syn(40000, 1, &[1, 1, 1, 2]),
            syn(40000, 1, &[3, 3, 7, 3]),
        ];
        for f in &frames {
            h.send(f);
        }
        assert!(h.take().is_empty());
        assert!(h.be.connects.is_empty());
        assert_eq!(h.stack.stats().malformed, 6);
        // 0 ends the options; 1 is one byte; a short MSS option is read as no MSS.
        h.send(&syn(40000, 1, &[1, 0, 9, 9]));
        h.send(&syn(40001, 1, &[2, 2, 1, 1]));
        assert_eq!(h.be.connects.len(), 2);
        assert_eq!(h.stack.stats().malformed, 6);
    }

    #[test]
    fn the_guests_mss_bounds_segments_and_sequence_numbers_wrap() {
        let mut h = open();
        let isn = u32::MAX - 1;
        h.send(&syn(40005, isn, &[]));
        h.event(Event::Connected(C1));
        let r = h.take();
        assert_eq!(r[0].ack, Some(u32::MAX));
        assert_eq!(
            r[0].f[46],
            6 << 4,
            "the MSS only: no window scale offered, none sent"
        );
        let una = r[0].seq.unwrap().wrapping_add(1);
        h.send(&seg(u32::MAX, una, ACK, &[]));
        h.send(&seg(u32::MAX, una, ACK, b"0123456789"));
        assert_eq!(h.be.written[&C1], b"0123456789");
        assert_eq!(h.take()[0].ack, Some(9));
        h.event(Event::Data(C1, vec![1; 2000]));
        let r = h.take();
        let sizes: Vec<usize> = r.iter().map(|f| f.payload.len()).collect();
        assert_eq!(sizes, [536, 536, 536, 392], "536 without the option");

        // A guest MSS past what one packet holds is cut to it.
        h.send(&syn(40006, 1, &[2, 4, 0xff, 0xff, 1, 3, 3, 14]));
        h.event(Event::Connected(ConnId(2)));
        let iss = h.take()[0].seq.unwrap();
        h.send(&tcp(40006, D, 80, 2, iss.wrapping_add(1), ACK, &[], &[]));
        h.event(Event::Data(ConnId(2), vec![2; 70000]));
        let r = h.take();
        assert_eq!(r[0].payload.len(), 65535 - 40);
        assert_eq!(r[0].f.len(), 14 + 65535);
    }

    #[test]
    fn backend_closes_and_stack_close() {
        let mut h = open();
        let iss = established(&mut h, &[], 65535);
        h.event(Event::Closed(
            C1,
            Some(NetError {
                refused: false,
                text: "Connection reset by peer".into(),
            }),
        ));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq),
            (Some(RST | ACK), Some(iss.wrapping_add(1)))
        );
        assert_eq!(
            h.lines(),
            ["[net] tcp 93.184.215.14:80: Connection reset by peer"]
        );
        assert_eq!(h.stack.tcp_count(), 0);
        // Events for a closed connection find nothing.
        h.event(Event::Data(C1, b"x".to_vec()));
        h.event(Event::Connected(C1));
        assert!(h.take().is_empty());

        // A guest RST closes its connection; close() closes the rest without a RST.
        h.send(&syn(40006, 1, &[]));
        h.send(&syn(40007, 1, &[]));
        h.send(&syn(40008, 1, &[]));
        h.event(Event::Connected(ConnId(2)));
        h.take();
        h.send(&tcp(40006, D, 80, 2, 0, RST, &[], &[]));
        assert_eq!(h.be.destroyed, [ConnId(2)]);
        h.event(Event::Connected(ConnId(3)));
        h.take();
        assert!(h.stack.next_deadline().is_some());
        h.stack.close(&mut h.be);
        assert_eq!(h.be.destroyed, [ConnId(2), ConnId(3), ConnId(4)]);
        assert_eq!(h.stack.tcp_count(), 0);
        assert_eq!(h.stack.next_deadline(), None);
        assert!(h.take().is_empty());
    }

    #[test]
    fn a_window_update_dropped_at_the_cap_is_owed_until_room() {
        let mut h = open();
        h.out.cap = 3 * 1514;
        let ws = [2, 4, 5, 0xb4, 1, 3, 3, 7];
        let iss = established(&mut h, &ws, 65535);
        let iss2 = established_on(&mut h, 40006, ConnId(2), &ws, 65535);
        // C1 uploads into a full backend: window 0.
        h.be.buffered.insert(C1, RCVBUF);
        h.send(&seg(2, iss.wrapping_add(1), ACK, b"x"));
        assert_eq!(h.take()[0].win, Some(0));
        // C2 downloads and fills the queue; the guest takes no frames.
        h.event(Event::Data(ConnId(2), vec![7; 10 * 1460]));
        assert_eq!(h.out.frames.len(), 3);
        h.out.wants_room = false;
        // The backend drains: the update does not fit and is owed.
        h.be.buffered.insert(C1, 0);
        h.event(Event::Drained(C1));
        assert_eq!(h.out.dropped, 1);
        assert!(h.out.wants_room);
        h.event(Event::Drained(C1));
        assert_eq!(
            h.out.dropped, 2,
            "the window 0 sent before is still the last one queued"
        );
        h.take();
        h.room();
        let r = h.take();
        assert_eq!(r.len(), 3);
        assert_eq!((r[0].dport, r[0].flags), (Some(40005), Some(ACK)));
        assert_eq!((r[0].ack, r[0].win), (Some(2), Some(16384)));
        let next = iss2.wrapping_add(1 + 3 * 1460);
        assert_eq!((r[1].dport, r[1].seq), (Some(40006), Some(next)));
        // A zero-window probe (zero length, one before rcv_nxt) gets the open window.
        h.send(&seg(1, iss.wrapping_add(1), ACK, &[]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].ack, r[0].win),
            (Some(ACK), Some(2), Some(16384))
        );
    }

    #[test]
    fn a_zero_length_segment_before_rcv_nxt_gets_an_ack() {
        let mut h = open();
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        let una = iss.wrapping_add(1);
        h.be.buffered.insert(C1, RCVBUF);
        h.send(&seg(2, una, ACK, b"abc"));
        assert_eq!(h.take()[0].win, Some(0));
        // The backend drained without a word: the guest's probe learns the window.
        h.be.buffered.insert(C1, 0);
        h.send(&seg(1, una, ACK, &[]));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].seq, r[0].ack, r[0].win),
            (Some(una), Some(2), Some(16384))
        );
        // A keepalive gets an ACK too; a plain ACK at rcv_nxt gets nothing.
        h.send(&seg(1, una, ACK, &[]));
        assert_eq!(h.take().len(), 1);
        h.send(&seg(2, una, ACK, &[]));
        assert!(h.take().is_empty());
    }

    #[test]
    fn on_room_goes_on_with_held_connections_in_id_order() {
        let mut h = open();
        h.out.cap = 4 * 1514;
        let ws = [2, 4, 5, 0xb4, 1, 3, 3, 7];
        let iss1 = established(&mut h, &ws, 65535);
        let iss2 = established_on(&mut h, 40006, ConnId(2), &ws, 65535);
        h.event(Event::Data(C1, vec![1; 6 * 1460]));
        h.event(Event::Data(ConnId(2), vec![2; 6 * 1460]));
        let r = h.take();
        assert_eq!(r.len(), 4);
        assert!(r.iter().all(|f| f.dport == Some(40005)));
        // The guest took the frames but sent no ACK: on_room alone goes on.
        h.room();
        let r = h.take();
        let got: Vec<(Option<u16>, Option<u32>)> = r.iter().map(|f| (f.dport, f.seq)).collect();
        let at = |iss: u32, n: u32| Some(iss.wrapping_add(1 + n * 1460));
        assert_eq!(
            got,
            [
                (Some(40005), at(iss1, 4)),
                (Some(40005), at(iss1, 5)),
                (Some(40006), at(iss2, 0)),
                (Some(40006), at(iss2, 1)),
            ]
        );
    }

    #[test]
    fn an_ack_above_a_go_back_cut_short_is_taken() {
        let mut h = open();
        h.out.cap = 4 * 1514;
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        let una = iss.wrapping_add(1);
        h.event(Event::Data(C1, vec![5; 4 * 1460]));
        assert_eq!(h.out.frames.len(), 4);
        // The guest takes two frames; the timer finds room for two resends only.
        h.out.frames.drain(..2);
        h.advance(Duration::from_secs(1));
        let seqs: Vec<u32> = h.out.frames.iter().map(|f| parse(f).seq.unwrap()).collect();
        let at = |n: u32| una.wrapping_add(n * 1460);
        assert_eq!(seqs, [at(2), at(3), at(0), at(1)]);
        // The guest has every first copy and acknowledges all of them.
        h.take();
        h.send(&seg(2, at(4), ACK, &[]));
        assert_eq!(h.stack.queued_bytes(), 0);
        assert!(h.take().is_empty(), "nothing is sent again");
        assert_eq!(h.stack.next_deadline(), None);
        for _ in 0..60 {
            h.advance(Duration::from_secs(1));
        }
        assert!(h.take().is_empty());
        assert!(h.lines().is_empty());
        assert_eq!(h.stack.tcp_count(), 1);
    }

    #[test]
    fn sending_wraps_past_2_to_the_32() {
        // This seed's first ISS is 2^32 - 3058: the third segment crosses the wrap.
        let cfg = StackConfig {
            mac: DEFAULT_MAC,
            mtu: None,
            policy: Policy::open(),
            seed: 1_009_365,
        };
        let mut h = Harness::with_config(FakeBackend::default(), cfg);
        h.out.cap = 4 * 1514;
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        assert_eq!(iss, u32::MAX - 3057);
        let una = iss.wrapping_add(1);
        let at = |n: u32| una.wrapping_add(n * 1460);
        let data: Vec<u8> = (0..40 * 1024).map(|i| (i % 253) as u8).collect();
        h.event(Event::Data(C1, data.clone()));
        // A go-back cut short across the wrap, then an ACK past the rewound snd_nxt.
        h.out.frames.drain(..2);
        h.advance(Duration::from_secs(1));
        let seqs: Vec<u32> = h.out.frames.iter().map(|f| parse(f).seq.unwrap()).collect();
        assert_eq!(seqs, [at(2), at(3), at(0), at(1)]);
        assert!(at(3) < at(2), "the fourth segment starts past the wrap");
        h.take();
        let mut got = data[..4 * 1460].to_vec();
        let mut rcv = at(4);
        for _ in 0..1000 {
            h.send(&seg(2, rcv, ACK, &[]));
            h.room();
            let r = h.take();
            if r.is_empty() {
                break;
            }
            for f in r {
                assert_eq!(f.flags.unwrap() & RST, 0);
                assert_eq!(f.seq, Some(rcv), "in order, nothing sent twice");
                got.extend_from_slice(&f.payload);
                rcv = rcv.wrapping_add(f.payload.len() as u32);
            }
        }
        assert!(got == data);
        assert_eq!(rcv, una.wrapping_add(data.len() as u32));
        assert_eq!((h.stack.queued_bytes(), h.stack.next_deadline()), (0, None));
        assert!(h.lines().is_empty());
    }

    #[test]
    fn a_fin_acknowledged_past_a_go_back_is_not_sent_again() {
        let mut h = open();
        h.out.cap = 3 * 1514;
        let iss = established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        let at = |n: u32| iss.wrapping_add(1 + n * 1460);
        h.event(Event::Data(C1, vec![5; 2 * 1460]));
        h.event(Event::End(C1));
        assert_eq!(h.out.frames.len(), 3, "two segments and the FIN");
        h.out.frames.drain(..1);
        h.advance(Duration::from_secs(1));
        let seqs: Vec<u32> = h.out.frames.iter().map(|f| parse(f).seq.unwrap()).collect();
        assert_eq!(
            seqs,
            [at(1), at(2), at(0)],
            "the go-back stopped before the FIN"
        );
        h.take();
        // The guest acknowledges the data and the FIN: nothing goes again.
        h.send(&seg(2, at(2).wrapping_add(1), ACK, &[]));
        assert!(h.take().is_empty());
        h.send(&seg(2, at(2).wrapping_add(1), FIN | ACK, &[]));
        let r = h.take();
        assert_eq!((r.len(), r[0].flags, r[0].ack), (1, Some(ACK), Some(3)));
        assert_eq!(h.stack.tcp_count(), 0);
        assert_eq!(h.be.destroyed, [C1]);
    }

    #[test]
    fn a_backend_that_ignores_pause_is_reset() {
        let mut h = open();
        established(&mut h, &[2, 4, 5, 0xb4], 65535);
        h.event(Event::Data(C1, vec![1; SNDBUF_HIGH]));
        assert_eq!(h.be.paused, [C1]);
        h.take();
        // The read in progress when the pause came is taken.
        h.event(Event::Data(C1, vec![2; 1000]));
        assert!(h.take().is_empty());
        assert_eq!(h.stack.queued_bytes(), SNDBUF_HIGH + 1000);
        assert!(h.be.destroyed.is_empty());
        // One more: the backend ignored the pause.
        h.event(Event::Data(C1, vec![3; 1000]));
        let r = h.take();
        assert_eq!((r.len(), r[0].flags), (1, Some(RST | ACK)));
        assert_eq!(
            h.lines(),
            ["[net] tcp 93.184.215.14:80: the backend ignored pause, resetting"]
        );
        assert_eq!(h.be.destroyed, [C1]);
        assert_eq!(h.stack.tcp_count(), 0);
    }

    #[test]
    fn one_late_read_is_allowed_per_pause() {
        let mut h = open();
        established(&mut h, &[2, 4, 5, 0xb4, 1, 3, 3, 7], 65535);
        for round in 1..=2 {
            h.event(Event::Data(C1, vec![1; SNDBUF_HIGH]));
            assert_eq!(h.be.paused.len(), round);
            h.event(Event::Data(C1, vec![2; 1000]));
            for _ in 0..10 {
                let r = h.take();
                let Some(last) = r.last() else { break };
                assert_eq!(last.flags.unwrap() & RST, 0, "round {round}");
                let hi = last.seq.unwrap().wrapping_add(last.payload.len() as u32);
                h.send(&seg(2, hi, ACK, &[]));
            }
            assert_eq!(h.be.resumed.len(), round);
        }
        assert!(h.lines().is_empty());
        assert!(h.be.destroyed.is_empty());
        assert_eq!(h.stack.tcp_count(), 1);
    }

    #[test]
    fn a_connect_that_never_answers_times_out() {
        let mut h = open();
        let t0 = h.now;
        h.send(&syn(40005, 1, &[]));
        assert_eq!(h.stack.next_deadline(), Some(t0 + Duration::from_secs(30)));
        h.advance(Duration::from_millis(29_999));
        assert!(h.take().is_empty());
        h.advance(Duration::from_millis(1));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!(
            (r[0].flags, r[0].seq, r[0].ack),
            (Some(RST | ACK), Some(0), Some(2))
        );
        assert_eq!(h.lines(), ["[net] tcp connect 93.184.215.14:80: timed out"]);
        assert_eq!(h.be.destroyed, [C1]);
        assert_eq!((h.stack.tcp_count(), h.stack.next_deadline()), (0, None));
        // A connect answered in time has no deadline left: the SYN-ACK's RTO follows.
        h.send(&syn(40006, 1, &[]));
        h.advance(Duration::from_secs(10));
        h.event(Event::Connected(ConnId(2)));
        assert_eq!(h.take()[0].flags, Some(SYN | ACK));
        assert_eq!(
            h.stack.next_deadline(),
            Some(h.now + Duration::from_secs(1))
        );
        h.advance(Duration::from_secs(1));
        assert_eq!(
            h.take()[0].flags,
            Some(SYN | ACK),
            "the SYN-ACK again, no reset"
        );
        assert_eq!(h.lines().len(), 1);
    }
}
