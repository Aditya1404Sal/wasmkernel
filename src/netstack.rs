// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The guest's network stack (Node's js/core/net.ts without its tunnel): it answers the guest's
//! frames and reaches the host only through `Backend`, so it does no I/O of its own.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::net::{Ipv4Addr, SocketAddrV4};
use std::time::{Duration, Instant};

use crate::disk::Log;
use crate::netpolicy::{Kind, Policy, Refusals};

#[cfg(test)]
mod random;
mod tcp;
use tcp::{ACK, Conn};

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
/// A queue that grew past this many bytes gives its memory back when it empties.
pub(crate) const KEEP_CAPACITY: usize = 64 * 1024;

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
    /// Connects to `host` (an IPv4 literal or a name) on `port`; answers as `connect` does.
    #[allow(dead_code)] // used by the routes and name policy wrappers
    fn connect_host(&mut self, id: ConnId, host: &str, port: u16) {
        match host.parse::<Ipv4Addr>() {
            Ok(a) => self.connect(id, SocketAddrV4::new(a, port)),
            Err(_) => {
                let text = format!("cannot connect to {host} by name");
                let refused = false;
                self.fail_connect(id, NetError { refused, text });
            }
        }
    }
    /// Ends a connection it cannot open with `Closed(id, Some(err))`, as a failed `connect`.
    #[allow(dead_code)] // used by the routes and name policy wrappers
    fn fail_connect(&mut self, id: ConnId, err: NetError);
    /// The backend answers this name itself: its lookup is asked even with `Policy.dns` off.
    fn answers_name(&self, _name: &str) -> bool {
        false
    }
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

    #[cfg(test)]
    pub(crate) fn tcp_count(&self) -> usize {
        self.conns.len()
    }

    #[cfg(test)]
    pub(crate) fn udp_count(&self) -> usize {
        self.flows.len()
    }

    #[cfg(test)]
    pub(crate) fn lookup_count(&self) -> usize {
        self.lookups.len()
    }

    /// Every TCP send queue together.
    #[cfg(test)]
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
            // No flow may open: as a port that does not answer.
            None if self.policy.max_udp_flows == 0 => {
                self.icmp_unreachable(out, dst, GUEST, 3, quote);
                return;
            }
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
        let text = String::from_utf8_lossy(&name).into_owned();
        if !self.policy.dns && !be.answers_name(&text) {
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
        be.lookup(id, &text);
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

    pub(super) fn ip(a: u8, b: u8, c: u8, d: u8) -> Ipv4Addr {
        Ipv4Addr::new(a, b, c, d)
    }

    fn be16(b: &[u8], i: usize) -> u16 {
        u16::from_be_bytes([b[i], b[i + 1]])
    }

    pub(super) fn open() -> Harness<FakeBackend> {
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
    fn connect_host_with_a_literal_is_connect() {
        let mut be = FakeBackend::default();
        be.connect_host(ConnId(1), "192.0.2.1", 443);
        let to = SocketAddrV4::new(ip(192, 0, 2, 1), 443);
        assert_eq!(be.connects, [(ConnId(1), to)]);
        assert!(be.events.is_empty());
        // A backend that cannot connect by name answers as a failed connect.
        be.connect_host(ConnId(2), "api.local", 80);
        assert_eq!(be.connects.len(), 1);
        let text = "cannot connect to api.local by name".to_string();
        let failed = Some(NetError {
            refused: false,
            text,
        });
        assert_eq!(be.events, [Event::Closed(ConnId(2), failed)]);
    }

    #[test]
    fn a_name_the_backend_answers_resolves_with_dns_off() {
        let p = Policy {
            dns: false,
            ..Policy::open()
        };
        let be = FakeBackend {
            answers: vec!["api.local".into()],
            ..FakeBackend::default()
        };
        let mut h = Harness::new(be, p);
        h.send(&udp(5353, DNS, 53, &dns_query("api.local", 1, 1)));
        assert_eq!(h.be.lookups, [(QueryId(1), "api.local".to_string())]);
        h.event(Event::Lookup(QueryId(1), Ok(vec![ip(198, 51, 100, 1)])));
        let a = &h.take()[0].payload;
        assert_eq!((be16(a, 0), a[3] & 15, be16(a, 6)), (1, 0, 1));
        assert_eq!(a[a.len() - 4..], [198, 51, 100, 1]);
        assert!(h.lines().is_empty());

        // Any other name: SERVFAIL and the line, as without such a backend.
        h.send(&udp(5353, DNS, 53, &dns_query("other.test", 1, 2)));
        let r = h.take();
        assert_eq!(r.len(), 1);
        assert_eq!((be16(&r[0].payload, 0), r[0].payload[3] & 15), (2, 2));
        assert_eq!(h.be.lookups.len(), 1);
        assert_eq!(
            h.lines(),
            ["[net] dns: lookups are off by the network policy"]
        );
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
    fn no_udp_flows_allowed_is_port_unreachable() {
        let be = FakeBackend {
            udp: true,
            ..FakeBackend::default()
        };
        let p = Policy {
            max_udp_flows: 0,
            ..Policy::open()
        };
        let mut h = Harness::new(be, p);
        for port in [5000, 5001] {
            h.send(&udp(port, ip(1, 1, 1, 1), 123, b"x"));
            let r = h.take();
            assert_eq!(r.len(), 1, "{r:?}");
            assert_eq!((r[0].icmp_type, r[0].f[35]), (Some(3), 3));
        }
        assert!(h.be.flows.is_empty());
        assert_eq!(h.stack.udp_count(), 0);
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
}
