// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The guest and the backend at random: whatever their frames and events, no panic, no hang, and
//! memory within the caps after every step.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::net::{Ipv4Addr, SocketAddrV4};
use std::time::Duration;

use super::*;
use crate::nettest::*;

const FIN: u8 = 1;
const SYN: u8 = 2;
const RST: u8 = 4;
const PSH: u8 = 8;
const ACK: u8 = 16;

/// Deliberate breaks of the pause contract per run.
const MAX_BREAKS: u64 = 6;

/// xorshift64.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        for _ in 0..8 {
            r.next();
        }
        r
    }

    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    /// In `0..n`.
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    /// In `lo..=hi`.
    fn range(&mut self, lo: usize, hi: usize) -> usize {
        lo + self.below(hi - lo + 1)
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    fn byte(&mut self) -> u8 {
        self.next() as u8
    }

    fn u16(&mut self) -> u16 {
        self.next() as u16
    }

    fn u32(&mut self) -> u32 {
        self.next() as u32
    }

    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        let mut v = Vec::with_capacity(n + 8);
        while v.len() < n {
            v.extend_from_slice(&self.next().to_le_bytes());
        }
        v.truncate(n);
        v
    }

    /// Mostly short, sometimes up to `max`.
    fn len(&mut self, max: usize) -> usize {
        match self.below(10) {
            0..=5 => self.below(max.min(64) + 1),
            6..=8 => self.below(max.min(1500) + 1),
            _ => self.below(max + 1),
        }
    }

    fn addr(&mut self) -> Ipv4Addr {
        const ADDRS: [Ipv4Addr; 16] = [
            GATEWAY,
            DNS,
            GUEST,
            Ipv4Addr::new(10, 0, 2, 9),
            Ipv4Addr::new(93, 184, 215, 14),
            Ipv4Addr::new(1, 1, 1, 1),
            Ipv4Addr::new(8, 8, 8, 8),
            Ipv4Addr::new(151, 101, 1, 69),
            Ipv4Addr::new(10, 9, 9, 9),
            Ipv4Addr::new(127, 0, 0, 1),
            Ipv4Addr::new(192, 168, 1, 1),
            Ipv4Addr::new(172, 16, 0, 1),
            Ipv4Addr::new(198, 18, 0, 1),
            Ipv4Addr::new(224, 0, 0, 1),
            Ipv4Addr::BROADCAST,
            Ipv4Addr::UNSPECIFIED,
        ];
        if self.one_in(6) {
            Ipv4Addr::from(self.u32())
        } else {
            self.pick(&ADDRS)
        }
    }

    fn port(&mut self) -> u16 {
        if self.one_in(3) {
            self.u16()
        } else {
            self.pick(&[80, 443, 53, 7, 22, 8080, 67, 68, 0, 65535])
        }
    }

    /// Backend error text: letters, control characters and other scripts.
    fn text(&mut self) -> String {
        const CHARS: [char; 12] = [
            'a', 'z', ' ', ':', '\n', '\r', '\x1b', '\0', '\u{85}', '\u{9b}', 'é', '漢',
        ];
        (0..self.below(40)).map(|_| self.pick(&CHARS)).collect()
    }
}

/// The backend's view of a connection, from `connect` to `destroy` or its own last `Closed`.
#[derive(Default)]
struct BConn {
    connected: bool,
    /// `End` or `Closed(None)` sent: the stack drops later `Data`.
    ended: bool,
    paused: bool,
    /// The one `Data` the pause contract allows was sent.
    late: bool,
}

/// Records what the stack asked; the test sends its events at random.
#[derive(Default)]
struct RandomBackend {
    udp: bool,
    names: Vec<Ipv4Addr>,
    conns: BTreeMap<ConnId, BConn>,
    buffered: BTreeMap<ConnId, usize>,
    flows: BTreeSet<FlowId>,
    lookups: BTreeSet<QueryId>,
    last_conn: u64,
    last_flow: u64,
    last_query: u64,
    /// Destroyed during the current step.
    destroyed: Vec<ConnId>,
    pauses: u64,
    resumes: u64,
    udp_closes: u64,
}

impl Backend for RandomBackend {
    fn connect(&mut self, id: ConnId, _to: SocketAddrV4) {
        self.last_conn = self.last_conn.max(id.0);
        self.conns.insert(id, BConn::default());
    }

    fn write(&mut self, id: ConnId, data: &[u8]) {
        if self.conns.contains_key(&id) {
            *self.buffered.entry(id).or_default() += data.len();
        }
    }

    fn end(&mut self, _id: ConnId) {}

    fn destroy(&mut self, id: ConnId) {
        self.conns.remove(&id);
        self.buffered.remove(&id);
        self.destroyed.push(id);
    }

    fn pause(&mut self, id: ConnId) {
        self.pauses += 1;
        if let Some(c) = self.conns.get_mut(&id) {
            (c.paused, c.late) = (true, false);
        }
    }

    fn resume(&mut self, id: ConnId) {
        self.resumes += 1;
        if let Some(c) = self.conns.get_mut(&id) {
            (c.paused, c.late) = (false, false);
        }
    }

    fn buffered(&self, id: ConnId) -> usize {
        self.buffered.get(&id).copied().unwrap_or(0)
    }

    fn has_udp(&self) -> bool {
        self.udp
    }

    fn udp_open(&mut self, id: FlowId, _to: SocketAddrV4) {
        self.last_flow = self.last_flow.max(id.0);
        self.flows.insert(id);
    }

    fn udp_send(&mut self, _id: FlowId, _data: &[u8]) {}

    fn udp_close(&mut self, id: FlowId) {
        self.udp_closes += 1;
        self.flows.remove(&id);
    }

    fn lookup(&mut self, id: QueryId, _name: &str) {
        self.last_query = self.last_query.max(id.0);
        self.lookups.insert(id);
    }

    fn is_name_address(&self, a: Ipv4Addr) -> bool {
        self.names.contains(&a)
    }

    /// The stack never asks it by name.
    fn fail_connect(&mut self, _id: ConnId, _err: NetError) {}

    fn close_all(&mut self) {}
}

impl TestBackend for RandomBackend {
    fn take_events(&mut self) -> Vec<Event> {
        Vec::new()
    }
}

/// The guest's side of a connection it opened: (guest port, remote, remote port).
type Key = (u16, Ipv4Addr, u16);

struct GConn {
    isn: u32,
    /// The guest's next new sequence number.
    snd: u32,
    /// The stack's last ACK: where it wants the guest's data from.
    acked: u32,
    /// The next sequence number from the stack, once its SYN-ACK came.
    rcv: Option<u32>,
    /// The end of the furthest data or FIN taken: a segment before it is a resend.
    top: Option<u32>,
}

#[derive(Default)]
struct Stats {
    arp: u64,
    dhcp: u64,
    dns: u64,
    icmp: u64,
    udp: u64,
    syn: u64,
    segment: u64,
    stray: u64,
    random: u64,
    truncated: u64,
    extended: u64,
    fields: u64,
    events: u64,
    data: u64,
    floods: u64,
    takes: u64,
    /// Takes after the stack held TCP back for room.
    held: u64,
    advances: u64,
    breaks: u64,
    /// The guest's answers to the SYN-ACKs and data it takes.
    acks: u64,
    /// Connections that sent the guest data: only an established one does.
    established: u64,
    /// Data or FIN the guest took again: only the retransmit timer goes back.
    resends: u64,
    retry_resets: u64,
    connect_timeouts: u64,
    /// Flows the backend was told to close while time went on: idle expiry.
    udp_expiries: u64,
    max_tcp: usize,
    max_udp: usize,
    max_lookups: usize,
    max_queued: usize,
}

impl fmt::Display for Stats {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "frames arp {} dhcp {} dns {} icmp {} udp {} syn {} segment {} stray {} random {}; \
             mutated truncated {} extended {} fields {}; events {}; data {}; floods {}; \
             takes {} (held {}); advances {}; breaks {}; acks {}; established {}; resends {}; \
             retry resets {}; connect timeouts {}; udp expiries {}; max tcp {} udp {} lookups {} \
             queued {}",
            self.arp,
            self.dhcp,
            self.dns,
            self.icmp,
            self.udp,
            self.syn,
            self.segment,
            self.stray,
            self.random,
            self.truncated,
            self.extended,
            self.fields,
            self.events,
            self.data,
            self.floods,
            self.takes,
            self.held,
            self.advances,
            self.breaks,
            self.acks,
            self.established,
            self.resends,
            self.retry_resets,
            self.connect_timeouts,
            self.udp_expiries,
            self.max_tcp,
            self.max_udp,
            self.max_lookups,
            self.max_queued,
        )
    }
}

struct Fuzz {
    rng: Rng,
    h: Harness<RandomBackend>,
    run: String,
    step: usize,
    guest: BTreeMap<Key, GConn>,
    /// The guest connection that last got data: the guest answers it more than the others.
    busy: Option<Key>,
    /// Connections whose SYN-ACK or data the guest took since its last answer.
    answers: BTreeSet<Key>,
    /// The key of the SYN being sent, and the connection each such SYN opened.
    last_syn: Option<Key>,
    ids: BTreeMap<ConnId, Key>,
    /// The connection most `Data` goes to, so that some reach the pause.
    hot: Option<ConnId>,
    /// The largest `Data` event so far.
    largest: usize,
    /// Phases of a few hundred steps: the guest takes no frames, the backend answers little.
    asleep: bool,
    slow: bool,
    stats: Stats,
}

impl Fuzz {
    fn new(seed: u64, run: String, policy: Policy) -> Fuzz {
        let mut rng = Rng::new(seed);
        let be = RandomBackend {
            names: if rng.one_in(2) {
                vec![Ipv4Addr::new(10, 9, 9, 9), Ipv4Addr::new(198, 18, 0, 1)]
            } else {
                Vec::new()
            },
            ..RandomBackend::default()
        };
        let cfg = StackConfig {
            mac: DEFAULT_MAC,
            mtu: rng.one_in(2).then(|| rng.u16()),
            policy,
            seed,
        };
        Fuzz {
            rng,
            h: Harness::with_config(be, cfg),
            run,
            step: 0,
            guest: BTreeMap::new(),
            busy: None,
            answers: BTreeSet::new(),
            last_syn: None,
            ids: BTreeMap::new(),
            hot: None,
            largest: 0,
            asleep: false,
            slow: false,
            stats: Stats::default(),
        }
    }

    fn run(&mut self, steps: usize) {
        for i in 0..steps {
            self.step = i;
            if i % 400 == 0 {
                self.asleep = self.rng.one_in(3);
                self.slow = self.rng.one_in(3);
                self.h.be.udp = !self.rng.one_in(8);
                let be = &self.h.be;
                self.ids.retain(|id, _| be.conns.contains_key(id));
            }
            let broke = self.one_step();
            self.check(broke);
        }
        let s = &self.h.stack.stats();
        eprintln!(
            "{}: {}; tcp opened {} udp opened {} malformed {} dropped {} pauses {} resumes {}",
            self.run,
            self.stats,
            s.tcp_opened,
            s.udp_opened,
            s.malformed,
            self.h.out.dropped,
            self.h.be.pauses,
            self.h.be.resumes
        );
        // Floors: the deep paths were reached, not only the caps.
        let (st, be) = (&self.stats, &self.h.be);
        for (what, n) in [
            ("connections established", st.established),
            ("pauses", be.pauses),
            ("resumes", be.resumes),
            ("retransmits", st.resends),
            ("retry-limit resets", st.retry_resets),
            ("connect timeouts", st.connect_timeouts),
            ("udp flow expiries", st.udp_expiries),
        ] {
            assert!(n > 0, "{}: no {what}", self.run);
        }
    }

    /// One random step; the id of a connection whose pause it broke on purpose.
    fn one_step(&mut self) -> Option<ConnId> {
        self.h.be.destroyed.clear();
        match self.rng.below(1000) {
            0..400 => {
                let f = self.valid_frame();
                let f = self.mutate(f);
                self.send_frame(&f);
            }
            400..440 => {
                let f = self.random_frame();
                self.h.send(&f);
            }
            440..450 => self.burst(),
            450 => self.flood(),
            451..461 => return self.data_burst(),
            461..780 if !self.slow || self.rng.one_in(4) => return self.backend_event(),
            461..780 => {}
            780..940 if !self.asleep => self.take(),
            780..940 => {}
            _ => self.advance(),
        }
        None
    }

    // --- The guest's frames -------------------------------------------------------

    fn valid_frame(&mut self) -> Vec<u8> {
        self.last_syn = None;
        match self.rng.below(100) {
            0..40 => self.segment(),
            40..52 => self.syn(),
            52..64 => self.udp(),
            64..76 => self.dns(),
            76..84 => self.icmp(),
            84..90 => self.arp(),
            90..96 => self.dhcp(),
            _ => self.stray(),
        }
    }

    /// A guest frame; a SYN that opened a connection is remembered with its id.
    fn send_frame(&mut self, f: &[u8]) {
        let before = self.h.be.last_conn;
        self.h.send(f);
        if let Some(key) = self.last_syn.take()
            && self.h.be.last_conn == before + 1
        {
            self.ids.insert(ConnId(self.h.be.last_conn), key);
        }
    }

    /// Many frames of one kind at once, to reach the caps.
    fn burst(&mut self) {
        let kind = self.rng.below(3);
        for _ in 0..self.rng.range(50, 300) {
            self.last_syn = None;
            let f = match kind {
                0 => self.syn(),
                1 => self.dns(),
                _ => self.udp(),
            };
            self.send_frame(&f);
        }
    }

    /// The guest pings with large packets and stops reading: the receive queue fills to its cap.
    fn flood(&mut self) {
        self.stats.floods += 1;
        self.asleep = true;
        let data = vec![0x5a; 65_000];
        for _ in 0..300 {
            if !self.h.out.fits(34 + 8 + data.len()) {
                break;
            }
            self.h.send(&echo_request(GATEWAY, 1, 1, &data));
        }
    }

    /// A SYN with options, now and then on a key in use (a new connection replaces it).
    fn syn(&mut self) -> Vec<u8> {
        self.stats.syn += 1;
        let reuse = self.rng.one_in(10) && !self.guest.is_empty();
        let key = if reuse {
            let i = self.rng.below(self.guest.len());
            *self.guest.keys().nth(i).unwrap_or(&(1, GATEWAY, 1))
        } else {
            (
                40000 + self.rng.below(600) as u16,
                self.rng.addr(),
                self.rng.port(),
            )
        };
        let isn = self.rng.u32();
        let opts = self.tcp_opts();
        let mut flags = SYN;
        if self.rng.one_in(20) {
            flags |= self.rng.pick(&[FIN, PSH, RST, 64, 128]);
        }
        let data = if self.rng.one_in(20) {
            let n = self.rng.len(1460);
            self.rng.bytes(n)
        } else {
            Vec::new()
        };
        let ack = if self.rng.one_in(4) {
            self.rng.u32()
        } else {
            0
        };
        if self.guest.len() >= 1500 {
            self.guest.pop_first();
        }
        let next = isn.wrapping_add(1);
        self.last_syn = Some(key);
        self.guest.insert(
            key,
            GConn {
                isn,
                snd: next,
                acked: next,
                rcv: None,
                top: None,
            },
        );
        tcp(key.0, key.1, key.2, isn, ack, flags, &data, &opts)
    }

    /// A segment of a connection the guest opened, mostly with the sequence numbers it learned.
    fn segment(&mut self) -> Vec<u8> {
        if self.guest.is_empty() {
            return self.syn();
        }
        self.stats.segment += 1;
        let busy = self.busy.filter(|k| self.guest.contains_key(k));
        let key = match busy {
            Some(k) if self.rng.one_in(2) => k,
            _ => {
                let i = self.rng.below(self.guest.len());
                let Some(&k) = self.guest.keys().nth(i) else {
                    return Vec::new();
                };
                k
            }
        };
        let opts = if self.rng.one_in(4) {
            self.tcp_opts()
        } else {
            Vec::new()
        };
        let len = match self.rng.below(10) {
            0..=4 => 0,
            5..=7 => self.rng.range(1, 1460),
            8 => self.rng.range(1461, 65000),
            _ => 65495 - opts.len(),
        };
        let payload = self.rng.bytes(len);
        let mut flags = ACK;
        if self.rng.one_in(3) {
            flags |= PSH;
        }
        if self.rng.one_in(30) {
            flags |= FIN;
        }
        if self.rng.one_in(80) {
            flags |= RST;
        }
        if self.rng.one_in(40) {
            flags &= !ACK;
        }
        let rng = &mut self.rng;
        let Some(g) = self.guest.get_mut(&key) else {
            return Vec::new();
        };
        let mut seq = match rng.below(10) {
            0..=6 => g.snd,
            7..=8 => g.acked,
            _ => g
                .snd
                .wrapping_add(rng.u32() % 200_000)
                .wrapping_sub(100_000),
        };
        if rng.one_in(60) {
            // The SYN again.
            (seq, flags) = (g.isn, SYN);
        }
        let ack = match (g.rcv, rng.below(10)) {
            (Some(r), 0..=7) => r,
            (Some(r), 8) => r.wrapping_sub(rng.below(3000) as u32),
            _ => rng.u32(),
        };
        let win = match rng.below(8) {
            0..=4 => 65535,
            5 => 0,
            _ => rng.u16(),
        };
        if seq == g.snd && flags & SYN == 0 {
            g.snd = g.snd.wrapping_add(len as u32 + u32::from(flags & FIN));
        }
        tcp_win(key.0, key.1, key.2, seq, ack, flags, &payload, &opts, win)
    }

    /// A segment of no connection.
    fn stray(&mut self) -> Vec<u8> {
        self.stats.stray += 1;
        let opts = self.tcp_opts();
        let r = &mut self.rng;
        let n = r.len(2000);
        let data = r.bytes(n);
        let (sport, dst, dport) = (r.u16(), r.addr(), r.port());
        let (seq, ack, flags) = (r.u32(), r.u32(), r.byte());
        tcp(sport, dst, dport, seq, ack, flags, &data, &opts)
    }

    /// Up to 40 option bytes, padded to a word: known kinds with odd values, and odd lengths.
    fn tcp_opts(&mut self) -> Vec<u8> {
        let r = &mut self.rng;
        let mut o = Vec::new();
        for _ in 0..r.below(6) {
            match r.below(8) {
                0 => o.push(1),
                1 => {
                    let m: u16 = r.pick(&[0, 1, 47, 48, 536, 1460, 9000, 65495, 65535]);
                    o.extend_from_slice(&[2, 4]);
                    o.extend_from_slice(&m.to_be_bytes());
                }
                2 => o.extend_from_slice(&[3, 3, r.pick(&[0, 4, 7, 14, 15, 255])]),
                3 => o.extend_from_slice(&[4, 2]),
                4 => {
                    o.extend_from_slice(&[8, 10]);
                    o.extend(r.bytes(8));
                }
                5 => o.push(0),
                6 => {
                    let n = r.below(8);
                    o.extend_from_slice(&[r.byte(), n as u8]);
                    o.extend(r.bytes(n.saturating_sub(2)));
                }
                _ => o.extend_from_slice(&[r.pick(&[2, 3, 5, 30]), r.pick(&[0, 1, 2, 3])]),
            }
        }
        o.truncate(40);
        while o.len() % 4 != 0 {
            o.push(1);
        }
        o
    }

    /// To many remotes and ports, so flows reach their cap.
    fn udp(&mut self) -> Vec<u8> {
        self.stats.udp += 1;
        let r = &mut self.rng;
        let n = r.len(65507);
        let payload = r.bytes(n);
        let dst = r.addr();
        let dport = r.port();
        let sport = 1000 + r.below(50) as u16;
        if r.one_in(10) {
            let src = r.addr();
            udp_from(src, sport, dst, dport, &payload)
        } else {
            udp(sport, dst, dport, &payload)
        }
    }

    /// A query with names past the limits, compressed, with NUL and control bytes, of any type.
    fn dns(&mut self) -> Vec<u8> {
        self.stats.dns += 1;
        let r = &mut self.rng;
        let mut q = vec![r.byte(), r.byte()];
        if r.one_in(10) {
            q.extend_from_slice(&[r.byte(), r.byte()]);
        } else {
            q.extend_from_slice(&[1, 0]);
        }
        if r.one_in(10) {
            q.extend_from_slice(&[r.byte(), r.byte()]);
        } else {
            q.extend_from_slice(&[0, 1]);
        }
        q.extend_from_slice(&[0; 6]);
        match r.below(10) {
            0 => {}
            1 => {
                for _ in 0..r.range(4, 6) {
                    let n = r.range(55, 63);
                    q.push(n as u8);
                    q.extend(std::iter::repeat_n(b'x', n));
                }
            }
            2 => {
                q.push(64);
                q.extend_from_slice(&[b'y'; 64]);
            }
            3 => q.extend_from_slice(&[0xc0, 12]),
            4 => {
                let n = r.range(1, 63);
                q.push(n as u8);
                q.extend(r.bytes(n));
            }
            _ => {
                for _ in 0..r.range(1, 5) {
                    let n = r.range(1, 20);
                    q.push(n as u8);
                    for _ in 0..n {
                        q.push(b'a' + r.below(26) as u8);
                    }
                }
            }
        }
        q.push(0);
        let qtype: u16 = match r.below(10) {
            0..=6 => 1,
            7 => 28,
            _ => r.u16(),
        };
        q.extend_from_slice(&qtype.to_be_bytes());
        let qclass: u16 = if r.one_in(10) { r.u16() } else { 1 };
        q.extend_from_slice(&qclass.to_be_bytes());
        if r.one_in(10) {
            let n = r.len(300);
            q.extend(r.bytes(n));
        }
        let server = if r.one_in(8) { GATEWAY } else { DNS };
        udp(r.range(1024, 1100) as u16, server, 53, &q)
    }

    fn icmp(&mut self) -> Vec<u8> {
        self.stats.icmp += 1;
        let r = &mut self.rng;
        let n = r.len(65507 - 8);
        let data = r.bytes(n);
        let mut f = echo_request(r.addr(), r.u16(), r.u16(), &data);
        if r.one_in(6) {
            f[34] = r.byte();
        }
        f
    }

    fn arp(&mut self) -> Vec<u8> {
        self.stats.arp += 1;
        let r = &mut self.rng;
        let tip = match r.below(4) {
            0 => GATEWAY,
            1 => GUEST,
            2 => Ipv4Addr::new(10, 0, 2, r.byte()),
            _ => r.addr(),
        };
        let mut f = arp_request(tip);
        if r.one_in(8) {
            f[21] = 2;
        }
        if r.one_in(8) {
            f[28..32].copy_from_slice(&tip.octets());
        }
        f
    }

    fn dhcp(&mut self) -> Vec<u8> {
        self.stats.dhcp += 1;
        let r = &mut self.rng;
        let mut o = Vec::new();
        for _ in 0..r.below(6) {
            match r.below(5) {
                0 => o.extend_from_slice(&[53, 1, r.pick(&[1, 3, 8, 2, 5, 0, 255])]),
                1 => o.push(0),
                2 => {
                    let n = r.below(20);
                    o.extend_from_slice(&[r.byte(), if r.one_in(4) { r.byte() } else { n as u8 }]);
                    o.extend(r.bytes(n));
                }
                3 => o.push(255),
                _ => o.push(53),
            }
        }
        dhcp_with(&o)
    }

    /// Wholly random bytes, 0 to 70,000 of them, now and then typed IPv4 or ARP.
    fn random_frame(&mut self) -> Vec<u8> {
        self.stats.random += 1;
        let r = &mut self.rng;
        let n = match r.below(10) {
            0..=4 => r.below(100),
            5..=7 => r.below(1600),
            _ => r.below(70_001),
        };
        let mut f = r.bytes(n);
        if n >= 15 && r.one_in(2) {
            let ty: u16 = r.pick(&[0x0800, 0x0806]);
            f[12..14].copy_from_slice(&ty.to_be_bytes());
            if ty == 0x0800 && r.one_in(2) {
                f[14] = 0x40 | (f[14] & 15);
            }
        }
        f
    }

    /// A valid frame as built, truncated, extended past 14 + 65535, or with random bytes over its
    /// length, offset, flag and option fields.
    fn mutate(&mut self, mut f: Vec<u8>) -> Vec<u8> {
        // Ethertype, IP version and length, total length, fragment, protocol, then the L4
        // header: ports, UDP length, TCP sequence, ACK, data offset, flags, window, options.
        const FIELDS: [usize; 30] = [
            12, 13, 14, 16, 17, 20, 21, 23, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 46,
            47, 47, 48, 54, 55, 56, 57, 58,
        ];
        let r = &mut self.rng;
        match r.below(100) {
            0..60 => {}
            60..72 => {
                self.stats.truncated += 1;
                f.truncate(r.below(f.len() + 1));
            }
            72..77 => {
                self.stats.extended += 1;
                let n = r.range(MAX_FRAME + 1, 70_000);
                let more = r.bytes(n.saturating_sub(f.len()));
                f.extend(more);
                if r.one_in(2) {
                    // A total length of 0 makes the stack read to the frame's end.
                    f[16..18].fill(0);
                }
            }
            _ => {
                self.stats.fields += 1;
                for _ in 0..r.range(1, 3) {
                    let at = if r.one_in(3) {
                        r.below(f.len().max(1))
                    } else {
                        r.pick(&FIELDS)
                    };
                    let v = if r.one_in(2) {
                        r.byte()
                    } else {
                        r.pick(&[0, 1, 0x0f, 0x45, 0x80, 0xf0, 0xff])
                    };
                    if let Some(b) = f.get_mut(at) {
                        *b = v;
                    }
                }
            }
        }
        f
    }

    // --- The guest takes frames ---------------------------------------------------

    /// The guest takes all its frames or the first few, learns the stack's sequence numbers from
    /// them, and the loop calls `on_room` as it would.
    fn take(&mut self) {
        self.stats.takes += 1;
        let n = self.h.out.frames().len();
        let k = if self.rng.one_in(3) {
            self.rng.below(n + 1)
        } else {
            n
        };
        let taken = self.h.out.take_front(k);
        for f in &taken {
            self.learn(&parse(f));
        }
        // The guest's own TCP answers what it took, most of the time.
        for key in std::mem::take(&mut self.answers) {
            let Some(g) = self.guest.get(&key) else {
                continue;
            };
            if let Some(rcv) = g.rcv
                && !self.rng.one_in(8)
            {
                self.stats.acks += 1;
                let f = tcp(key.0, key.1, key.2, g.snd, rcv, ACK, &[], &[]);
                self.h.send(&f);
            }
        }
        let wanted = std::mem::take(&mut self.h.out.wants_room);
        self.stats.held += u64::from(wanted);
        if (wanted && k > 0 && !self.rng.one_in(8)) || self.rng.one_in(8) {
            self.h.room();
        }
    }

    fn learn(&mut self, p: &Parsed) {
        if p.proto != Some(6) || p.dst != Some(GUEST) {
            return;
        }
        let (Some(gport), Some(src), Some(sport)) = (p.dport, p.src, p.sport) else {
            return;
        };
        let (Some(flags), Some(seq), Some(ack)) = (p.flags, p.seq, p.ack) else {
            return;
        };
        let key = (gport, src, sport);
        if flags & RST != 0 {
            self.guest.remove(&key);
            return;
        }
        let Some(g) = self.guest.get_mut(&key) else {
            return;
        };
        if flags & ACK != 0 {
            g.acked = ack;
        }
        if flags & SYN != 0 {
            g.rcv = Some(seq.wrapping_add(1));
            self.answers.insert(key);
            return;
        }
        // In order only, as a guest that drops what is out of order.
        let end = seq.wrapping_add(p.payload.len() as u32 + u32::from(flags & FIN));
        if end != seq {
            self.answers.insert(key);
            match g.top {
                None => self.stats.established += 1,
                Some(t) if (seq.wrapping_sub(t) as i32) < 0 => self.stats.resends += 1,
                _ => {}
            }
            if g.top.is_none_or(|t| end.wrapping_sub(t) as i32 > 0) {
                g.top = Some(end);
            }
        }
        if !p.payload.is_empty() {
            self.busy = Some(key);
        }
        if let Some(r) = g.rcv
            && seq.wrapping_sub(r) as i32 <= 0
            && end.wrapping_sub(r) as i32 > 0
        {
            g.rcv = Some(end);
        }
    }

    /// Time goes on, up to 70 s, or to the stack's next deadline.
    fn advance(&mut self) {
        self.stats.advances += 1;
        let r = &mut self.rng;
        let d = match (r.below(4), self.h.stack.next_deadline()) {
            (0, Some(at)) => at.saturating_duration_since(self.h.now),
            _ => Duration::from_millis(match r.below(20) {
                0..=12 => r.below(1000),
                13..=18 => r.below(10_000),
                _ => r.below(70_001),
            } as u64),
        };
        let closes = self.h.be.udp_closes;
        self.h.advance(d);
        self.stats.udp_expiries += self.h.be.udp_closes - closes;
    }

    // --- The backend's events -----------------------------------------------------

    /// A connection id: mostly one the backend holds that `want` accepts, else one the stack
    /// never made or has forgotten.
    fn conn_id(&mut self, want: impl Fn(&BConn) -> bool) -> ConnId {
        if !self.rng.one_in(6) {
            let ids: Vec<ConnId> = (self.h.be.conns.iter())
                .filter(|(_, c)| want(c))
                .map(|(&id, _)| id)
                .collect();
            if !ids.is_empty() {
                return self.rng.pick(&ids);
            }
        }
        ConnId(match self.rng.below(3) {
            0 => 0,
            1 => self.rng.next(),
            _ => self.rng.below(self.h.be.last_conn as usize + 10) as u64,
        })
    }

    fn flow_id(&mut self) -> FlowId {
        if !self.rng.one_in(6) && !self.h.be.flows.is_empty() {
            let i = self.rng.below(self.h.be.flows.len());
            if let Some(&id) = self.h.be.flows.iter().nth(i) {
                return id;
            }
        }
        FlowId(self.rng.below(self.h.be.last_flow as usize + 10) as u64)
    }

    fn query_id(&mut self) -> QueryId {
        if !self.rng.one_in(6) && !self.h.be.lookups.is_empty() {
            let i = self.rng.below(self.h.be.lookups.len());
            if let Some(&id) = self.h.be.lookups.iter().nth(i) {
                return id;
            }
        }
        QueryId(self.rng.below(self.h.be.last_query as usize + 10) as u64)
    }

    fn error(&mut self) -> Option<NetError> {
        match self.rng.below(3) {
            0 => None,
            1 => Some(NetError {
                refused: true,
                text: "Connection refused".into(),
            }),
            _ => Some(NetError {
                refused: false,
                text: self.rng.text(),
            }),
        }
    }

    /// A random event; the id of a connection whose pause it breaks on purpose.
    fn backend_event(&mut self) -> Option<ConnId> {
        self.stats.events += 1;
        let ev = match self.rng.below(100) {
            0..14 => {
                let id = self.conn_id(|c| !c.connected);
                if let Some(c) = self.h.be.conns.get_mut(&id) {
                    c.connected = true;
                }
                Event::Connected(id)
            }
            14..40 => return self.data(),
            40..46 => {
                let id = self.conn_id(|_| true);
                if let Some(c) = self.h.be.conns.get_mut(&id) {
                    c.ended = true;
                }
                Event::End(id)
            }
            46..56 => {
                let id = self.conn_id(|_| true);
                let r = &mut self.rng;
                let b = self.h.be.buffered.entry(id).or_default();
                *b = if r.one_in(10) {
                    r.below(2 * RCVBUF)
                } else {
                    r.below(*b + 1)
                };
                Event::Drained(id)
            }
            56..64 => {
                let id = self.conn_id(|_| true);
                let err = self.error();
                // The stack forgets a connection at the backend's Closed, except a clean close
                // of a connected one, which it ends with its FIN.
                let be = &mut self.h.be;
                match be.conns.get_mut(&id) {
                    Some(c) if c.connected && err.is_none() => c.ended = true,
                    Some(_) => {
                        be.conns.remove(&id);
                        be.buffered.remove(&id);
                    }
                    None => {}
                }
                Event::Closed(id, err)
            }
            64..76 => {
                let id = self.flow_id();
                let n = self.rng.len(70_000);
                let d = self.rng.bytes(n);
                Event::Datagram(id, d)
            }
            76..82 => {
                let id = self.flow_id();
                self.h.be.flows.remove(&id);
                Event::FlowClosed(id, self.error())
            }
            _ => {
                let id = self.query_id();
                self.h.be.lookups.remove(&id);
                let r = &mut self.rng;
                let res = match r.below(5) {
                    0 => Err(LookupError::NotFound),
                    1 => Err(LookupError::Failed(r.text())),
                    _ => {
                        let n = if r.one_in(20) {
                            r.below(5000)
                        } else {
                            r.below(5)
                        };
                        Ok((0..n).map(|_| r.addr()).collect())
                    }
                };
                Event::Lookup(id, res)
            }
        };
        self.h.event(ev);
        None
    }

    /// The hot connection, or a new one.
    fn hot_id(&mut self) -> ConnId {
        match self.hot.filter(|id| self.h.be.conns.contains_key(id)) {
            Some(id) if !self.rng.one_in(3) => id,
            _ => {
                // Mostly one whose SYN-ACK the guest took, so that its data can flow and resume.
                let (guest, ids) = (&self.guest, &self.ids);
                let ready: Vec<ConnId> = (self.h.be.conns.iter())
                    .filter(|&(id, c)| {
                        c.connected
                            && ids
                                .get(id)
                                .and_then(|k| guest.get(k))
                                .is_some_and(|g| g.rcv.is_some())
                    })
                    .map(|(&id, _)| id)
                    .collect();
                let id = if !ready.is_empty() && !self.rng.one_in(3) {
                    self.rng.pick(&ready)
                } else {
                    self.conn_id(|c| c.connected)
                };
                if self.h.be.conns.contains_key(&id) {
                    self.hot = Some(id);
                }
                id
            }
        }
    }

    fn data(&mut self) -> Option<ConnId> {
        let id = self.hot_id();
        self.data_to(id).flatten()
    }

    /// A fast server: `Data` to the hot connection until the pause contract stops it.
    fn data_burst(&mut self) -> Option<ConnId> {
        let id = self.hot_id();
        for _ in 0..self.rng.range(5, 40) {
            match self.data_to(id) {
                Some(None) => {}
                Some(broke) => return broke,
                None => break,
            }
        }
        None
    }

    /// `Data` to `id`, keeping the pause contract except on a few steps that break it on
    /// purpose: None when the contract holds it back, else the id it broke the pause of.
    fn data_to(&mut self, id: ConnId) -> Option<Option<ConnId>> {
        let r = &mut self.rng;
        let n = match r.below(10) {
            0 => 0,
            1..=4 => r.range(1, 1460),
            5..=8 => r.range(1461, 65536),
            _ => r.range(65537, 70_000),
        };
        let mut broke = None;
        if let Some(c) = self.h.be.conns.get_mut(&id) {
            if c.paused && c.late {
                if c.ended || self.stats.breaks >= MAX_BREAKS || !r.one_in(4) {
                    return None;
                }
                broke = Some(id);
                self.stats.breaks += 1;
            }
            c.late |= c.paused;
        }
        self.stats.data += 1;
        self.largest = self.largest.max(n);
        let d = r.bytes(n);
        self.h.event(Event::Data(id, d));
        Some(broke)
    }

    // --- The bounds -----------------------------------------------------------------

    fn check(&mut self, broke: Option<ConnId>) {
        let at = format!("{} step {}", self.run, self.step);
        let s = &self.h.stack;
        let p = &s.policy;
        if let Some(max) = p.max_tcp {
            assert!(s.tcp_count() <= max, "{at}: {} connections", s.tcp_count());
        }
        assert!(
            s.udp_count() <= p.max_udp_flows,
            "{at}: {} flows",
            s.udp_count()
        );
        assert!(s.lookup_count() <= MAX_LOOKUPS, "{at}: lookups");
        // The Data that crosses SNDBUF_HIGH, then the one late Data the pause contract allows.
        let per_conn = SNDBUF_HIGH + 2 * self.largest;
        let longest = s.conns.values().map(|c| c.sendq.len()).max().unwrap_or(0);
        assert!(
            longest <= per_conn,
            "{at}: {longest} queued on one connection"
        );
        let queued = s.queued_bytes();
        assert!(queued <= per_conn * s.tcp_count(), "{at}: {queued} queued");
        assert!(self.h.out.bytes() <= self.h.out.cap, "{at}: receive queue");

        // The maps behind the counts, and the backend's side, keep in step: nothing leaks.
        let timed = s.conns.values().filter(|c| c.timer.is_some()).count();
        assert_eq!(s.timers.len(), timed, "{at}: timers");
        assert_eq!(s.conn_keys.len(), s.conns.len(), "{at}: connection keys");
        assert_eq!(s.flow_keys.len(), s.flows.len(), "{at}: flow keys");
        assert_eq!(s.lru.len(), s.flows.len(), "{at}: flow lru");
        let be = &self.h.be;
        assert!(
            be.conns.keys().eq(s.conns.keys()),
            "{at}: connections the backend holds"
        );
        assert!(be.flows.iter().eq(s.flows.keys()), "{at}: flows");
        assert!(be.lookups.iter().eq(s.lookups.keys()), "{at}: lookups");

        // The pause contract: a reset exactly where it was broken.
        let lines = std::mem::take(&mut *self.h.log.lock().unwrap());
        let resets = (lines.iter())
            .filter(|l| l.ends_with("the backend ignored pause, resetting"))
            .count();
        for l in &lines {
            if l.ends_with(": guest unresponsive, resetting") {
                self.stats.retry_resets += 1;
            } else if l.starts_with("[net] tcp connect ") && l.ends_with(": timed out") {
                self.stats.connect_timeouts += 1;
            }
        }
        match broke {
            Some(id) => {
                assert_eq!(resets, 1, "{at}: the pause broken on {id:?}");
                assert!(be.destroyed.contains(&id), "{at}: {id:?} destroyed");
                assert!(!s.conns.contains_key(&id), "{at}: {id:?} forgotten");
            }
            None => assert_eq!(resets, 0, "{at}: a reset without a broken pause"),
        }
        // A pause the stack should have lifted: under SNDBUF_HIGH / 2 it resumes the backend.
        for (id, _) in be.conns.iter().filter(|(_, c)| c.paused) {
            let q = s.conns.get(id).map_or(0, |c| c.sendq.len());
            assert!(q >= SNDBUF_HIGH / 2, "{at}: {id:?} paused with {q} queued");
        }

        let st = &mut self.stats;
        st.max_tcp = st.max_tcp.max(s.tcp_count());
        st.max_udp = st.max_udp.max(s.udp_count());
        st.max_lookups = st.max_lookups.max(s.lookup_count());
        st.max_queued = st.max_queued.max(s.queued_bytes());
    }
}

#[test]
fn random_frames_never_panic_and_memory_stays_bounded() {
    let base: u64 = std::env::var("NET_FUZZ_SEED_BASE")
        .map(|s| s.parse().expect("NET_FUZZ_SEED_BASE is a number"))
        .unwrap_or(0);
    // An unoptimized build (CHECK) runs the first two seeds of the range: all eight take minutes.
    let (seeds, steps) = (if cfg!(debug_assertions) { 2 } else { 8 }, 25_000);
    let mut breaks = 0;
    for seed in base + 1..=base + seeds {
        for (name, policy) in [("closed", Policy::closed()), ("open", Policy::open())] {
            let run = format!("seed {seed} {name}");
            let stream = seed.wrapping_mul(2) + u64::from(name == "open");
            let mut z = Fuzz::new(stream, run, policy);
            z.run(steps);
            breaks += z.stats.breaks;
        }
    }
    assert!(breaks > 0, "no step broke the pause contract");
}
