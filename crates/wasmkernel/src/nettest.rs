// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Test helpers for the network stack (Node's test/net-helpers.ts): synthetic guest frames, a
//! parser that checks the stack's checksums, a fake backend and a harness that drives the stack;
//! and harnesses for a loop backend alone and for a whole network loop.

use std::collections::BTreeMap;
use std::io;
use std::net::{Ipv4Addr, SocketAddrV4, UdpSocket};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use mio::{Events, Poll, Registry};

use crate::console::Control;
use crate::disk::Log;
use crate::net::{Net, NetBackendKind, NetShared};
use crate::netloop::{EventSink, Loop, LoopBackend, WAKE, make_backend};
use crate::netpolicy::Policy;
use crate::netstack::{
    Backend, ConnId, DEFAULT_MAC, Event, FlowId, GATEWAY_MAC, GUEST, NetError, NetStack, Output,
    QueryId, StackConfig,
};

pub(crate) const GUEST_MAC: [u8; 6] = DEFAULT_MAC;

/// The internet checksum of `b` on top of the partial sum `s`; 0 over a correct one.
fn csum(b: &[u8], mut s: u64) -> u16 {
    for c in b.chunks(2) {
        s += u64::from(u16::from_be_bytes([c[0], c.get(1).copied().unwrap_or(0)]));
    }
    while s > 0xffff {
        s = (s & 0xffff) + (s >> 16);
    }
    !(s as u16)
}

fn pseudo(src: Ipv4Addr, dst: Ipv4Addr, proto: u8, len: usize) -> u64 {
    let (s, d) = (u32::from(src), u32::from(dst));
    u64::from(s >> 16)
        + u64::from(s & 0xffff)
        + u64::from(d >> 16)
        + u64::from(d & 0xffff)
        + u64::from(proto)
        + len as u64
}

fn be16(b: &[u8], i: usize) -> u16 {
    u16::from_be_bytes([b[i], b[i + 1]])
}

fn be32(b: &[u8], i: usize) -> u32 {
    u32::from_be_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]])
}

pub(crate) fn eth(ty: u16, body: &[u8], dst: [u8; 6]) -> Vec<u8> {
    let mut f = Vec::with_capacity(14 + body.len());
    f.extend_from_slice(&dst);
    f.extend_from_slice(&GUEST_MAC);
    f.extend_from_slice(&ty.to_be_bytes());
    f.extend_from_slice(body);
    f
}

/// To the gateway's MAC; the IP checksum is filled, the L4 bytes go as given.
pub(crate) fn ipv4(proto: u8, src: Ipv4Addr, dst: Ipv4Addr, l4: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + l4.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = proto;
    p[12..16].copy_from_slice(&src.octets());
    p[16..20].copy_from_slice(&dst.octets());
    let c = csum(&p, 0);
    p[10..12].copy_from_slice(&c.to_be_bytes());
    p.extend_from_slice(l4);
    eth(0x0800, &p, GATEWAY_MAC)
}

/// UDP checksum 0 (none).
pub(crate) fn udp_from(
    src: Ipv4Addr,
    sport: u16,
    dst: Ipv4Addr,
    dport: u16,
    payload: &[u8],
) -> Vec<u8> {
    let mut u = Vec::with_capacity(8 + payload.len());
    u.extend_from_slice(&sport.to_be_bytes());
    u.extend_from_slice(&dport.to_be_bytes());
    u.extend_from_slice(&((8 + payload.len()) as u16).to_be_bytes());
    u.extend_from_slice(&[0, 0]);
    u.extend_from_slice(payload);
    ipv4(17, src, dst, &u)
}

pub(crate) fn udp(sport: u16, dst: Ipv4Addr, dport: u16, payload: &[u8]) -> Vec<u8> {
    udp_from(GUEST, sport, dst, dport, payload)
}

/// From the guest, window 65535, checksum 0.
#[allow(clippy::too_many_arguments)] // Node's argument order
pub(crate) fn tcp(
    sport: u16,
    dst: Ipv4Addr,
    dport: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    payload: &[u8],
    opts: &[u8],
) -> Vec<u8> {
    tcp_win(sport, dst, dport, seq, ack, flags, payload, opts, 65535)
}

#[allow(clippy::too_many_arguments)] // Node's argument order
pub(crate) fn tcp_win(
    sport: u16,
    dst: Ipv4Addr,
    dport: u16,
    seq: u32,
    ack: u32,
    flags: u8,
    payload: &[u8],
    opts: &[u8],
    win: u16,
) -> Vec<u8> {
    let hl = 20 + opts.len();
    let mut t = vec![0u8; hl];
    t[0..2].copy_from_slice(&sport.to_be_bytes());
    t[2..4].copy_from_slice(&dport.to_be_bytes());
    t[4..8].copy_from_slice(&seq.to_be_bytes());
    t[8..12].copy_from_slice(&ack.to_be_bytes());
    t[12] = ((hl / 4) << 4) as u8;
    t[13] = flags;
    t[14..16].copy_from_slice(&win.to_be_bytes());
    t[20..].copy_from_slice(opts);
    t.extend_from_slice(payload);
    ipv4(6, GUEST, dst, &t)
}

/// ICMP echo request from the guest, checksum filled.
pub(crate) fn echo_request(dst: Ipv4Addr, id: u16, seq: u16, data: &[u8]) -> Vec<u8> {
    let mut m = vec![8, 0, 0, 0];
    m.extend_from_slice(&id.to_be_bytes());
    m.extend_from_slice(&seq.to_be_bytes());
    m.extend_from_slice(data);
    let c = csum(&m, 0);
    m[2..4].copy_from_slice(&c.to_be_bytes());
    ipv4(1, GUEST, dst, &m)
}

/// The guest asks who has `tip`, to the broadcast MAC.
pub(crate) fn arp_request(tip: Ipv4Addr) -> Vec<u8> {
    let mut a = vec![0, 1, 0x08, 0x00, 6, 4, 0, 1];
    a.extend_from_slice(&GUEST_MAC);
    a.extend_from_slice(&GUEST.octets());
    a.extend_from_slice(&[0; 6]);
    a.extend_from_slice(&tip.octets());
    eth(0x0806, &a, [0xff; 6])
}

/// A DHCP message of `msg_type` (option 53), from 0.0.0.0:68 to 255.255.255.255:67.
pub(crate) fn dhcp(msg_type: u8) -> Vec<u8> {
    dhcp_with(&[53, 1, msg_type, 255])
}

/// A DHCP request (xid 1.2.3.4, chaddr the guest's MAC) with these option bytes.
pub(crate) fn dhcp_with(opts: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 240];
    p[0] = 1;
    p[1] = 1;
    p[2] = 6;
    p[4..8].copy_from_slice(&[1, 2, 3, 4]);
    p[28..34].copy_from_slice(&GUEST_MAC);
    p[236..240].copy_from_slice(&0x6382_5363u32.to_be_bytes());
    p.extend_from_slice(opts);
    udp_from(Ipv4Addr::UNSPECIFIED, 68, Ipv4Addr::BROADCAST, 67, &p)
}

/// A DNS query (RD set) for one question of class IN.
pub(crate) fn dns_query(name: &str, qtype: u16, id: u16) -> Vec<u8> {
    let mut q = id.to_be_bytes().to_vec();
    q.extend_from_slice(&[1, 0, 0, 1, 0, 0, 0, 0, 0, 0]);
    for l in name.split('.') {
        q.push(l.len() as u8);
        q.extend_from_slice(l.as_bytes());
    }
    q.push(0);
    q.extend_from_slice(&qtype.to_be_bytes());
    q.extend_from_slice(&[0, 1]);
    q
}

/// A frame from the stack, its fields read out.
#[derive(Debug)]
pub(crate) struct Parsed {
    pub ty: u16,
    pub f: Vec<u8>,
    pub proto: Option<u8>,
    pub src: Option<Ipv4Addr>,
    pub dst: Option<Ipv4Addr>,
    pub sport: Option<u16>,
    pub dport: Option<u16>,
    pub seq: Option<u32>,
    pub ack: Option<u32>,
    pub flags: Option<u8>,
    pub win: Option<u16>,
    pub icmp_type: Option<u8>,
    pub payload: Vec<u8>,
}

/// Asserts the IP, TCP, UDP (when not 0) and ICMP checksums, as net-helpers.ts.
pub(crate) fn parse(f: &[u8]) -> Parsed {
    let mut r = Parsed {
        ty: be16(f, 12),
        f: f.to_vec(),
        proto: None,
        src: None,
        dst: None,
        sport: None,
        dport: None,
        seq: None,
        ack: None,
        flags: None,
        win: None,
        icmp_type: None,
        payload: Vec::new(),
    };
    if r.ty != 0x0800 {
        return r;
    }
    let proto = f[23];
    let src = Ipv4Addr::from(be32(f, 26));
    let dst = Ipv4Addr::from(be32(f, 30));
    (r.proto, r.src, r.dst) = (Some(proto), Some(src), Some(dst));
    assert_eq!(csum(&f[14..34], 0), 0, "ip checksum");
    let l4 = 34;
    let len = usize::from(be16(f, 16)) - 20;
    let seg = &f[l4..l4 + len];
    match proto {
        6 => {
            assert_eq!(csum(seg, pseudo(src, dst, 6, len)), 0, "tcp checksum");
            r.sport = Some(be16(f, l4));
            r.dport = Some(be16(f, l4 + 2));
            r.seq = Some(be32(f, l4 + 4));
            r.ack = Some(be32(f, l4 + 8));
            r.flags = Some(f[l4 + 13]);
            r.win = Some(be16(f, l4 + 14));
            r.payload = f[l4 + usize::from(f[l4 + 12] >> 4) * 4..l4 + len].to_vec();
        }
        17 => {
            if be16(f, l4 + 6) != 0 {
                assert_eq!(csum(seg, pseudo(src, dst, 17, len)), 0, "udp checksum");
            }
            r.sport = Some(be16(f, l4));
            r.dport = Some(be16(f, l4 + 2));
            r.payload = f[l4 + 8..l4 + usize::from(be16(f, l4 + 4))].to_vec();
        }
        1 => {
            r.icmp_type = Some(f[l4]);
            assert_eq!(csum(seg, 0), 0, "icmp checksum");
        }
        _ => {}
    }
    r
}

/// An `Output` that keeps the frames, up to `cap` bytes; the guest takes them from the front.
pub(crate) struct VecOutput {
    frames: Vec<Vec<u8>>,
    /// The frames' bytes, kept as they come and go: `fits` runs once per segment.
    bytes: usize,
    pub cap: usize,
    pub dropped: u64,
    pub wants_room: bool,
}

impl VecOutput {
    pub(crate) fn new(cap: usize) -> VecOutput {
        VecOutput {
            frames: Vec::new(),
            bytes: 0,
            cap,
            dropped: 0,
            wants_room: false,
        }
    }

    pub(crate) fn bytes(&self) -> usize {
        self.bytes
    }

    pub(crate) fn frames(&self) -> &[Vec<u8>] {
        &self.frames
    }

    /// The first `n` frames (all of them if fewer), as the guest takes them.
    pub(crate) fn take_front(&mut self, n: usize) -> Vec<Vec<u8>> {
        let taken: Vec<Vec<u8>> = self.frames.drain(..n.min(self.frames.len())).collect();
        self.bytes -= taken.iter().map(Vec::len).sum::<usize>();
        taken
    }
}

impl Output for VecOutput {
    fn push(&mut self, frame: Vec<u8>) -> bool {
        if !self.fits(frame.len()) {
            self.dropped += 1;
            return false;
        }
        self.bytes += frame.len();
        self.frames.push(frame);
        true
    }

    fn fits(&self, len: usize) -> bool {
        self.bytes() + len <= self.cap
    }

    fn want_room(&mut self) {
        self.wants_room = true;
    }
}

/// A backend whose events the test queues; the harness hands them to the stack.
pub(crate) trait TestBackend: Backend {
    fn take_events(&mut self) -> Vec<Event>;
}

/// Records every call; `events` is what the test queues for the stack.
#[derive(Default)]
pub(crate) struct FakeBackend {
    pub connects: Vec<(ConnId, SocketAddrV4)>,
    pub written: BTreeMap<ConnId, Vec<u8>>,
    pub ended: Vec<ConnId>,
    pub destroyed: Vec<ConnId>,
    pub paused: Vec<ConnId>,
    pub resumed: Vec<ConnId>,
    pub buffered: BTreeMap<ConnId, usize>,
    pub udp: bool,
    pub flows: Vec<(FlowId, SocketAddrV4)>,
    pub sent: BTreeMap<FlowId, Vec<Vec<u8>>>,
    pub flows_closed: Vec<FlowId>,
    pub lookups: Vec<(QueryId, String)>,
    pub names: Vec<Ipv4Addr>,
    /// Names its `answers_name` claims.
    pub answers: Vec<String>,
    pub events: Vec<Event>,
}

impl Backend for FakeBackend {
    fn connect(&mut self, id: ConnId, to: SocketAddrV4) {
        self.connects.push((id, to));
    }

    fn write(&mut self, id: ConnId, data: &[u8]) {
        self.written.entry(id).or_default().extend_from_slice(data);
    }

    fn end(&mut self, id: ConnId) {
        self.ended.push(id);
    }

    fn destroy(&mut self, id: ConnId) {
        self.destroyed.push(id);
    }

    fn pause(&mut self, id: ConnId) {
        self.paused.push(id);
    }

    fn resume(&mut self, id: ConnId) {
        self.resumed.push(id);
    }

    fn buffered(&self, id: ConnId) -> usize {
        self.buffered.get(&id).copied().unwrap_or(0)
    }

    fn has_udp(&self) -> bool {
        self.udp
    }

    fn udp_open(&mut self, id: FlowId, to: SocketAddrV4) {
        self.flows.push((id, to));
    }

    fn udp_send(&mut self, id: FlowId, data: &[u8]) {
        self.sent.entry(id).or_default().push(data.to_vec());
    }

    fn udp_close(&mut self, id: FlowId) {
        self.flows_closed.push(id);
    }

    fn lookup(&mut self, id: QueryId, name: &str) {
        self.lookups.push((id, name.to_string()));
    }

    fn is_name_address(&self, a: Ipv4Addr) -> bool {
        self.names.contains(&a)
    }

    fn fail_connect(&mut self, id: ConnId, err: NetError) {
        self.events.push(Event::Closed(id, Some(err)));
    }

    fn answers_name(&self, name: &str) -> bool {
        self.answers.iter().any(|n| n == name)
    }

    fn close_all(&mut self) {}
}

impl TestBackend for FakeBackend {
    fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }
}

/// An echo server for every connection: what is written comes back, an end ends and closes it.
#[derive(Default)]
pub(crate) struct EchoBackend {
    pub events: Vec<Event>,
}

impl Backend for EchoBackend {
    fn connect(&mut self, id: ConnId, _to: SocketAddrV4) {
        self.events.push(Event::Connected(id));
    }

    fn write(&mut self, id: ConnId, data: &[u8]) {
        self.events.push(Event::Data(id, data.to_vec()));
    }

    fn end(&mut self, id: ConnId) {
        self.events.push(Event::End(id));
        self.events.push(Event::Closed(id, None));
    }

    fn destroy(&mut self, _id: ConnId) {}

    fn pause(&mut self, _id: ConnId) {}

    fn resume(&mut self, _id: ConnId) {}

    fn buffered(&self, _id: ConnId) -> usize {
        0
    }

    fn has_udp(&self) -> bool {
        false
    }

    fn udp_open(&mut self, _id: FlowId, _to: SocketAddrV4) {}

    fn udp_send(&mut self, _id: FlowId, _data: &[u8]) {}

    fn udp_close(&mut self, _id: FlowId) {}

    fn lookup(&mut self, _id: QueryId, _name: &str) {}

    fn fail_connect(&mut self, id: ConnId, err: NetError) {
        self.events.push(Event::Closed(id, Some(err)));
    }

    fn close_all(&mut self) {}
}

impl TestBackend for EchoBackend {
    fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }
}

/// A stack, its output, a backend and a clock of the test's own; `log` holds the stack's lines.
pub(crate) struct Harness<B: TestBackend> {
    pub stack: NetStack,
    pub out: VecOutput,
    pub be: B,
    pub now: Instant,
    pub log: Arc<Mutex<Vec<String>>>,
}

impl<B: TestBackend> Harness<B> {
    /// The default MAC, no MTU, seed 1, the output capped at the policy's receive queue.
    pub(crate) fn new(be: B, policy: Policy) -> Self {
        let cfg = StackConfig {
            mac: DEFAULT_MAC,
            mtu: None,
            policy,
            seed: 1,
        };
        Harness::with_config(be, cfg)
    }

    pub(crate) fn with_config(be: B, cfg: StackConfig) -> Self {
        let log = Arc::new(Mutex::new(Vec::new()));
        let l = log.clone();
        let sink: Log = Arc::new(move |line: &str| l.lock().unwrap().push(line.to_string()));
        let out = VecOutput::new(cfg.policy.rx_queue_bytes);
        Harness {
            stack: NetStack::new(cfg, sink),
            out,
            be,
            now: Instant::now(),
            log,
        }
    }

    /// The frame into the stack, then every event the backend queued.
    pub(crate) fn send(&mut self, frame: &[u8]) {
        self.stack
            .input(frame, self.now, &mut self.out, &mut self.be);
        self.pump();
    }

    pub(crate) fn event(&mut self, ev: Event) {
        self.stack.event(ev, self.now, &mut self.out, &mut self.be);
        self.pump();
    }

    /// The clock moves on by `d`, the stack's timers run, then the queued events.
    pub(crate) fn advance(&mut self, d: Duration) {
        self.now += d;
        self.stack.on_timer(self.now, &mut self.out, &mut self.be);
        self.pump();
    }

    /// The guest took frames: held TCP goes on, then the queued events.
    pub(crate) fn room(&mut self) {
        self.stack.on_room(self.now, &mut self.out, &mut self.be);
        self.pump();
    }

    /// Every frame the stack put out since the last call, parsed.
    pub(crate) fn take(&mut self) -> Vec<Parsed> {
        self.out
            .take_front(usize::MAX)
            .iter()
            .map(|f| parse(f))
            .collect()
    }

    /// The lines the stack logged so far.
    pub(crate) fn lines(&self) -> Vec<String> {
        self.log.lock().unwrap().clone()
    }

    fn pump(&mut self) {
        loop {
            let evs = self.be.take_events();
            if evs.is_empty() {
                return;
            }
            for ev in evs {
                self.stack.event(ev, self.now, &mut self.out, &mut self.be);
            }
        }
    }
}

/// A loop backend on the test thread, with its own Poll and sink.
pub(crate) struct BackendHarness<B: LoopBackend> {
    pub be: B,
    poll: Poll,
    events: Events,
    sink: EventSink,
}

impl<B: LoopBackend> BackendHarness<B> {
    pub(crate) fn new(make: impl FnOnce(Registry, EventSink) -> B) -> Self {
        let poll = Poll::new().unwrap();
        let sink = EventSink::new(poll.registry()).unwrap();
        let be = make(poll.registry().try_clone().unwrap(), sink.clone());
        BackendHarness {
            be,
            poll,
            events: Events::with_capacity(64),
            sink,
        }
    }

    /// Polls and hands readiness, wakes and ticks to the backend until `done` holds for the
    /// events it sent; all of them. Panics past `limit`.
    pub(crate) fn until(
        &mut self,
        mut done: impl FnMut(&[Event]) -> bool,
        limit: Duration,
    ) -> Vec<Event> {
        let end = Instant::now() + limit;
        let mut got = Vec::new();
        loop {
            self.be.pass_on();
            got.extend(self.sink.take());
            if done(&got) {
                return got;
            }
            assert!(Instant::now() < end, "not done within {limit:?}: {got:?}");
            self.step(end);
        }
    }

    /// `until` for `d`, whatever comes; the events it sent.
    pub(crate) fn run_for(&mut self, d: Duration) -> Vec<Event> {
        let end = Instant::now() + d;
        let mut got = Vec::new();
        loop {
            self.be.pass_on();
            got.extend(self.sink.take());
            if Instant::now() >= end {
                return got;
            }
            self.step(end);
        }
    }

    /// One poll, until `end`, the backend's deadline or a wake; then its readiness, wake, tick.
    fn step(&mut self, end: Instant) {
        let now = Instant::now();
        let wake = self.be.next_deadline().map_or(end, |d| d.min(end));
        let _ = self
            .poll
            .poll(&mut self.events, Some(wake.saturating_duration_since(now)));
        for ev in self.events.iter() {
            if ev.token() != WAKE {
                self.be.ready(ev);
            }
        }
        self.be.woken();
        self.be.tick(Instant::now());
    }
}

/// A network loop turned on the test thread; `log` holds its lines.
pub(crate) struct LoopHarness {
    pub lp: Loop,
    pub shared: Arc<NetShared>,
    pub control: Arc<Control>,
    pub log: Arc<Mutex<Vec<String>>>,
}

impl LoopHarness {
    /// The default MAC, no MTU, seed 1.
    pub(crate) fn start(kind: NetBackendKind, policy: Policy) -> LoopHarness {
        let net = Net {
            policy: policy.clone(),
            ..Net::cli(kind, None)
        };
        LoopHarness::with_backend(policy, move |registry, sink, log| {
            make_backend(&net, registry, sink, log)
        })
    }

    /// `start` with the backend that `make` builds from the loop's registry, sink and log.
    pub(crate) fn with_backend(
        policy: Policy,
        make: impl FnOnce(Registry, EventSink, Log) -> io::Result<Box<dyn LoopBackend>>,
    ) -> LoopHarness {
        let control = Control::new();
        let log = Arc::new(Mutex::new(Vec::new()));
        let l = log.clone();
        let sink: Log = Arc::new(move |line: &str| l.lock().unwrap().push(line.to_string()));
        let cfg = StackConfig {
            mac: DEFAULT_MAC,
            mtu: None,
            policy,
            seed: 1,
        };
        let backend_log = sink.clone();
        let make = |registry, events| make(registry, events, backend_log);
        let (lp, shared) = Loop::with_backend(cfg, control.clone(), make, sink).unwrap();
        LoopHarness {
            lp,
            shared,
            control,
            log,
        }
    }

    /// A frame from the guest, as its `send` import queues it.
    pub(crate) fn send(&self, frame: Vec<u8>) {
        self.shared.queue_tx(frame);
    }

    /// Turns the loop and takes the guest's frames until `done` holds for them; all of them,
    /// parsed. Panics past `limit`.
    pub(crate) fn until(
        &mut self,
        mut done: impl FnMut(&[Parsed]) -> bool,
        limit: Duration,
    ) -> Vec<Parsed> {
        let end = Instant::now() + limit;
        let mut got = Vec::new();
        loop {
            while let Some(f) = self.shared.take_rx() {
                got.push(parse(&f));
            }
            if done(&got) {
                return got;
            }
            let now = Instant::now();
            assert!(now < end, "not done within {limit:?}: {got:?}");
            self.lp.turn(Some(end - now));
        }
    }

    /// Turns the loop for `d` and takes the guest's frames, parsed.
    pub(crate) fn run_for(&mut self, d: Duration) -> Vec<Parsed> {
        let end = Instant::now() + d;
        let mut got = Vec::new();
        loop {
            while let Some(f) = self.shared.take_rx() {
                got.push(parse(&f));
            }
            let now = Instant::now();
            if now >= end {
                return got;
            }
            self.lp.turn(Some(end - now));
        }
    }

    /// The lines logged so far.
    pub(crate) fn lines(&self) -> Vec<String> {
        self.log.lock().unwrap().clone()
    }
}

/// A TCP port on 127.0.0.1 that refuses connects: a closed listener's, kept by its connection's
/// ends. Linux shares no bound port with a connect, which could connect to itself there.
pub(crate) fn refused_tcp_port() -> (u16, [std::net::TcpStream; 2]) {
    let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let c = std::net::TcpStream::connect(l.local_addr().unwrap()).unwrap();
    let (s, _) = l.accept().unwrap();
    (s.local_addr().unwrap().port(), [c, s])
}

/// A UDP port on 127.0.0.1 that answers port unreachable: its socket is connected elsewhere, so it
/// takes no other sender's datagram. It stays taken while the socket lives.
pub(crate) fn refused_udp_port() -> (u16, UdpSocket) {
    let s = UdpSocket::bind("127.0.0.1:0").unwrap();
    s.connect("127.0.0.1:9").unwrap();
    (s.local_addr().unwrap().port(), s)
}

/// A UDP echo server on 127.0.0.1 until dropped: every datagram goes back to its sender.
pub(crate) struct UdpEcho {
    pub port: u16,
    stop: Arc<AtomicBool>,
}

impl UdpEcho {
    pub(crate) fn new() -> UdpEcho {
        let s = UdpSocket::bind("127.0.0.1:0").unwrap();
        s.set_read_timeout(Some(Duration::from_millis(50))).unwrap();
        let port = s.local_addr().unwrap().port();
        let stop = Arc::new(AtomicBool::new(false));
        let done = stop.clone();
        thread::spawn(move || {
            let mut b = vec![0; 65536];
            while !done.load(Ordering::Relaxed) {
                if let Ok((n, from)) = s.recv_from(&mut b) {
                    let _ = s.send_to(&b[..n], from);
                }
            }
        });
        UdpEcho { port, stop }
    }
}

impl Drop for UdpEcho {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

const FIN: u8 = 1;
const SYN: u8 = 2;
const RST: u8 = 4;
const ACK: u8 = 16;
/// MSS 1460 and window scale 7.
pub(crate) const MSS_WS: [u8; 8] = [2, 4, 0x05, 0xb4, 1, 3, 3, 7];

fn seq_lt(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) < 0
}

/// The guest's side of one TCP connection: it sends `data` (then a FIN when `fin`) from the
/// stack's last ACK, takes what comes in order and ACKs it with window `win`.
pub(crate) struct Guest {
    pub port: u16,
    pub dst: Ipv4Addr,
    pub dport: u16,
    /// The sequence of `data[0]`.
    pub base: u32,
    pub data: Vec<u8>,
    pub fin: bool,
    pub win: u16,
    /// The next sequence to send.
    pub nxt: u32,
    /// The stack's highest ACK and its window, scaled by `shift`.
    pub una: u32,
    pub wnd: u32,
    pub shift: u8,
    pub rcv: u32,
    pub got: Vec<u8>,
    pub got_fin: bool,
}

impl Guest {
    /// The SYN to `dst:dport` with `opts`, the SYN-ACK, the ACK.
    pub(crate) fn connect(
        h: &mut LoopHarness,
        port: u16,
        (dst, dport): (Ipv4Addr, u16),
        opts: &[u8],
    ) -> Guest {
        h.send(tcp_win(port, dst, dport, 1000, 0, SYN, &[], opts, 65535));
        let r = h.until(|f| !f.is_empty(), Duration::from_secs(3));
        assert_eq!(
            (r[0].flags, r[0].ack),
            (Some(SYN | ACK), Some(1001)),
            "{r:?}"
        );
        let rcv = r[0].seq.unwrap().wrapping_add(1);
        h.send(tcp_win(port, dst, dport, 1001, rcv, ACK, &[], &[], 65535));
        Guest {
            port,
            dst,
            dport,
            base: 1001,
            data: Vec::new(),
            fin: false,
            win: 65535,
            nxt: 1001,
            una: 1001,
            wnd: u32::from(r[0].win.unwrap()),
            shift: if opts == MSS_WS { 4 } else { 0 },
            rcv,
            got: Vec::new(),
            got_fin: false,
        }
    }

    pub(crate) fn data_end(&self) -> u32 {
        self.base.wrapping_add(self.data.len() as u32)
    }

    /// What it sends ends here: past the FIN when it sends one.
    pub(crate) fn end(&self) -> u32 {
        self.data_end().wrapping_add(u32::from(self.fin))
    }

    pub(crate) fn segment(&self, seq: u32, flags: u8, payload: &[u8]) -> Vec<u8> {
        let (p, d, r, w) = (self.port, self.dport, self.rcv, self.win);
        tcp_win(p, self.dst, d, seq, r, flags, payload, &[], w)
    }

    /// Takes the stack's frames, in order, and ACKs once what came.
    pub(crate) fn take(&mut self, h: &mut LoopHarness) {
        let mut came = false;
        while let Some(f) = h.shared.take_rx() {
            let r = parse(&f);
            let flags = r.flags.expect("a TCP frame");
            assert_eq!(flags & RST, 0, "unexpected RST: {r:?}");
            if flags & ACK != 0 {
                let ack = r.ack.unwrap();
                if seq_lt(self.una, ack) {
                    self.una = ack;
                }
                self.wnd = u32::from(r.win.unwrap()) << self.shift;
            }
            if !r.payload.is_empty() {
                assert_eq!(r.seq, Some(self.rcv), "in-order segment");
                self.got.extend_from_slice(&r.payload);
                self.rcv = self.rcv.wrapping_add(r.payload.len() as u32);
                came = true;
            }
            if flags & FIN != 0 {
                self.got_fin = true;
                self.rcv = self.rcv.wrapping_add(1);
                came = true;
            }
        }
        if came {
            h.send(self.segment(self.nxt, ACK, &[]));
        }
    }

    /// Sends from `nxt` up to the stack's window (to the end of the data when `blind`), in
    /// segments of up to 65000 bytes, then the FIN.
    pub(crate) fn push(&mut self, h: &LoopHarness, blind: bool) {
        if seq_lt(self.nxt, self.una) {
            self.nxt = self.una;
        }
        let data_end = self.data_end();
        let window = self.una.wrapping_add(self.wnd);
        let limit = if blind || !seq_lt(window, data_end) {
            data_end
        } else {
            window
        };
        while seq_lt(self.nxt, limit) {
            let off = self.nxt.wrapping_sub(self.base) as usize;
            let n = (limit.wrapping_sub(self.nxt) as usize).min(65000);
            h.send(self.segment(self.nxt, ACK, &self.data[off..off + n]));
            self.nxt = self.nxt.wrapping_add(n as u32);
        }
        if self.fin && self.nxt == data_end {
            h.send(self.segment(self.nxt, FIN | ACK, &[]));
            self.nxt = self.nxt.wrapping_add(1);
        }
    }

    /// Turns the loop, takes and sends until `done`; goes back to the last ACK when nothing
    /// moved for 200 ms.
    pub(crate) fn drive(
        &mut self,
        h: &mut LoopHarness,
        limit: Duration,
        done: impl Fn(&Guest) -> bool,
    ) {
        let end = Instant::now() + limit;
        let mut moved = Instant::now();
        loop {
            let before = (self.una, self.rcv);
            self.take(h);
            if (self.una, self.rcv) != before {
                moved = Instant::now();
            }
            if done(self) {
                return;
            }
            assert!(
                Instant::now() < end,
                "not done within {limit:?}: sent {} of {}, got {}, fin {}",
                self.una.wrapping_sub(self.base),
                self.data.len(),
                self.got.len(),
                self.got_fin
            );
            if moved.elapsed() > Duration::from_millis(200) {
                self.nxt = self.una;
                moved = Instant::now();
            }
            self.push(h, false);
            h.lp.turn(Some(Duration::from_millis(10)));
        }
    }
}

/// fetchRoutes on the real kernel's base shell.
mod routes {
    use std::io::{self, Read};
    use std::path::Path;
    use std::sync::atomic::{AtomicBool, Ordering::Acquire, Ordering::Release};
    use std::sync::{Arc, Condvar, Mutex};
    use std::thread;
    use std::time::{Duration, Instant};

    use sha2::Digest;

    use crate::console::Exit;
    use crate::machine::Options;
    use crate::net::{Net, NetBackendKind};
    use crate::netroutes::{FetchRoute, RouteBody, RouteResponse};
    use crate::restoretest::{LIMIT, Started, real, start, type_until, var};
    use crate::snapshot::SnapshotOptions;
    use crate::testdir::TempDir;
    use crate::testhttp;

    /// A body whose second half waits until `go` is set (for up to `LIMIT`).
    struct Held {
        body: Arc<Vec<u8>>,
        at: usize,
        half: Arc<Gate>,
    }

    /// `half` is set when the first half was read; `go` lets the rest come.
    #[derive(Default)]
    struct Gate {
        half: AtomicBool,
        go: Mutex<bool>,
        changed: Condvar,
    }

    impl Read for Held {
        fn read(&mut self, b: &mut [u8]) -> io::Result<usize> {
            let mid = self.body.len() / 2;
            if self.at == mid {
                self.half.half.store(true, Release);
                let go = self.half.go.lock().unwrap();
                let wait = self.half.changed.wait_timeout_while(go, LIMIT, |go| !*go);
                drop(wait.unwrap());
            }
            let end = if self.at < mid { mid } else { self.body.len() };
            let n = (end - self.at).min(b.len());
            b[..n].copy_from_slice(&self.body[self.at..self.at + n]);
            self.at += n;
            Ok(n)
        }
    }

    /// api.local: `/hello`, `/a` after 200 ms and `/b` (Node's RT rows), `/big` (`big`, its
    /// second half held by `held`).
    fn routes(backend: NetBackendKind, big: Arc<Vec<u8>>, held: Arc<Gate>) -> Net {
        let api = FetchRoute::Handler(Arc::new(move |q| {
            let path = q.url.strip_prefix("http://api.local").unwrap_or_default();
            Ok(match path {
                "/hello" => RouteResponse::new(200, "hello from the host\n"),
                "/a" => {
                    thread::sleep(Duration::from_millis(200));
                    RouteResponse::new(200, "answer-a\n")
                }
                "/b" => RouteResponse::new(200, "answer-b\n"),
                "/big" => {
                    let len = big.len().to_string();
                    let body = Held {
                        body: big.clone(),
                        at: 0,
                        half: held.clone(),
                    };
                    RouteResponse {
                        body: RouteBody::Reader(Box::new(body)),
                        ..RouteResponse::new(200, "")
                    }
                    .header("Content-Length", &len)
                }
                p => RouteResponse::new(404, format!("no {p}\n")),
            })
        }));
        Net {
            routes: vec![("api.local".into(), api)],
            ..Net::cli(backend, None)
        }
    }

    /// The machine of `opts` with its shell up.
    pub(super) fn shell(opts: Options) -> Started {
        let s = start(opts);
        type_until(&s.ctl, &s.out, "echo ready-$((6*7))\n", "ready-42", LIMIT);
        s
    }

    /// Types `cmd` once; its output, between marks the typed line's echo lacks.
    pub(super) fn ask(s: &Started, n: u32, cmd: &str) -> String {
        let (open, close) = (format!("Q{}Q", n + n), format!("Z{}Z", n * 7));
        let line = format!("echo Q$(({n}+{n}))Q; {cmd}; echo Z$(({n}*7))Z\n");
        s.ctl.push_input(line.as_bytes());
        let t = Instant::now();
        loop {
            let text = s.out.text();
            if let Some((got, _)) = text
                .rsplit_once(&open)
                .and_then(|(_, rest)| rest.split_once(&close))
            {
                return got.to_string();
            }
            assert!(
                t.elapsed() < LIMIT,
                "no answer to {cmd:?}: {text:?}\n[log]\n{}",
                s.log.text()
            );
            thread::sleep(Duration::from_millis(20));
        }
    }

    pub(super) fn end(s: &Started) {
        s.m.stop(Exit {
            code: 124,
            reason: "test".into(),
        });
    }

    /// Node's RT.4: two requests in one write, the first one slower.
    const PIPELINED: &str = r"printf 'GET /a HTTP/1.1\r\nHost: api.local\r\n\r\nGET /b HTTP/1.1\r\nHost: api.local\r\nConnection: close\r\n\r\n' | nc api.local 80";

    pub(super) fn kernel() -> Option<std::path::PathBuf> {
        var("UNKERNEL_TEST_KERNEL")
    }

    pub(super) fn options(k: &Path, dir: &TempDir, net: Net) -> Options {
        Options {
            net: Some(net),
            ..real(k, dir, None)
        }
    }

    #[test]
    fn the_guest_gets_routed_http() {
        let Some(k) = kernel() else { return };
        let dir = TempDir::new();
        let net = routes(NetBackendKind::Direct, Arc::default(), Arc::default());
        let s = shell(options(&k, &dir, net));
        let got = ask(
            &s,
            1,
            "/usr/lib/kw/net wait; wget -qO- http://api.local/hello",
        );
        assert!(got.contains("hello from the host"), "{got:?}");
        let got = ask(&s, 2, PIPELINED);
        let (a, b) = (got.find("answer-a"), got.find("answer-b"));
        assert!(a.is_some() && b.is_some() && a < b, "{got:?}");
        end(&s);
        assert!(!s.log.text().contains("[net] fetch"), "{}", s.log.text());
    }

    #[test]
    fn a_routed_transfer_survives_a_jit_reset() {
        let Some(k) = kernel() else { return };
        let dir = TempDir::new();
        let big = Arc::new(testhttp::img(8 << 20));
        let want = format!("{:x}", sha2::Sha256::digest(&*big));
        let held = Arc::new(Gate::default());
        let net = routes(NetBackendKind::NoHost, big, held.clone());
        let opts = Options {
            jit_budget: Some(16),
            ..options(&k, &dir, net)
        };
        let s = shell(opts);
        let resets = || {
            s.log
                .text()
                .matches("[host] jit reset: the budget of ")
                .count()
        };
        let cmd = "/usr/lib/kw/net wait; wget -qO- http://api.local/big | sha256sum";
        let got = thread::scope(|scope| {
            let t = scope.spawn(|| ask(&s, 1, cmd));
            // Half the body is out: a reset now, then the rest.
            let start = Instant::now();
            while !held.half.load(Acquire) {
                assert!(start.elapsed() < LIMIT, "no transfer: {}", s.log.text());
                thread::sleep(Duration::from_millis(10));
            }
            let before = resets();
            s.ctl.force_jit_reset();
            while resets() == before {
                assert!(start.elapsed() < LIMIT, "no reset: {}", s.log.text());
                thread::sleep(Duration::from_millis(10));
            }
            *held.go.lock().unwrap() = true;
            held.changed.notify_all();
            t.join().unwrap()
        });
        let log = s.log.text();
        end(&s);
        assert!(got.contains(&want), "{got:?}\n[log]\n{log}");
        assert!(resets() >= 1, "{log}");
        eprintln!("{} resets", resets());
    }

    #[test]
    fn routes_answer_after_a_restore() {
        let Some(k) = kernel() else { return };
        let dir = TempDir::new();
        let net = routes(NetBackendKind::Direct, Arc::default(), Arc::default());
        let s = shell(options(&k, &dir, net.clone()));
        let got = ask(
            &s,
            1,
            "/usr/lib/kw/net wait; wget -qO- http://api.local/hello",
        );
        assert!(got.contains("hello from the host"), "{got:?}");
        let stop = SnapshotOptions {
            stop: true,
            ..SnapshotOptions::default()
        };
        let snap =
            s.m.snapshot(stop)
                .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
        assert_eq!(s.m.wait().reason, "stopped after a snapshot");
        // A new machine with the same routes: the same names at the same addresses.
        let opts = Options {
            net: Some(net),
            ..real(&k, &dir, Some(snap))
        };
        let r = start(opts);
        let got = ask(&r, 2, "wget -qO- http://api.local/hello");
        assert!(got.contains("hello from the host"), "{got:?}");
        let got = ask(&r, 3, "nslookup api.local");
        assert!(got.contains("198.51.100.1"), "{got:?}");
        end(&r);
    }
}

/// The name policy on the real kernel's base shell: Node's PO rows.
mod policy {
    use std::io::Read;
    use std::net::{Ipv4Addr, TcpListener};
    use std::sync::{Arc, Mutex};
    use std::thread;
    use std::time::{Duration, Instant};

    use super::routes::{ask, end, kernel, options, shell};
    use crate::net::{Net, NetBackendKind};
    use crate::netsni::{NamePolicy, PolicyInfo, SniffProtocol, Transport, Verdict, sniff_tls};
    use crate::testdir::TempDir;
    use crate::testhttp::Server;

    const HELLO: &[u8] = include_bytes!("netsni/fixtures/clienthello-node.bin");

    /// Node's `PO.info` line.
    fn line(i: &PolicyInfo) -> String {
        let t = match i.transport {
            Transport::Tcp => "tcp",
            Transport::Udp => "udp",
            Transport::Dns => "dns",
        };
        let p = match i.protocol {
            Some(SniffProtocol::Tls) => "tls",
            Some(SniffProtocol::Http) => "http",
            None => "-",
        };
        let (d, n) = (i.dns_name.as_deref(), i.name.as_deref());
        format!(
            "PO.info transport={t} host={} port={} dnsName={} protocol={p} name={}",
            i.host,
            i.port,
            d.unwrap_or("-"),
            n.unwrap_or("-")
        )
    }

    /// Node's raw server Q: each connection's first 4096 bytes, closed 1.5 s after its accept.
    fn raw_server() -> (u16, Arc<Mutex<Vec<Vec<u8>>>>) {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = l.local_addr().unwrap().port();
        let got = Arc::new(Mutex::new(Vec::new()));
        let g = got.clone();
        thread::spawn(move || {
            for s in l.incoming() {
                let Ok(mut s) = s else { continue };
                let i = {
                    let mut all = g.lock().unwrap();
                    all.push(Vec::new());
                    all.len() - 1
                };
                let g = g.clone();
                thread::spawn(move || {
                    let t = Instant::now();
                    let _ = s.set_read_timeout(Some(Duration::from_millis(50)));
                    let mut b = vec![0; 4096];
                    while t.elapsed() < Duration::from_millis(1500) {
                        match s.read(&mut b) {
                            Ok(0) => break,
                            Ok(n) => {
                                let mut all = g.lock().unwrap();
                                let first = &mut all[i];
                                let room = 4096 - first.len().min(4096);
                                first.extend_from_slice(&b[..n.min(room)]);
                            }
                            Err(_) => {}
                        }
                    }
                });
            }
        });
        (port, got)
    }

    #[test]
    fn a_name_policy_on_the_real_kernel() {
        let Some(k) = kernel() else { return };
        let dir = TempDir::new();
        let files = vec![
            ("ok".into(), b"ok".to_vec()),
            ("ch.bin".into(), HELLO.to_vec()),
        ];
        let http = Server::files(files, &[]);
        let p: u16 = http.origin().rsplit(':').next().unwrap().parse().unwrap();
        let (q, raw) = raw_server();
        let asked = Arc::new(Mutex::new(Vec::new()));
        let a = asked.clone();
        // Node's PO policy: allowed.test and 192.0.2.1 go to P (443 to Q), denied.test and UDP
        // are refused.
        let policy = NamePolicy::new(move |i| {
            a.lock().unwrap().push(i.clone());
            let port = if i.port == 443 { q } else { p };
            let local = Verdict::Connect {
                host: Some("127.0.0.1".into()),
                port: Some(port),
            };
            match (i.transport, i.name.as_deref()) {
                (Transport::Udp, _) | (_, Some("denied.test")) => Verdict::Refuse,
                (_, Some("allowed.test")) => local,
                _ if i.host == Ipv4Addr::new(192, 0, 2, 1) => local,
                _ => Verdict::Allow,
            }
        });
        let net = Net {
            name_policy: Some(policy),
            ..Net::cli(NetBackendKind::Direct, None)
        };
        let s = shell(options(&k, &dir, net));
        let hosts = r"printf '192.0.2.1 allowed.test\n192.0.2.2 denied.test\n' >> /etc/hosts";
        ask(&s, 1, &format!("/usr/lib/kw/net wait; {hosts}"));
        let po1 = ask(&s, 2, "wget -qO- http://allowed.test/ok");
        let po2 = ask(&s, 3, "wget -qO- http://denied.test/; echo rc=$?");
        let po3 = ask(
            &s,
            4,
            "wget -qO- https://allowed.test:443/ 2>&1 | head -c 300",
        );
        let fetched = ask(
            &s,
            5,
            "wget -qO /tmp/ch.bin http://allowed.test/ch.bin; wc -c < /tmp/ch.bin",
        );
        let po3b = ask(&s, 6, "nc -w2 allowed.test 443 </tmp/ch.bin; echo rc=$?");
        let po4 = ask(&s, 7, "nc -w1 192.0.2.1 8080 </dev/null; echo rc=$?");
        let po5 = ask(&s, 8, "nc -u -w1 192.0.2.1 9999 </dev/null; echo rc=$?");
        let po5b = ask(&s, 9, "echo x | nc -u -w1 192.0.2.1 9999; echo rc=$?");
        thread::sleep(Duration::from_millis(1600));
        let log = s.log.text();
        end(&s);
        // Node's policy is not asked for lookups.
        let asked = asked.lock().unwrap().clone();
        let not_dns = asked.iter().filter(|i| i.transport != Transport::Dns);
        let lines: Vec<String> = not_dns.map(line).collect();
        eprintln!("PO.3 {po3:?}\n{}\n{log}", lines.join("\n"));
        assert!(po1.contains("ok"), "{po1:?}\n{log}");
        assert!(po2.contains("rc=1"), "{po2:?}");
        assert!(fetched.contains("1588"), "{fetched:?}");
        for (row, out) in [("3b", &po3b), ("4", &po4), ("5", &po5), ("5b", &po5b)] {
            assert!(out.contains("rc=0"), "PO.{row}: {out:?}");
        }
        // PO.3 (busybox wget's TLS) is recorded, not compared: Node's sniffer read no hello.
        let tls_wget = "PO.info transport=tcp host=192.0.2.1 port=443 ";
        assert!(lines[2].starts_with(tls_wget), "{lines:?}");
        let want = [
            "PO.info transport=tcp host=192.0.2.1 port=80 dnsName=- protocol=http name=allowed.test",
            "PO.info transport=tcp host=192.0.2.2 port=80 dnsName=- protocol=http name=denied.test",
            lines[2].as_str(),
            "PO.info transport=tcp host=192.0.2.1 port=80 dnsName=- protocol=http name=allowed.test",
            "PO.info transport=tcp host=192.0.2.1 port=443 dnsName=- protocol=tls name=example.org",
            "PO.info transport=tcp host=192.0.2.1 port=8080 dnsName=- protocol=- name=-",
            "PO.info transport=udp host=192.0.2.1 port=9999 dnsName=- protocol=- name=-",
        ];
        assert_eq!(lines, want);
        // PO.3b: Q got Node's hello whole.
        let raw = raw.lock().unwrap().clone();
        let hello = raw
            .iter()
            .find(|b| b.first() == Some(&22) && b.len() == HELLO.len());
        let hello = hello.unwrap_or_else(|| panic!("no hello at Q: {raw:?}"));
        let name = sniff_tls(hello).and_then(|s| s.name);
        assert_eq!(name.as_deref(), Some("example.org"));
        let net: Vec<&str> = log.lines().filter(|l| l.starts_with("[net]")).collect();
        assert_eq!(
            net,
            ["[net] tcp 192.0.2.2:80: connection refused by policy"]
        );
    }
}
