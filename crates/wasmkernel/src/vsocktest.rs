// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A guest end of vsock for tests: the host driven by packets on a clock of the test's own, a
//! guest socket that keeps the counters Linux's virtio transport keeps, and the channel loop.

use std::collections::hash_map::RandomState;
use std::collections::{HashMap, VecDeque};
use std::hash::{BuildHasher, Hasher};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use crate::chanloop::{ChanApi, ChanLoop};
use crate::console::Control;
use crate::disk::Log;
use crate::limits::ChannelLimits;
use crate::p9::P9_PORT;
use crate::p9test::{P9Client, P9Net};
use crate::ttytest::FakeKwtty;
use crate::vsock::VsockShared;
use crate::vsockhost::{
    ConnId, Event, GUEST_CID, Got, HEADER, HOST_CID, Header, MAX_PAYLOAD, OP_REQUEST, OP_RESPONSE,
    OP_RST, OP_RW, OP_SHUTDOWN, TYPE_STREAM, VsockCode, VsockHost, decode_header, encode_packet,
};

/// A packet the host sent, decoded.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Pkt {
    pub h: Header,
    pub data: Vec<u8>,
}

impl Pkt {
    /// Panics unless `b` is a header and exactly the payload its `len` names.
    pub(crate) fn parse(b: &[u8]) -> Pkt {
        let h = decode_header(b).expect("a packet of a header or more");
        assert_eq!(
            h.len as usize,
            b.len() - HEADER,
            "len is the payload's size"
        );
        Pkt {
            h,
            data: b[HEADER..].to_vec(),
        }
    }
}

/// The ops of `pkts`, in order.
pub(crate) fn ops(pkts: &[Pkt]) -> Vec<u16> {
    pkts.iter().map(|p| p.h.op).collect()
}

/// The payload sizes of `pkts`, in order.
pub(crate) fn sizes(pkts: &[Pkt]) -> Vec<usize> {
    pkts.iter().map(|p| p.data.len()).collect()
}

/// `127.0.0.1:port`.
pub(crate) fn local(port: u16) -> std::net::SocketAddr {
    std::net::SocketAddr::from(([127, 0, 0, 1], port))
}

/// A log that keeps its lines, and the lines.
pub(crate) fn kept_log() -> (Log, Arc<Mutex<Vec<String>>>) {
    let lines = Arc::new(Mutex::new(Vec::new()));
    let l = lines.clone();
    let log: Log = Arc::new(move |line: &str| l.lock().unwrap().push(line.to_string()));
    (log, lines)
}

/// The longest a turn of `turn_until` waits for a wake.
const TURN: Duration = Duration::from_millis(2);

/// The channel loop on the test thread, its queues and API, and its log lines.
pub(crate) struct LoopRig {
    pub lp: ChanLoop,
    pub shared: Arc<VsockShared>,
    pub api: ChanApi,
    pub control: Arc<Control>,
    pub lines: Arc<Mutex<Vec<String>>>,
    /// How long `P9Net::guest_packet` waits for the 9p jobs handed out to come back.
    pub p9_wait: Duration,
    /// `with_guest`'s guest, and its packets that the from-guest queue refused.
    kw: Option<FakeKwtty>,
    held: VecDeque<Vec<u8>>,
    /// The host's packets by guest port, until `P9Net::host_packets` takes them.
    inbox: HashMap<u32, Vec<Pkt>>,
    next_port: u32,
}

impl LoopRig {
    pub(crate) fn new(limits: ChannelLimits) -> LoopRig {
        let control = Control::new();
        let (log, lines) = kept_log();
        let (lp, shared, api) = ChanLoop::new(&limits, control.clone(), log).unwrap();
        LoopRig {
            lp,
            shared,
            api,
            control,
            lines,
            p9_wait: Duration::from_secs(5),
            kw: None,
            held: VecDeque::new(),
            inbox: HashMap::new(),
            next_port: 1000,
        }
    }

    /// A rig whose guest is `kw`, with the device's driver up; `turn_until` plays it.
    pub(crate) fn with_guest(limits: ChannelLimits, kw: FakeKwtty) -> LoopRig {
        let mut r = LoopRig::new(limits);
        r.shared.init(3, (HEADER + MAX_PAYLOAD) as i32);
        r.kw = Some(kw);
        r
    }

    /// The guest of `with_guest`.
    pub(crate) fn kw(&mut self) -> &mut FakeKwtty {
        self.kw.as_mut().expect("a rig made by with_guest")
    }

    /// Turns the loop until `done` holds, and after each turn hands the host's packets to the
    /// guest and queues its answers. Panics past `limit`.
    pub(crate) fn turn_until(
        &mut self,
        mut done: impl FnMut(&mut LoopRig) -> bool,
        limit: Duration,
    ) {
        let end = Instant::now() + limit;
        while !done(self) {
            assert!(Instant::now() < end, "not done within {limit:?}");
            self.lp.turn(Some(TURN));
            self.guest_turn();
        }
    }

    /// As the kernel's `send`: what the from-guest queue refuses waits, in order.
    fn guest_turn(&mut self) {
        let Some(kw) = &mut self.kw else {
            return;
        };
        while let Some(p) = self.shared.take_to_guest() {
            self.held.extend(kw.packet(&Pkt::parse(&p)));
        }
        self.held.extend(kw.tick());
        while let Some(p) = self.held.front() {
            if !self.shared.queue_from_guest(p.clone()) {
                break;
            }
            self.held.pop_front();
        }
    }

    /// A packet from the guest, as its `send` import queues it: false when refused.
    pub(crate) fn guest(&mut self, pkt: Vec<u8>) -> bool {
        self.shared.queue_from_guest(pkt)
    }

    /// Turns the loop and takes the guest's packets until `done` holds for them; all of them,
    /// decoded. Panics past `limit`.
    pub(crate) fn until(
        &mut self,
        mut done: impl FnMut(&[Pkt]) -> bool,
        limit: Duration,
    ) -> Vec<Pkt> {
        let end = Instant::now() + limit;
        let mut got = Vec::new();
        loop {
            while let Some(p) = self.shared.take_to_guest() {
                got.push(Pkt::parse(&p));
            }
            if done(&got) {
                return got;
            }
            let now = Instant::now();
            assert!(now < end, "not done within {limit:?}: {got:?}");
            self.lp.turn(Some(end - now));
        }
    }
}

impl LoopRig {
    /// A guest connection to 564 through the loop, accepted, with Tversion done.
    pub(crate) fn p9_client(&mut self) -> P9Client {
        let mut g = GuestSock::new(self.next_port, P9_PORT);
        self.next_port += 1;
        self.guest_packet(&g.request());
        for p in self.host_packets(g.local) {
            g.take(&p);
        }
        assert!(g.established, "a connection to 564");
        let mut c = P9Client::new(g);
        c.version(self, 1 << 20).expect("Tversion");
        c
    }

    /// Turns the loop, keeping the host's packets, until the 9p jobs handed out have come back
    /// and a turn moves nothing, or `p9_wait` passes.
    pub(crate) fn p9_settle(&mut self) {
        let end = Instant::now() + self.p9_wait;
        loop {
            self.lp.turn(Some(TURN));
            let moved = self.keep_packets();
            if (!moved && self.lp.p9_in_flight() == 0) || Instant::now() >= end {
                return;
            }
        }
    }

    /// The host's packets into the inbox; whether there were any.
    fn keep_packets(&mut self) -> bool {
        let mut any = false;
        while let Some(p) = self.shared.take_to_guest() {
            let p = Pkt::parse(&p);
            self.inbox.entry(p.h.dst_port).or_default().push(p);
            any = true;
        }
        any
    }
}

impl P9Net for LoopRig {
    fn guest_packet(&mut self, pkt: &[u8]) {
        assert!(self.guest(pkt.to_vec()), "the from-guest queue took it");
        self.p9_settle();
    }

    fn host_packets(&mut self, port: u32) -> Vec<Pkt> {
        self.keep_packets();
        self.inbox.remove(&port).unwrap_or_default()
    }
}

/// A host, a clock of the test's own and the host's log lines.
pub(crate) struct Wire {
    pub host: VsockHost,
    pub now: Instant,
    pub lines: Arc<Mutex<Vec<String>>>,
}

impl Wire {
    /// A budget of 1 GiB, so only the tests of the budget meet it.
    pub(crate) fn new(limits: ChannelLimits) -> Wire {
        let (log, lines) = kept_log();
        let now = Instant::now();
        let mut host = VsockHost::new(&limits, log);
        host.set_budget(1 << 30, now);
        Wire { host, now, lines }
    }

    /// `pkt` into the host, then what the host sent.
    pub(crate) fn raw(&mut self, pkt: &[u8]) -> Vec<Pkt> {
        self.host.input(pkt, self.now);
        self.sent()
    }

    pub(crate) fn sent(&mut self) -> Vec<Pkt> {
        self.host
            .take_packets()
            .iter()
            .map(|p| Pkt::parse(p))
            .collect()
    }

    pub(crate) fn events(&mut self) -> Vec<Event> {
        self.host.take_events()
    }

    /// The clock moves on by `d` and the host's timers run: what the host sent.
    pub(crate) fn advance(&mut self, d: Duration) -> Vec<Pkt> {
        self.now += d;
        self.host.on_timer(self.now);
        self.sent()
    }

    pub(crate) fn log(&self) -> Vec<String> {
        self.lines.lock().unwrap().clone()
    }

    /// `g` connects to host port `g.peer` (listened on here unless it is) and the host accepts.
    pub(crate) fn accepted(&mut self, g: &mut GuestSock) -> ConnId {
        if let Err(e) = self.host.listen(g.peer) {
            assert_eq!(e.code, VsockCode::Eaddrinuse);
        }
        let sent = self.raw(&g.request());
        assert_eq!(ops(&sent), [OP_RESPONSE]);
        g.take(&sent[0]);
        assert!(g.established);
        assert_eq!(self.events(), [Event::Incoming(g.peer)]);
        self.host
            .accept(g.peer)
            .expect("a connection waits for accept")
    }
}

/// The byte count of a read that must find bytes.
pub(crate) fn read_len(w: &mut Wire, id: ConnId, max: usize) -> usize {
    match w.host.read(id, max, w.now) {
        Got::Bytes(b) => b.len(),
        other => panic!("read({id:?}, {max}) gave {other:?}"),
    }
}

/// One socket of the guest, with the counters Linux's virtio transport keeps.
pub(crate) struct GuestSock {
    pub local: u32,
    pub peer: u32,
    pub buf_alloc: u32,
    pub fwd_cnt: u32,
    pub tx_cnt: u32,
    pub peer_buf_alloc: u32,
    pub peer_fwd_cnt: u32,
    pub rx: Vec<u8>,
    pub established: bool,
    pub was_reset: bool,
    pub peer_shut: u32,
}

impl GuestSock {
    /// Guest port `local` to host port `peer`, with Linux's default buffer of 256 KiB.
    pub(crate) fn new(local: u32, peer: u32) -> GuestSock {
        GuestSock {
            local,
            peer,
            buf_alloc: 262_144,
            fwd_cnt: 0,
            tx_cnt: 0,
            peer_buf_alloc: 0,
            peer_fwd_cnt: 0,
            rx: Vec::new(),
            established: false,
            was_reset: false,
            peer_shut: 0,
        }
    }

    /// From 3:`local` to 2:`peer`, with this socket's `buf_alloc` and `fwd_cnt`.
    pub(crate) fn pkt(&self, op: u16, flags: u32, data: &[u8]) -> Vec<u8> {
        let h = Header {
            src_cid: GUEST_CID,
            dst_cid: HOST_CID,
            src_port: self.local,
            dst_port: self.peer,
            len: 0,
            kind: TYPE_STREAM,
            op,
            flags,
            buf_alloc: self.buf_alloc,
            fwd_cnt: self.fwd_cnt,
        };
        encode_packet(&h, data)
    }

    pub(crate) fn request(&self) -> Vec<u8> {
        self.pkt(OP_REQUEST, 0, &[])
    }

    /// One RW of `bytes`.
    pub(crate) fn data(&mut self, bytes: &[u8]) -> Vec<u8> {
        self.tx_cnt = self.tx_cnt.wrapping_add(bytes.len() as u32);
        self.pkt(OP_RW, 0, bytes)
    }

    /// What the host's last packet lets this socket send.
    pub(crate) fn credit(&self) -> u32 {
        self.peer_buf_alloc
            .saturating_sub(self.tx_cnt.wrapping_sub(self.peer_fwd_cnt))
    }

    /// A packet from the host for this socket: its counters, its bytes, its effect on the state.
    pub(crate) fn take(&mut self, p: &Pkt) {
        assert_eq!(
            (p.h.dst_port, p.h.src_port),
            (self.local, self.peer),
            "a packet for this socket"
        );
        self.peer_buf_alloc = p.h.buf_alloc;
        self.peer_fwd_cnt = p.h.fwd_cnt;
        match p.h.op {
            OP_RESPONSE => self.established = true,
            OP_RW => self.rx.extend_from_slice(&p.data),
            OP_RST => {
                self.established = false;
                self.was_reset = true;
            }
            OP_SHUTDOWN => self.peer_shut |= p.h.flags,
            _ => {}
        }
    }

    /// The guest's reader takes up to `n` bytes, which grows `fwd_cnt`.
    pub(crate) fn app_read(&mut self, n: usize) -> Vec<u8> {
        let n = n.min(self.rx.len());
        self.fwd_cnt = self.fwd_cnt.wrapping_add(n as u32);
        self.rx.drain(..n).collect()
    }
}

/// xorshift64*: a test's seeded numbers.
pub(crate) struct Rng(u64);

impl Rng {
    pub(crate) fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    /// A seed of its own for each run, to be named in the failure text.
    pub(crate) fn seed() -> u64 {
        RandomState::new().build_hasher().finish()
    }

    pub(crate) fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// Below `n` (0 when `n` is 0).
    pub(crate) fn below(&mut self, n: u64) -> u64 {
        self.next().checked_rem(n).unwrap_or(0)
    }
}
