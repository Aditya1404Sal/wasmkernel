// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The kwnet device of CPU 0: the queues between the CPU thread and the network thread, and the
//! answers of the four imports.
//!
//! Locking: a lock is held only for one queue operation, never across `wake_loop`, a control
//! wake or a copy of guest memory.

use std::collections::VecDeque;
use std::io;
use std::sync::atomic::{
    AtomicBool, AtomicU64,
    Ordering::{Acquire, Relaxed, Release},
};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::console::Control;
use crate::disk::Log;
use crate::mem::GuestMem;
use crate::netloop::{self, Loop, LoopHandle};
use crate::netpolicy::{Policy, host_addresses};
use crate::netroutes::FetchRoute;
use crate::netsni::NamePolicy;
use crate::netstack::{DEFAULT_MAC, MAX_FRAME, Output, StackConfig, StackStats};
use crate::netwisp::WispUrl;

/// The kernel's IRQ bit for the network device: raised once per frame, as Node does.
pub(crate) const IRQ_NET: u32 = 1 << 2;
/// Frames the guest can have queued for the network thread.
pub(crate) const SEND_QUEUE: usize = 512;
/// Linux's EFAULT, which the kernel's driver reads.
const EFAULT: i64 = 14;

/// Where the guest's connections, flows and lookups go.
#[derive(Clone, Debug, PartialEq)]
pub enum NetBackendKind {
    /// The host's own sockets and resolver.
    Direct,
    /// A Wisp v1 server at this `ws://` or `wss://` URL (`http://` and `https://` stand for them).
    Wisp(String),
    /// No host network: only the routes. Other names are NXDOMAIN, other connections are
    /// refused, and there is no UDP.
    NoHost,
    /// No host: see `netloop::NullBackend`.
    #[cfg(test)]
    Null(crate::netloop::Probe),
}

impl NetBackendKind {
    /// The Wisp backend at `url` when the backend can use it: `ws://` or `wss://` (or `http://`,
    /// `https://`) with a host and a port up to 65535.
    pub fn wisp(url: &str) -> Option<NetBackendKind> {
        WispUrl::parse(url).map(|_| NetBackendKind::Wisp(url.to_string()))
    }
}

/// The guest's network device.
#[derive(Clone, Debug, PartialEq)]
pub struct Net {
    pub backend: NetBackendKind,
    pub policy: Policy,
    /// Handed to the guest by DHCP when set.
    pub mtu: Option<u16>,
    /// What `wasm_driver_net_init` gives the guest.
    pub mac: [u8; 6],
    /// Names the host answers on port 80 (Node's fetchRoutes), in address order: the first is
    /// 198.51.100.1. A handler that calls the machine holds a `WeakMachine`.
    pub routes: Vec<(String, FetchRoute)>,
    /// Asked before each guest connection, UDP flow or DNS lookup leaves the host (Node's
    /// policyBackend, which does not ask for lookups); routed names' port 80 never reaches it.
    /// A `decide` that calls the machine holds a `WeakMachine`.
    pub name_policy: Option<NamePolicy>,
}

impl Net {
    /// `backend` under `policy` (a tenant's: `Policy::closed()` and its caps), with the default
    /// MAC and no MTU, routes or name policy. Over Wisp, loopback is the server's: it is cleared.
    pub fn new(backend: NetBackendKind, mut policy: Policy) -> Net {
        policy.host_loopback &= !matches!(backend, NetBackendKind::Wisp(_));
        Net {
            backend,
            policy,
            mtu: None,
            mac: DEFAULT_MAC,
            routes: Vec::new(),
            name_policy: None,
        }
    }

    /// The CLI's network: Node's open policy (10.0.2.2 is not the host's loopback through Wisp)
    /// and the default MAC.
    pub fn cli(backend: NetBackendKind, mtu: Option<u16>) -> Net {
        Net {
            mtu,
            ..Net::new(backend, Policy::open())
        }
    }
}

/// The device CPU 0 serves: the network thread starts at the first `init` and stops when the
/// device is dropped (`LoopHandle`'s drop).
pub(crate) struct NetDevice {
    cfg: Option<Net>,
    control: Arc<Control>,
    log: Log,
    running: Option<(Arc<NetShared>, LoopHandle)>,
    /// The MAC the guest's driver got: set by `init` or `restore`.
    mac: Option<[u8; 6]>,
}

impl NetDevice {
    pub(crate) fn new(cfg: Option<Net>, control: Arc<Control>, log: Log) -> NetDevice {
        NetDevice {
            cfg,
            control,
            log,
            running: None,
            mac: None,
        }
    }

    /// Writes the MAC at `mac_ptr` and starts the network thread once: 0. Without a network, or
    /// when it cannot start, -1; a MAC outside memory, -EFAULT.
    pub(crate) fn init(&mut self, m: &mut GuestMem, mac_ptr: u64) -> i64 {
        let Some(cfg) = &self.cfg else {
            return -1;
        };
        let Ok(dst) = m.get_mut(mac_ptr, 6) else {
            return -EFAULT;
        };
        dst.copy_from_slice(&cfg.mac);
        if self.running.is_none() {
            match start_loop(cfg, &self.control, &self.log) {
                Ok(r) => self.running = Some(r),
                Err(e) => {
                    (self.log)(&format!("[host] net: cannot start the network: {e}"));
                    return -1;
                }
            }
        }
        self.mac = Some(cfg.mac);
        0
    }

    fn shared(&self) -> Option<&NetShared> {
        self.running.as_ref().map(|(s, _)| &**s)
    }

    /// `len`; before `init` the frame is dropped uncounted.
    pub(crate) fn send(&self, m: &GuestMem, buf: u64, len: i64) -> i64 {
        self.shared().map_or(len, |s| s.send(m, buf, len))
    }

    pub(crate) fn rx_len(&self) -> i64 {
        self.shared().map_or(0, NetShared::rx_len)
    }

    pub(crate) fn recv(&self, m: &mut GuestMem, buf: u64, max: i64) -> i64 {
        self.shared().map_or(0, |s| s.recv(m, buf, max))
    }

    /// A frame came since the last call: the guest's bit 2.
    pub(crate) fn take_irq(&self) -> bool {
        self.shared().is_some_and(NetShared::take_irq)
    }

    /// The machine has a network.
    pub(crate) fn present(&self) -> bool {
        self.cfg.is_some()
    }

    /// The MAC the driver was given, or None before its init.
    pub(crate) fn state(&self) -> Option<[u8; 6]> {
        self.mac
    }

    /// Frames wait for the guest.
    pub(crate) fn rx_pending(&self) -> bool {
        self.rx_len() > 0
    }

    /// As `init` for a restored kernel, which never calls it again: the saved MAC, then the loop.
    pub(crate) fn restore(&mut self, mac: [u8; 6]) {
        let Some(cfg) = &self.cfg else {
            return;
        };
        if self.running.is_none() {
            let cfg = Net { mac, ..cfg.clone() };
            match start_loop(&cfg, &self.control, &self.log) {
                Ok(r) => self.running = Some(r),
                Err(e) => {
                    (self.log)(&format!("[host] net: cannot start the network: {e}"));
                    return;
                }
            }
        }
        self.mac = Some(mac);
    }

    /// None without a network; zeros before `init`.
    pub(crate) fn stats(&self) -> Option<NetStats> {
        self.cfg.as_ref()?;
        Some(
            self.shared()
                .map_or_else(NetStats::default, NetShared::stats),
        )
    }
}

/// The loop of `cfg`, running: the host's addresses join the policy's denials when it asks.
fn start_loop(
    cfg: &Net,
    control: &Arc<Control>,
    log: &Log,
) -> io::Result<(Arc<NetShared>, LoopHandle)> {
    let policy = cfg.policy.clone().with_host_addresses(&host_addresses());
    let stack = StackConfig {
        mac: cfg.mac,
        mtu: cfg.mtu,
        policy: policy.clone(),
        seed: seed(),
    };
    // The backends check what a name resolves to against the stack's policy.
    let net = Net {
        policy,
        ..cfg.clone()
    };
    let (lp, shared) = Loop::new(stack, control.clone(), &net, log.clone())?;
    Ok((shared, netloop::start(lp)?))
}

/// The TCP initial sequence numbers' seed: random, else the clock.
fn seed() -> u64 {
    let mut b = [0u8; 8];
    if crate::entropy::fill(&mut b).is_ok() {
        return u64::from_ne_bytes(b);
    }
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos() as u64)
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct NetStats {
    pub frames_out: u64,
    pub frames_in: u64,
    pub dropped: u64,
    pub tcp: u64,
    pub udp: u64,
}

struct Rx {
    frames: VecDeque<Vec<u8>>,
    bytes: usize,
    cap: usize,
    /// The stack holds TCP back until the queue drains.
    starved: bool,
}

pub(crate) struct NetShared {
    tx: Mutex<VecDeque<Vec<u8>>>,
    rx: Mutex<Rx>,
    room: AtomicBool,
    /// A frame came since `take_irq`.
    irq: AtomicBool,
    frames_out: AtomicU64,
    frames_in: AtomicU64,
    dropped: AtomicU64,
    tcp: AtomicU64,
    udp: AtomicU64,
    control: Arc<Control>,
    wake_loop: Box<dyn Fn() + Send + Sync>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl NetShared {
    pub(crate) fn new(
        control: Arc<Control>,
        rx_cap: usize,
        wake_loop: Box<dyn Fn() + Send + Sync>,
    ) -> Arc<NetShared> {
        Arc::new(NetShared {
            tx: Mutex::new(VecDeque::new()),
            rx: Mutex::new(Rx {
                frames: VecDeque::new(),
                bytes: 0,
                cap: rx_cap,
                starved: false,
            }),
            room: AtomicBool::new(false),
            irq: AtomicBool::new(false),
            frames_out: AtomicU64::new(0),
            frames_in: AtomicU64::new(0),
            dropped: AtomicU64::new(0),
            tcp: AtomicU64::new(0),
            udp: AtomicU64::new(0),
            control,
            wake_loop,
        })
    }

    fn drop_one(&self) {
        self.dropped.fetch_add(1, Relaxed);
    }

    /// The guest sent `len` bytes at `buf`; always `len`, as the kernel expects.
    pub(crate) fn send(&self, m: &GuestMem, buf: u64, len: i64) -> i64 {
        self.frames_out.fetch_add(1, Relaxed);
        let frame = usize::try_from(len)
            .ok()
            .filter(|&n| n <= MAX_FRAME)
            .and_then(|n| m.get(buf, n as u64).ok());
        match frame {
            Some(f) => {
                self.queue_tx(f.to_vec());
            }
            None => self.drop_one(),
        }
        len
    }

    /// False: the send queue is full and the frame is dropped.
    pub(crate) fn queue_tx(&self, frame: Vec<u8>) -> bool {
        let was_empty = {
            let mut q = lock(&self.tx);
            if q.len() >= SEND_QUEUE {
                drop(q);
                self.drop_one();
                return false;
            }
            q.push_back(frame);
            q.len() == 1
        };
        if was_empty {
            (self.wake_loop)();
        }
        true
    }

    pub(crate) fn take_tx(&self) -> Vec<Vec<u8>> {
        lock(&self.tx).drain(..).collect()
    }

    pub(crate) fn rx_len(&self) -> i64 {
        lock(&self.rx).frames.front().map_or(0, |f| f.len() as i64)
    }

    /// Takes the first frame into `buf`; its length. `buf` 0 drops it; a fault drops it and
    /// returns 0.
    pub(crate) fn recv(&self, m: &mut GuestMem, buf: u64, max: i64) -> i64 {
        let Some(frame) = self.take_rx() else {
            return 0;
        };
        let len = frame.len();
        if buf == 0 {
            self.drop_one();
            return len as i64;
        }
        let n = usize::try_from(max).unwrap_or(0).min(len);
        match m.get_mut(buf, n as u64) {
            Ok(dst) => {
                dst.copy_from_slice(&frame[..n]);
                self.frames_in.fetch_add(1, Relaxed);
                len as i64
            }
            Err(_) => {
                self.drop_one();
                0
            }
        }
    }

    pub(crate) fn take_rx(&self) -> Option<Vec<u8>> {
        let (frame, room) = {
            let mut q = lock(&self.rx);
            let frame = q.frames.pop_front()?;
            q.bytes -= frame.len();
            let room = q.starved && q.bytes <= q.cap / 4 * 3;
            if room {
                q.starved = false;
            }
            (frame, room)
        };
        if room {
            self.room.store(true, Release);
            (self.wake_loop)();
        }
        Some(frame)
    }

    /// A frame came since the last call. Frames already raised do not raise bit 2 again, so a
    /// guest that leaves them queued (eth0 down) is not woken for them.
    pub(crate) fn take_irq(&self) -> bool {
        self.irq.swap(false, Acquire)
    }

    /// A room wake came since the last call.
    pub(crate) fn take_room(&self) -> bool {
        self.room.swap(false, Acquire)
    }

    pub(crate) fn output(&self) -> RxOut<'_> {
        RxOut(self)
    }

    pub(crate) fn publish(&self, s: &StackStats) {
        self.tcp.store(s.tcp_opened, Relaxed);
        self.udp.store(s.udp_opened, Relaxed);
    }

    pub(crate) fn stats(&self) -> NetStats {
        NetStats {
            frames_out: self.frames_out.load(Relaxed),
            frames_in: self.frames_in.load(Relaxed),
            dropped: self.dropped.load(Relaxed),
            tcp: self.tcp.load(Relaxed),
            udp: self.udp.load(Relaxed),
        }
    }
}

/// The receive queue as the stack's `Output`.
pub(crate) struct RxOut<'a>(&'a NetShared);

impl Output for RxOut<'_> {
    fn push(&mut self, frame: Vec<u8>) -> bool {
        let was_empty = {
            let mut q = lock(&self.0.rx);
            if q.bytes + frame.len() > q.cap {
                drop(q);
                self.0.drop_one();
                return false;
            }
            q.bytes += frame.len();
            q.frames.push_back(frame);
            q.frames.len() == 1
        };
        self.0.irq.store(true, Release);
        if was_empty {
            self.0.control.wake_net();
        }
        true
    }

    fn fits(&self, len: usize) -> bool {
        let q = lock(&self.0.rx);
        q.bytes + len <= q.cap
    }

    fn want_room(&mut self) {
        // The queue may have drained since `fits`; then the room is there now.
        let room = {
            let mut q = lock(&self.0.rx);
            let room = q.bytes <= q.cap / 4 * 3;
            if !room {
                q.starved = true;
            }
            room
        };
        if room {
            self.0.room.store(true, Release);
            (self.0.wake_loop)();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::console::Wake;
    use crate::netloop::Probe;
    use std::sync::atomic::AtomicUsize;
    use std::time::{Duration, Instant};

    const MEM: usize = 128 * 1024;

    fn shared(cap: usize) -> (Arc<NetShared>, Arc<Control>, Arc<AtomicUsize>) {
        let ctl = Control::new();
        let wakes = Arc::new(AtomicUsize::new(0));
        let w = wakes.clone();
        let n = NetShared::new(
            ctl.clone(),
            cap,
            Box::new(move || {
                w.fetch_add(1, Relaxed);
            }),
        );
        (n, ctl, wakes)
    }

    #[test]
    fn new_takes_the_policy_and_cli_stays_nodes_open_preset() {
        let n = Net::new(NetBackendKind::Direct, Policy::closed());
        assert_eq!(
            (n.policy, n.mtu, n.mac),
            (Policy::closed(), None, DEFAULT_MAC)
        );
        assert!(n.routes.is_empty() && n.name_policy.is_none());
        let cli = Net::cli(NetBackendKind::Direct, Some(1400));
        assert_eq!(
            (cli.policy, cli.mtu, cli.mac),
            (Policy::open(), Some(1400), DEFAULT_MAC)
        );
        let wisp = Net::cli(NetBackendKind::Wisp("ws://h:1".into()), None);
        assert!(!wisp.policy.host_loopback);
        let wisp = Net::new(NetBackendKind::Wisp("ws://h:1".into()), Policy::open());
        assert!(!wisp.policy.host_loopback, "the server's loopback");
    }

    #[test]
    fn the_device_answers_without_a_network_and_before_init() {
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        let log: Log = Arc::new(|_: &str| {});
        let mut none = NetDevice::new(None, Control::new(), log.clone());
        assert_eq!(none.init(&mut m, 0x1000), -1);
        assert!(m.get(0x1000, 6).unwrap().iter().all(|&b| b == 0));
        assert_eq!(none.stats(), None);
        let net = Net::cli(NetBackendKind::Null(Probe::default()), None);
        let dev = NetDevice::new(Some(net), Control::new(), log);
        assert_eq!(dev.send(&m, 0x1000, 60), 60);
        assert_eq!((dev.rx_len(), dev.recv(&mut m, 0x1000, 60)), (0, 0));
        assert!(!dev.take_irq());
        assert_eq!(dev.stats(), Some(NetStats::default()));
    }

    fn null_net(mac: [u8; 6]) -> Net {
        let mut net = Net::cli(NetBackendKind::Null(Probe::default()), None);
        net.mac = mac;
        net
    }

    fn until(what: &str, f: impl Fn() -> bool) {
        let t = Instant::now();
        while !f() {
            assert!(t.elapsed() < Duration::from_secs(5), "never: {what}");
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    #[test]
    fn net_state_is_none_before_init_and_the_mac_after() {
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        let log: Log = Arc::new(|_: &str| {});
        let none = NetDevice::new(None, Control::new(), log.clone());
        assert_eq!(none.state(), None);
        let mac = [2, 3, 4, 5, 6, 7];
        let mut dev = NetDevice::new(Some(null_net(mac)), Control::new(), log);
        assert_eq!(dev.state(), None, "the driver has not started");
        assert_eq!(dev.init(&mut m, 0x1000), 0);
        assert_eq!(dev.state(), Some(mac));
    }

    #[test]
    fn net_restore_starts_the_loop() {
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        let log: Log = Arc::new(|_: &str| {});
        let mut dev = NetDevice::new(Some(null_net(DEFAULT_MAC)), Control::new(), log);
        let mac = [2, 0, 0, 0, 0, 9];
        dev.restore(mac);
        assert_eq!(dev.state(), Some(mac), "the saved mac, not the option's");
        let ask = crate::nettest::arp_request(std::net::Ipv4Addr::new(10, 0, 2, 2));
        bytes_to(&mut m, 0x2000, &ask);
        assert_eq!(dev.send(&m, 0x2000, ask.len() as i64), ask.len() as i64);
        until("the stack answers", || dev.rx_pending());
    }

    fn bytes_to(m: &mut GuestMem, at: u64, b: &[u8]) {
        m.get_mut(at, b.len() as u64).unwrap().copy_from_slice(b);
    }

    #[test]
    fn rx_pending_follows_the_queue() {
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        let log: Log = Arc::new(|_: &str| {});
        let mut dev = NetDevice::new(Some(null_net(DEFAULT_MAC)), Control::new(), log);
        assert!(!dev.rx_pending(), "before init");
        dev.restore(DEFAULT_MAC);
        assert!(!dev.rx_pending());
        let ask = crate::nettest::arp_request(std::net::Ipv4Addr::new(10, 0, 2, 2));
        bytes_to(&mut m, 0x2000, &ask);
        dev.send(&m, 0x2000, ask.len() as i64);
        until("a frame is queued", || dev.rx_pending());
        let n = dev.rx_len();
        assert_eq!(dev.recv(&mut m, 0x3000, 2048), n);
        assert!(!dev.rx_pending(), "drained");
    }

    #[test]
    fn the_cli_network_is_open_with_the_host_loopback_but_through_wisp() {
        let direct = Net::cli(NetBackendKind::Direct, Some(1400));
        assert_eq!((direct.mtu, direct.mac), (Some(1400), DEFAULT_MAC));
        assert_eq!(direct.policy, Policy::open());
        let wisp = Net::cli(NetBackendKind::Wisp("wss://example.com/".into()), None);
        assert_eq!(
            wisp.policy,
            Policy {
                host_loopback: false,
                ..Policy::open()
            }
        );
    }

    #[test]
    fn send_takes_frames_up_to_the_maximum() {
        let (n, _, wakes) = shared(1000);
        let mut bytes = vec![0u8; MEM];
        let m = GuestMem::new(&mut bytes);
        assert_eq!(n.send(&m, 0, MAX_FRAME as i64), MAX_FRAME as i64);
        assert_eq!(n.send(&m, 0, MAX_FRAME as i64 + 1), MAX_FRAME as i64 + 1);
        assert_eq!(n.send(&m, 0, -1), -1);
        assert_eq!(n.send(&m, MEM as u64 - 10, 100), 100);
        assert_eq!(wakes.load(Relaxed), 1);
        let q = n.take_tx();
        assert_eq!(q.len(), 1);
        assert_eq!(q[0].len(), MAX_FRAME);
        let s = n.stats();
        assert_eq!((s.frames_out, s.dropped), (4, 3));
    }

    #[test]
    fn the_send_queue_holds_512_frames() {
        let (n, _, wakes) = shared(1000);
        let mut bytes = vec![0u8; MEM];
        let m = GuestMem::new(&mut bytes);
        for _ in 0..513 {
            n.send(&m, 0, 60);
        }
        assert_eq!(n.take_tx().len(), 512);
        assert_eq!(n.stats().dropped, 1);
        assert_eq!(wakes.load(Relaxed), 1);
        n.send(&m, 0, 60);
        assert_eq!(wakes.load(Relaxed), 2);
    }

    fn two_frames(n: &NetShared) {
        let mut o = n.output();
        assert!(o.push((1..=60).collect()));
        assert!(o.push(vec![7; 42]));
    }

    #[test]
    fn each_accepted_frame_raises_the_irq_once() {
        let (n, _, _) = shared(1000);
        assert!(!n.take_irq());
        two_frames(&n);
        assert!(n.take_irq());
        assert!(!n.take_irq(), "queued frames raise it only once");
        assert!(!n.output().push(vec![0; 1000]), "over the cap");
        assert!(!n.take_irq(), "a dropped frame raises nothing");
        assert!(n.output().push(vec![0; 10]));
        assert!(n.take_irq());
    }

    #[test]
    fn recv_copies_at_most_max_and_returns_the_length() {
        let (n, _, _) = shared(1000);
        two_frames(&n);
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        assert_eq!(n.rx_len(), 60);
        assert_eq!(n.recv(&mut m, 0x1000, 10), 60);
        assert_eq!(
            m.get(0x1000, 10).unwrap(),
            &(1..=10).collect::<Vec<u8>>()[..]
        );
        assert_eq!(m.get(0x100a, 1).unwrap(), &[0]);
        assert_eq!(n.rx_len(), 42);
        assert_eq!(n.recv(&mut m, 0x2000, 100), 42);
        assert_eq!(m.get(0x2000, 42).unwrap(), &[7; 42][..]);
        assert_eq!(n.rx_len(), 0);
        assert_eq!(n.recv(&mut m, 0x2000, 100), 0);
        assert_eq!(n.stats().frames_in, 2);
    }

    #[test]
    fn recv_0_0_drops_a_frame() {
        let (n, _, _) = shared(1000);
        two_frames(&n);
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        assert_eq!(n.recv(&mut m, 0, 0), 60);
        assert!(m.get(0, MEM as u64).unwrap().iter().all(|&b| b == 0));
        let s = n.stats();
        assert_eq!((s.dropped, s.frames_in), (1, 0));
    }

    #[test]
    fn recv_into_memory_that_faults_drops_the_frame() {
        let (n, _, _) = shared(1000);
        assert!(n.output().push(vec![9; 60]));
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        assert_eq!(n.recv(&mut m, MEM as u64 - 4, 100), 0);
        assert_eq!(n.stats().dropped, 1);
        assert_eq!(n.rx_len(), 0);
    }

    #[test]
    fn the_receive_queue_is_capped_in_bytes() {
        let (n, _, _) = shared(1000);
        let mut o = n.output();
        assert!(o.push(vec![0; 600]));
        assert!(!o.push(vec![0; 600]));
        assert!(o.fits(400));
        assert!(!o.fits(401));
        assert_eq!(n.stats().dropped, 1);
    }

    #[test]
    fn a_frame_into_an_empty_queue_wakes_the_idle_wait() {
        let (n, ctl, _) = shared(1000);
        let t = Instant::now();
        let waiter = {
            let c = ctl.clone();
            std::thread::spawn(move || c.wait_idle(Some(Duration::from_secs(5))))
        };
        std::thread::sleep(Duration::from_millis(50));
        assert!(n.output().push(vec![1; 60]));
        assert_eq!(waiter.join().unwrap(), Wake::Net);
        assert!(t.elapsed() < Duration::from_secs(1));
        assert!(n.output().push(vec![1; 60]));
        assert_eq!(
            ctl.wait_idle(Some(Duration::from_millis(10))),
            Wake::Timeout
        );
    }

    #[test]
    fn taking_frames_wakes_a_stack_that_waits_for_room() {
        let (n, _, wakes) = shared(1000);
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        let mut o = n.output();
        assert!(o.push(vec![0; 900]));
        o.want_room();
        assert_eq!(n.recv(&mut m, 0x1000, 2000), 900);
        assert_eq!(wakes.load(Relaxed), 1);
        assert!(n.take_room());
        assert!(!n.take_room());
        assert!(n.output().push(vec![0; 900]));
        assert_eq!(n.recv(&mut m, 0x1000, 2000), 900);
        assert_eq!(wakes.load(Relaxed), 1);
    }

    #[test]
    fn a_stack_that_asks_after_the_queue_drained_gets_its_room_at_once() {
        let (n, _, wakes) = shared(1000);
        let mut bytes = vec![0u8; MEM];
        let mut m = GuestMem::new(&mut bytes);
        assert!(n.output().push(vec![0; 900]));
        assert!(!n.output().fits(200));
        assert_eq!(n.recv(&mut m, 0x1000, 2000), 900);
        assert_eq!(wakes.load(Relaxed), 0);
        n.output().want_room();
        assert!(n.take_room());
        assert_eq!(wakes.load(Relaxed), 1);
    }

    #[test]
    fn the_room_wake_comes_at_three_quarters_of_the_cap() {
        for (first, left, woke) in [(249, 751, 0), (250, 750, 1)] {
            let (n, _, wakes) = shared(1000);
            let mut bytes = vec![0u8; MEM];
            let mut m = GuestMem::new(&mut bytes);
            assert!(n.output().push(vec![0; first]));
            assert!(n.output().push(vec![0; left]));
            n.output().want_room();
            assert_eq!(n.recv(&mut m, 0x1000, 2000), first as i64);
            assert_eq!(wakes.load(Relaxed), woke, "left {left}");
            assert_eq!(n.take_room(), woke == 1);
        }
    }
}
