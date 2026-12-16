// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The kwvsock device's two packet queues between the CPU thread and the channel thread, and the
//! answers of its five imports. A lock is held for one queue operation, never across a wake.

use std::collections::{HashSet, VecDeque};
use std::net::SocketAddr;
use std::sync::atomic::{
    AtomicBool, AtomicU64,
    Ordering::{AcqRel, Acquire, Relaxed, Release},
};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use crate::chanloop::{ChanApi, Request};
use crate::commands::CommandSpec;
use crate::console::Control;
use crate::limits::ChannelLimits;
use crate::mem::GuestMem;
use crate::mounts::MountSpec;
use crate::stream::{Completer, oneshot};
use crate::vsockhost::{HEADER, HostStats, MAX_PAYLOAD};
use crate::wasiexec::WasiOptions;

/// The kernel's IRQ bit for kwvsock.
pub(crate) const IRQ_VSOCK: u32 = 1 << 6;
// Linux's errno values, which the kernel's driver reads.
const EAGAIN: i32 = 11;
const EFAULT: i32 = 14;
const ENODEV: i32 = 19;
const EINVAL: i32 = 22;
/// How long CPU 0 waits for the channel thread's answer at a snapshot or a restore (S4).
pub(crate) const CHANNEL_WAIT: Duration = Duration::from_secs(2);
/// A snapshot or a restore whose channel thread did not answer within `CHANNEL_WAIT`.
pub(crate) const NO_ANSWER: &str = "snapshot: the guest channel did not answer";

/// A host TCP address whose connections go to a guest vsock port.
#[derive(Clone, Debug, PartialEq)]
pub struct ForwardSpec {
    pub host: SocketAddr,
    pub guest_port: u16,
}

/// The guest channel's device: its bounds, its port forwards, and the clock hook's switch.
#[derive(Clone, Debug, PartialEq)]
pub struct Vsock {
    pub limits: ChannelLimits,
    pub forwards: Vec<ForwardSpec>,
    /// The machine's own mounts: made before the kernel runs; exec, spawn and connect wait for
    /// them. An `Fs` that calls the machine holds a `WeakMachine`.
    pub mounts: Vec<MountSpec>,
    /// The machine's own host commands: linked in the guest before the kernel's first exec,
    /// spawn or connect runs (after the mounts). A handler that calls the machine holds a
    /// `WeakMachine`.
    pub commands: Vec<CommandSpec>,
    /// Serves the guest's WASI programs from boot (the CLI's `--wasi`).
    pub wasi: Option<WasiOptions>,
    /// `clock_time_get` raises bit 6 when a raise waits (design M4).
    pub clock_hook: bool,
}

impl Vsock {
    /// The CLI's: the open limits, no forwards, the hook on.
    pub fn cli() -> Vsock {
        Vsock {
            limits: ChannelLimits::open(),
            forwards: Vec::new(),
            mounts: Vec::new(),
            commands: Vec::new(),
            wasi: None,
            clock_hook: true,
        }
    }

    /// The library's default: the closed limits, no forwards, the hook on.
    pub fn closed() -> Vsock {
        Vsock {
            limits: ChannelLimits::closed(),
            ..Vsock::cli()
        }
    }

    /// `UNKERNEL_VSOCK_CLOCK_HOOK=0`, read through `read`, turns the hook off; any other value
    /// counts as unset.
    pub fn with_env(self, read: impl Fn(&str) -> Option<String>) -> Vsock {
        let off = read("UNKERNEL_VSOCK_CLOCK_HOOK").as_deref() == Some("0");
        Vsock {
            clock_hook: self.clock_hook && !off,
            ..self
        }
    }
}

impl Default for Vsock {
    fn default() -> Vsock {
        Vsock::closed()
    }
}

/// The device CPU 0 serves: the channel's queues, or none (`--no-vsock`).
pub(crate) struct VsockDevice {
    shared: Option<Arc<VsockShared>>,
    hook: bool,
    /// `(guest_cid, rx_max)` of the driver's init, which a snapshot keeps.
    probed: Option<(u32, u32)>,
    /// The channel thread's API: a snapshot's `SaveState`, a restore's `RestoreState`.
    chan: Option<ChanApi>,
    /// A restore's given mounts, which its `RestoreState` takes.
    given: Vec<MountSpec>,
}

impl VsockDevice {
    pub(crate) fn new(shared: Option<Arc<VsockShared>>, clock_hook: bool) -> VsockDevice {
        VsockDevice {
            shared,
            hook: clock_hook,
            probed: None,
            chan: None,
            given: Vec::new(),
        }
    }

    /// The device with its channel thread's API and, at a restore, the given mounts.
    pub(crate) fn with_channel(self, chan: Option<ChanApi>, given: Vec<MountSpec>) -> VsockDevice {
        VsockDevice {
            chan,
            given,
            ..self
        }
    }

    /// Sends the request `make` builds to the channel thread and waits at most `CHANNEL_WAIT`
    /// for its answer: None without the channel, or without an answer (S4).
    pub(crate) fn ask<T>(&self, make: impl FnOnce(Completer<T>) -> Request) -> Option<T> {
        let api = self.chan.as_ref()?;
        let (done, answer) = oneshot();
        if !api.try_send(make(done)) {
            return None;
        }
        answer.take(Some(CHANNEL_WAIT))?.ok()
    }

    /// Has a channel thread to ask.
    pub(crate) fn has_channel(&self) -> bool {
        self.chan.is_some()
    }

    /// A restore's step 12 for the channel: the saved mounts served again on their connections,
    /// the given ones the snapshot lacks mounted as at a boot, and the keep set filled.
    pub(crate) fn restore_channel(
        &mut self,
        mounts: Option<serde_json::Value>,
    ) -> Result<(), String> {
        if !self.has_channel() {
            return Ok(());
        }
        let given = std::mem::take(&mut self.given);
        let asked = self.ask(|done| Request::RestoreState {
            mounts,
            given,
            done,
        });
        match asked {
            None => Err(NO_ANSWER.to_string()),
            Some(Err(why)) => Err(format!("snapshot: host file systems: {why}")),
            Some(Ok(pairs)) => {
                if let Some(s) = &self.shared {
                    s.keep.set(pairs);
                }
                Ok(())
            }
        }
    }

    /// A JIT reset's keep set: every connection the host has not closed (`KeepAll`), so kwvsock
    /// resets none. False when the channel did not answer: the set is then empty.
    pub(crate) fn keep_all(&self) -> bool {
        let Some(s) = self.shared.as_ref().filter(|_| self.has_channel()) else {
            return true;
        };
        let pairs = self.ask(Request::KeepAll);
        let answered = pairs.is_some();
        s.keep.set(pairs.unwrap_or_default());
        answered
    }

    /// What keeps a snapshot now (Node's `blocker()`'s first part): packets queued either way.
    /// A guest packet the channel thread has not taken would be lost to a kept connection.
    pub(crate) fn blocker(&self) -> Option<&'static str> {
        let s = self.shared.as_ref()?;
        (s.rx_len() != 0 || s.guest_packets_waiting()).then_some("vsock packets")
    }

    /// 0; -ENODEV without the device, so the kernel registers no transport.
    pub(crate) fn init(&mut self, guest_cid: i32, rx_max: i32) -> i32 {
        let Some(s) = &self.shared else {
            return -ENODEV;
        };
        self.probed = Some((guest_cid as u32, rx_max as u32));
        s.init(guest_cid, rx_max)
    }

    /// A restored kernel's driver never calls init again: the saved values, given to the
    /// channel loop as init gives them (Node's `restoreState`).
    pub(crate) fn restore(&mut self, guest_cid: u32, rx_max: u32) {
        if let Some(s) = &self.shared {
            self.probed = Some((guest_cid, rx_max));
            s.init(guest_cid as i32, rx_max as i32);
        }
    }

    /// What a snapshot keeps (Node's `{guestCid, rxMax}`): None without the device, null before
    /// the driver's init.
    pub(crate) fn state(&self) -> Option<serde_json::Value> {
        self.shared.as_ref()?;
        Some(match self.probed {
            Some((cid, rx)) => serde_json::json!({"guestCid": cid, "rxMax": rx}),
            None => serde_json::Value::Null,
        })
    }

    pub(crate) fn send(&self, m: &GuestMem, hdr: u64, data: u64, len: i32) -> i32 {
        self.shared
            .as_ref()
            .map_or(-ENODEV, |s| s.send(m, hdr, data, len))
    }

    pub(crate) fn rx_len(&self) -> i32 {
        self.shared.as_ref().map_or(0, |s| s.rx_len())
    }

    pub(crate) fn recv(&self, m: &mut GuestMem, buf: u64, max: i32) -> i32 {
        self.shared.as_ref().map_or(0, |s| s.recv(m, buf, max))
    }

    pub(crate) fn keep(&self, guest_port: i32, host_port: i32) -> i32 {
        self.shared
            .as_ref()
            .map_or(0, |s| s.keep(guest_port, host_port))
    }

    /// Bit 6 is owed; the caller raises it.
    pub(crate) fn take_irq(&self) -> bool {
        self.shared.as_ref().is_some_and(|s| s.take_irq())
    }

    /// The hook is on and a raise waits: one atomic load.
    pub(crate) fn hook_pending(&self) -> bool {
        self.hook && self.shared.as_ref().is_some_and(|s| s.irq_pending())
    }

    /// None without the device.
    pub(crate) fn stats(&self) -> Option<VsockDeviceStats> {
        self.shared.as_ref().map(|s| s.stats())
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct VsockDeviceStats {
    pub packets_out: u64,
    pub packets_in: u64,
    pub refused: u64,
    pub dropped: u64,
    pub connections: u64,
}

struct FromGuest {
    packets: VecDeque<Vec<u8>>,
    bytes: usize,
    cap: usize,
    /// A send was answered -EAGAIN: bit 6 follows the room.
    refused: bool,
    closed: bool,
}

struct ToGuest {
    packets: VecDeque<Vec<u8>>,
    bytes: usize,
    cap: usize,
    /// The loop waits for room.
    starved: bool,
    closed: bool,
}

/// The connections a restored kernel keeps, as (guest port, host port); it resets the others.
#[derive(Default)]
pub(crate) struct KeepSet(Mutex<HashSet<(u32, u32)>>);

impl KeepSet {
    /// Replaces the set.
    pub(crate) fn set(&self, pairs: Vec<(u32, u32)>) {
        *lock(&self.0) = pairs.into_iter().collect();
    }

    pub(crate) fn keeps(&self, guest: u32, host: u32) -> bool {
        lock(&self.0).contains(&(guest, host))
    }
}

pub(crate) struct VsockShared {
    /// `wasm_driver_vsock_keep`'s answers: empty until a restore fills it.
    pub(crate) keep: KeepSet,
    from_guest: Mutex<FromGuest>,
    to_guest: Mutex<ToGuest>,
    /// Bit 6 is owed: a packet came, or room after a refusal, since `take_irq`.
    irq: AtomicBool,
    room: AtomicBool,
    init: Mutex<Option<(u32, u32)>>,
    packets_out: AtomicU64,
    packets_in: AtomicU64,
    refused: AtomicU64,
    dropped: AtomicU64,
    connections: AtomicU64,
    control: Arc<Control>,
    wake_loop: Box<dyn Fn() + Send + Sync>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl VsockShared {
    pub(crate) fn new(
        control: Arc<Control>,
        limits: &ChannelLimits,
        wake_loop: Box<dyn Fn() + Send + Sync>,
    ) -> Arc<VsockShared> {
        Arc::new(VsockShared {
            keep: KeepSet::default(),
            from_guest: Mutex::new(FromGuest {
                packets: VecDeque::new(),
                bytes: 0,
                cap: limits.from_guest_queue,
                refused: false,
                closed: false,
            }),
            to_guest: Mutex::new(ToGuest {
                packets: VecDeque::new(),
                bytes: 0,
                cap: limits.to_guest_queue,
                starved: false,
                closed: false,
            }),
            irq: AtomicBool::new(false),
            room: AtomicBool::new(false),
            init: Mutex::new(None),
            packets_out: AtomicU64::new(0),
            packets_in: AtomicU64::new(0),
            refused: AtomicU64::new(0),
            dropped: AtomicU64::new(0),
            connections: AtomicU64::new(0),
            control,
            wake_loop,
        })
    }

    fn drop_one(&self) {
        self.dropped.fetch_add(1, Relaxed);
    }

    /// Owes bit 6; the first raise since `take_irq` wakes the CPU thread.
    fn raise(&self) {
        if !self.irq.swap(true, AcqRel) {
            self.control.wake_vsock();
        }
    }

    /// The kernel's driver started: the loop takes the values with `take_init`.
    pub(crate) fn init(&self, guest_cid: i32, rx_max: i32) -> i32 {
        *lock(&self.init) = Some((guest_cid as u32, rx_max as u32));
        (self.wake_loop)();
        0
    }

    /// Copies the header and `len` payload bytes into the from-guest queue: 0, or -EAGAIN when
    /// it has no room; a bad length or pointer is dropped and answered -EINVAL or -EFAULT.
    pub(crate) fn send(&self, m: &GuestMem, hdr: u64, data: u64, len: i32) -> i32 {
        let Some(n) = usize::try_from(len).ok().filter(|&n| n <= MAX_PAYLOAD) else {
            self.drop_one();
            return -EINVAL;
        };
        let Ok(head) = m.get(hdr, HEADER as u64) else {
            self.drop_one();
            return -EFAULT;
        };
        let body = if n == 0 {
            &[][..]
        } else {
            match m.get(data, n as u64) {
                Ok(b) => b,
                Err(_) => {
                    self.drop_one();
                    return -EFAULT;
                }
            }
        };
        let mut pkt = Vec::with_capacity(HEADER + n);
        pkt.extend_from_slice(head);
        pkt.extend_from_slice(body);
        if self.queue_from_guest(pkt) {
            0
        } else {
            -EAGAIN
        }
    }

    /// Queues a guest packet while the queue is under its cap; false: refused (or closed).
    pub(crate) fn queue_from_guest(&self, pkt: Vec<u8>) -> bool {
        let was_empty = {
            let mut q = lock(&self.from_guest);
            if q.closed {
                return false;
            }
            if q.bytes >= q.cap {
                q.refused = true;
                drop(q);
                self.refused.fetch_add(1, Relaxed);
                return false;
            }
            q.bytes += pkt.len();
            q.packets.push_back(pkt);
            q.packets.len() == 1
        };
        self.packets_out.fetch_add(1, Relaxed);
        if was_empty {
            (self.wake_loop)();
        }
        true
    }

    /// Up to `max_packets` guest packets; after a refusal, the take that leaves half the cap
    /// raises bit 6, so the kernel sends its held packets again.
    pub(crate) fn take_from_guest(&self, max_packets: usize) -> Vec<Vec<u8>> {
        let (pkts, raise) = {
            let mut q = lock(&self.from_guest);
            let n = max_packets.min(q.packets.len());
            let pkts: Vec<Vec<u8>> = q.packets.drain(..n).collect();
            q.bytes -= pkts.iter().map(Vec::len).sum::<usize>();
            let raise = q.refused && q.bytes <= q.cap / 2;
            if raise {
                q.refused = false;
            }
            (pkts, raise)
        };
        if raise {
            self.raise();
        }
        pkts
    }

    pub(crate) fn rx_len(&self) -> i32 {
        lock(&self.to_guest)
            .packets
            .front()
            .map_or(0, |p| p.len() as i32)
    }

    /// Takes the first packet into `buf`: its size. `buf` 0 drops it; a fault drops it and
    /// returns 0.
    pub(crate) fn recv(&self, m: &mut GuestMem, buf: u64, max: i32) -> i32 {
        let Some(pkt) = self.take_to_guest() else {
            return 0;
        };
        let size = pkt.len();
        if buf == 0 {
            self.drop_one();
            return size as i32;
        }
        let n = usize::try_from(max).unwrap_or(0).min(size);
        match m.get_mut(buf, n as u64) {
            Ok(dst) => {
                dst.copy_from_slice(&pkt[..n]);
                self.packets_in.fetch_add(1, Relaxed);
                size as i32
            }
            Err(_) => {
                self.drop_one();
                0
            }
        }
    }

    /// 1 for a connection the restore kept, else 0; ports are read as Node's `>>> 0`.
    pub(crate) fn keep(&self, guest_port: i32, host_port: i32) -> i32 {
        i32::from(self.keep.keeps(guest_port as u32, host_port as u32))
    }

    /// Guest packets the channel thread has not taken.
    pub(crate) fn guest_packets_waiting(&self) -> bool {
        !lock(&self.from_guest).packets.is_empty()
    }

    pub(crate) fn irq_pending(&self) -> bool {
        self.irq.load(Acquire)
    }

    /// Bit 6 is owed. Packets already raised do not raise it again.
    pub(crate) fn take_irq(&self) -> bool {
        self.irq.swap(false, Acquire)
    }

    /// `(guest_cid, rx_max)` of the last `init` not taken yet.
    pub(crate) fn take_init(&self) -> Option<(u32, u32)> {
        lock(&self.init).take()
    }

    /// The to-guest cap less the queued bytes; 0 at or over the cap.
    pub(crate) fn to_guest_room(&self) -> usize {
        let q = lock(&self.to_guest);
        q.cap.saturating_sub(q.bytes)
    }

    /// Always queues (the caller looked at `to_guest_room`); the first since `take_irq` raises
    /// bit 6. After `close` the packet is dropped.
    pub(crate) fn push_to_guest(&self, pkt: Vec<u8>) {
        {
            let mut q = lock(&self.to_guest);
            if q.closed {
                return;
            }
            q.bytes += pkt.len();
            q.packets.push_back(pkt);
        }
        self.raise();
    }

    /// Removes the first packet for the guest; one that leaves three quarters of the cap wakes a
    /// loop that waits for room.
    pub(crate) fn take_to_guest(&self) -> Option<Vec<u8>> {
        let (pkt, room) = {
            let mut q = lock(&self.to_guest);
            let pkt = q.packets.pop_front()?;
            q.bytes -= pkt.len();
            let room = q.starved && q.bytes <= q.cap / 4 * 3;
            if room {
                q.starved = false;
            }
            (pkt, room)
        };
        if room {
            self.room.store(true, Release);
            (self.wake_loop)();
        }
        Some(pkt)
    }

    /// The loop waits for room: a wake when the guest has taken the queue to three quarters,
    /// or at once when it is there now.
    pub(crate) fn want_room(&self) {
        let room = {
            let mut q = lock(&self.to_guest);
            let room = q.bytes <= q.cap / 4 * 3;
            if !room {
                q.starved = true;
            }
            room
        };
        if room {
            self.room.store(true, Release);
            (self.wake_loop)();
        }
    }

    /// A room wake came since the last call.
    pub(crate) fn take_room(&self) -> bool {
        self.room.swap(false, Acquire)
    }

    pub(crate) fn publish(&self, s: &HostStats) {
        self.connections.store(s.accepted + s.connected, Relaxed);
    }

    pub(crate) fn stats(&self) -> VsockDeviceStats {
        VsockDeviceStats {
            packets_out: self.packets_out.load(Relaxed),
            packets_in: self.packets_in.load(Relaxed),
            refused: self.refused.load(Relaxed),
            dropped: self.dropped.load(Relaxed),
            connections: self.connections.load(Relaxed),
        }
    }

    /// The machine ended: both queues are emptied and later packets dropped.
    pub(crate) fn close(&self) {
        {
            let mut q = lock(&self.from_guest);
            q.closed = true;
            q.refused = false;
            q.packets.clear();
            q.bytes = 0;
        }
        let mut q = lock(&self.to_guest);
        q.closed = true;
        q.starved = false;
        q.packets.clear();
        q.bytes = 0;
    }

    #[cfg(test)]
    pub(crate) fn to_guest_bytes(&self) -> usize {
        lock(&self.to_guest).bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::console::Wake;
    use crate::limits::MIN_QUEUE;
    use std::sync::atomic::AtomicUsize;
    use std::time::{Duration, Instant};

    const MEM: usize = 128 * 1024;
    const SHORT: Option<Duration> = Some(Duration::from_millis(10));

    /// The queues with a to-guest cap (clamped, as both caps are), a 128 KiB guest memory, and
    /// a count of `wake_loop` calls.
    struct Rig {
        v: Arc<VsockShared>,
        ctl: Arc<Control>,
        loop_wakes: Arc<AtomicUsize>,
        mem: Vec<u8>,
    }

    impl Rig {
        fn new(to_guest: usize) -> Rig {
            let ctl = Control::new();
            let loop_wakes = Arc::new(AtomicUsize::new(0));
            let w = loop_wakes.clone();
            let limits = ChannelLimits {
                to_guest_queue: to_guest,
                from_guest_queue: 0,
                ..ChannelLimits::closed()
            }
            .clamped();
            let wake = Box::new(move || {
                w.fetch_add(1, Relaxed);
            });
            Rig {
                v: VsockShared::new(ctl.clone(), &limits, wake),
                ctl,
                loop_wakes,
                mem: vec![0; MEM],
            }
        }

        fn wakes(&self) -> usize {
            self.loop_wakes.load(Relaxed)
        }

        fn send(&mut self, hdr: u64, data: u64, len: i32) -> i32 {
            self.v.send(&GuestMem::new(&mut self.mem), hdr, data, len)
        }

        fn recv(&mut self, buf: u64, max: i32) -> i32 {
            self.v.recv(&mut GuestMem::new(&mut self.mem), buf, max)
        }

        /// `n` sends of the largest payload: each is taken.
        fn send_full(&mut self, n: usize) {
            for _ in 0..n {
                assert_eq!(self.send(0x1000, 0x2000, MAX_PAYLOAD as i32), 0);
            }
        }

        fn two_packets(&self) {
            self.v.push_to_guest((1..=100).collect());
            self.v.push_to_guest(vec![7; 60]);
        }
    }

    #[test]
    fn send_copies_the_header_and_the_payload() {
        let mut r = Rig::new(0);
        let hdr: Vec<u8> = (0..HEADER as u8).collect();
        r.mem[0x1000..0x1000 + HEADER].copy_from_slice(&hdr);
        r.mem[0x2000..0x2000 + 100].fill(0xab);
        assert_eq!(r.send(0x1000, 0x2000, 100), 0);
        let got = r.v.take_from_guest(8);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].len(), HEADER + 100);
        assert_eq!(&got[0][..HEADER], &hdr[..]);
        assert!(got[0][HEADER..].iter().all(|&b| b == 0xab));
        // `data` is not read when `len` is 0.
        assert_eq!(r.send(0x1000, 0, 0), 0);
        assert_eq!(r.send(0x1000, u64::MAX, 0), 0);
        assert_eq!(r.v.take_from_guest(8), vec![hdr.clone(), hdr]);
        assert_eq!(r.wakes(), 2, "two landed in an empty queue");
        assert_eq!(r.v.stats().packets_out, 3);
    }

    #[test]
    fn send_refuses_bad_lengths_and_pointers() {
        let mut r = Rig::new(0);
        let end = MEM as u64 - 10;
        assert_eq!(r.send(0x1000, 0x2000, MAX_PAYLOAD as i32 + 1), -22);
        assert_eq!(r.send(0x1000, 0x2000, -1), -22);
        assert_eq!(r.send(end, 0, 0), -14);
        assert_eq!(r.send(0x1000, end, 100), -14);
        let s = r.v.stats();
        assert_eq!((s.dropped, s.packets_out), (4, 0));
        assert!(r.v.take_from_guest(8).is_empty());
        assert_eq!(r.wakes(), 0);
    }

    #[test]
    fn a_full_queue_answers_eagain_and_bit_6_follows_the_room() {
        assert_eq!(
            MIN_QUEUE,
            4 * (HEADER + MAX_PAYLOAD),
            "four packets fill the cap"
        );
        let mut r = Rig::new(0);
        r.send_full(4);
        assert_eq!(r.send(0x1000, 0x2000, MAX_PAYLOAD as i32), -11);
        assert_eq!(r.v.stats().refused, 1);
        assert!(!r.v.take_irq());
        assert_eq!(r.v.take_from_guest(1).len(), 1);
        assert!(!r.v.take_irq(), "three quarters left");
        assert_eq!(r.ctl.wait_idle(SHORT), Wake::Timeout);
        assert_eq!(r.v.take_from_guest(1).len(), 1);
        assert!(r.v.take_irq(), "half left");
        assert!(!r.v.take_irq());
        assert_eq!(r.ctl.wait_idle(SHORT), Wake::Vsock);
        // The refusal raised once: the next take raises nothing.
        assert_eq!(r.v.take_from_guest(1).len(), 1);
        assert!(!r.v.take_irq(), "one raise per refusal");
        assert_eq!(r.ctl.wait_idle(SHORT), Wake::Timeout);

        // Without a refusal the same takes raise nothing.
        let mut r = Rig::new(0);
        r.send_full(4);
        assert_eq!(r.v.take_from_guest(2).len(), 2);
        assert!(!r.v.take_irq());
        assert_eq!(r.ctl.wait_idle(SHORT), Wake::Timeout);
    }

    #[test]
    fn recv_copies_at_most_max_and_returns_the_size() {
        let mut r = Rig::new(0);
        r.two_packets();
        assert_eq!(r.v.rx_len(), 100);
        assert_eq!(r.recv(0x1000, 10), 100);
        assert_eq!(&r.mem[0x1000..0x100a], &(1..=10).collect::<Vec<u8>>()[..]);
        assert_eq!(r.mem[0x100a], 0);
        assert_eq!(r.v.rx_len(), 60);
        assert_eq!(r.recv(0x2000, 200), 60);
        assert_eq!(&r.mem[0x2000..0x2000 + 60], &[7; 60][..]);
        assert_eq!(r.v.rx_len(), 0);
        assert_eq!(r.recv(0x2000, 200), 0);
        // A `max` under 0 counts as 0.
        r.v.push_to_guest(vec![5; 20]);
        assert_eq!(r.recv(0x3000, -1), 20);
        assert_eq!(r.mem[0x3000], 0);
        assert_eq!(r.v.stats().packets_in, 3);
    }

    #[test]
    fn recv_with_buffer_0_drops_the_packet() {
        let mut r = Rig::new(0);
        r.two_packets();
        assert_eq!(r.recv(0, 100), 100);
        assert!(r.mem.iter().all(|&b| b == 0));
        let s = r.v.stats();
        assert_eq!((s.dropped, s.packets_in), (1, 0));
        assert_eq!(r.v.rx_len(), 60);
    }

    #[test]
    fn recv_into_memory_that_faults_drops_the_packet() {
        let mut r = Rig::new(0);
        r.v.push_to_guest(vec![9; 60]);
        assert_eq!(r.recv(MEM as u64 - 4, 100), 0);
        assert_eq!(r.v.stats().dropped, 1);
        assert_eq!(r.v.rx_len(), 0);
    }

    #[test]
    fn bit_6_is_raised_once_per_batch() {
        let r = Rig::new(0);
        let t = Instant::now();
        let waiter = {
            let c = r.ctl.clone();
            std::thread::spawn(move || c.wait_idle(Some(Duration::from_secs(5))))
        };
        std::thread::sleep(Duration::from_millis(50));
        r.v.push_to_guest(vec![1; 60]);
        assert_eq!(waiter.join().unwrap(), Wake::Vsock);
        assert!(t.elapsed() < Duration::from_secs(1));
        r.v.push_to_guest(vec![2; 60]);
        r.v.push_to_guest(vec![3; 60]);
        assert_eq!(r.ctl.wait_idle(SHORT), Wake::Timeout);
        assert!(r.v.irq_pending());
        assert!(r.v.take_irq());
        assert!(!r.v.take_irq());
        assert!(!r.v.irq_pending());
        r.v.push_to_guest(vec![4; 60]);
        assert_eq!(r.ctl.wait_idle(SHORT), Wake::Vsock);
        assert!(r.v.take_irq());
    }

    #[test]
    fn the_to_guest_queue_reports_room_under_its_cap() {
        let r = Rig::new(1_000_000);
        assert_eq!(r.v.to_guest_room(), 1_000_000);
        r.v.push_to_guest(vec![0; 600_000]);
        assert_eq!(r.v.to_guest_room(), 400_000);
        r.v.push_to_guest(vec![0; 600_000]);
        assert_eq!(r.v.to_guest_room(), 0);
        assert_eq!(r.v.to_guest_bytes(), 1_200_000, "taken, one packet over");
    }

    #[test]
    fn taking_packets_wakes_a_loop_that_waits_for_room() {
        for want in [true, false] {
            let mut r = Rig::new(1_000_000);
            for _ in 0..10 {
                r.v.push_to_guest(vec![0; 100_000]);
            }
            if want {
                r.v.want_room();
            }
            assert_eq!((r.recv(0x1000, 10), r.recv(0x1000, 10)), (100_000, 100_000));
            assert_eq!(r.wakes(), 0, "800_000 left");
            assert_eq!(r.recv(0x1000, 10), 100_000);
            assert_eq!(r.wakes(), usize::from(want), "700_000 left");
            assert_eq!(r.v.take_room(), want);
            assert!(!r.v.take_room());
            // One wake per want_room: the next take wakes nothing.
            assert_eq!(r.recv(0x1000, 10), 100_000);
            assert_eq!(r.wakes(), usize::from(want), "600_000 left");
            assert!(!r.v.take_room());
        }
    }

    #[test]
    fn want_room_with_room_already_there_wakes_at_once() {
        let r = Rig::new(1_000_000);
        r.v.push_to_guest(vec![0; 750_000]);
        r.v.want_room();
        assert_eq!(r.wakes(), 1, "three quarters is room");
        assert!(r.v.take_room());
        r.v.push_to_guest(vec![0; 1]);
        r.v.want_room();
        assert_eq!(r.wakes(), 1);
        assert!(!r.v.take_room());
    }

    #[test]
    fn init_is_handed_to_the_loop_once() {
        let r = Rig::new(0);
        assert_eq!(r.v.init(3, 32_768), 0);
        assert_eq!(r.v.take_init(), Some((3, 32_768)));
        assert_eq!(r.v.take_init(), None);
        assert_eq!(r.wakes(), 1);
        // A later call replaces what the loop has not taken.
        assert_eq!(r.v.init(3, 1), 0);
        assert_eq!(r.v.init(3, 16_384), 0);
        assert_eq!(r.v.take_init(), Some((3, 16_384)));
        assert_eq!(r.wakes(), 3);
    }

    #[test]
    fn keep_answers_from_the_set() {
        let r = Rig::new(0);
        assert_eq!(r.v.keep(4000, 564), 0, "nothing is kept before a restore");
        assert_eq!(r.v.keep(0, 0), 0);
        r.v.keep.set(vec![(4000, 564), (u32::MAX, 7)]);
        assert_eq!(r.v.keep(4000, 564), 1);
        assert_eq!(r.v.keep(564, 4000), 0, "the guest's port comes first");
        assert_eq!(r.v.keep(4001, 564), 0);
        assert_eq!(r.v.keep(-1, 7), 1, "ports are read as u32, as Node's >>> 0");
        // The import answers through the device; without the device it answers 0.
        let d = VsockDevice::new(Some(r.v.clone()), false);
        assert_eq!(d.keep(4000, 564), 1);
        assert_eq!(VsockDevice::new(None, false).keep(4000, 564), 0);
        r.v.keep.set(Vec::new());
        assert_eq!(d.keep(4000, 564), 0, "a later set replaces the set");
    }

    #[test]
    fn the_blocker_is_vsock_packets_while_a_packet_waits_either_way() {
        let mut r = Rig::new(0);
        let d = VsockDevice::new(Some(r.v.clone()), false);
        assert_eq!(d.blocker(), None);
        r.two_packets();
        assert_eq!(d.blocker(), Some("vsock packets"), "packets for the guest");
        while r.recv(0, 0) != 0 {}
        assert_eq!(d.blocker(), None);
        assert_eq!(r.send(0x1000, 0x2000, 0), 0);
        assert_eq!(
            d.blocker(),
            Some("vsock packets"),
            "a guest packet not taken"
        );
        assert_eq!(r.v.take_from_guest(1).len(), 1);
        assert_eq!(d.blocker(), None);
        assert_eq!(VsockDevice::new(None, false).blocker(), None);
    }

    #[test]
    fn publish_counts_the_connections_the_host_made() {
        let r = Rig::new(0);
        r.v.publish(&HostStats {
            accepted: 2,
            connected: 3,
            refused: 9,
            ..HostStats::default()
        });
        assert_eq!(r.v.stats().connections, 5);
    }

    #[test]
    fn the_hook_switch_reads_the_environment_through_a_reader() {
        let hook = |v: Option<&str>| {
            let read = |k: &str| {
                assert_eq!(k, "UNKERNEL_VSOCK_CLOCK_HOOK");
                v.map(str::to_string)
            };
            Vsock::closed().with_env(read).clock_hook
        };
        assert!(!hook(Some("0")));
        for v in [Some("1"), Some(""), Some("no"), None] {
            assert!(hook(v), "{v:?}");
        }
    }

    #[test]
    fn close_empties_the_queues_and_drops_later_packets() {
        let mut r = Rig::new(0);
        r.two_packets();
        assert_eq!(r.send(0x1000, 0, 0), 0);
        r.v.close();
        assert_eq!(r.v.rx_len(), 0);
        assert_eq!(r.v.to_guest_bytes(), 0);
        assert!(r.v.take_from_guest(8).is_empty());
        r.v.push_to_guest(vec![1; 60]);
        assert_eq!(r.v.rx_len(), 0);
        assert!(!r.v.queue_from_guest(vec![0; HEADER]));
        assert!(r.v.take_from_guest(8).is_empty());
    }
}
