// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The kwnet queues between the CPU thread and the network thread, and the answers of the
//! `send`, `rx_len` and `recv` imports.
//!
//! Locking: a lock is held only for one queue operation, never across `wake_loop`, a control
//! wake or a copy of guest memory.

use std::collections::VecDeque;
use std::sync::atomic::{
    AtomicBool, AtomicU64,
    Ordering::{Acquire, Relaxed, Release},
};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use crate::console::Control;
use crate::mem::GuestMem;
use crate::netstack::{MAX_FRAME, Output, StackStats};

/// The kernel's IRQ bit for the network device.
pub(crate) const IRQ_NET: u32 = 1 << 2;
/// Frames the guest can have queued for the network thread.
pub(crate) const SEND_QUEUE: usize = 512;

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

    pub(crate) fn rx_ready(&self) -> bool {
        !lock(&self.rx).frames.is_empty()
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
        assert!(!n.rx_ready());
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
