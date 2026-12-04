// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The channel thread: a `mio` loop that owns the vsock protocol end, its connections and its
//! timers, so none of them needs a lock. It takes the guest's packets from `VsockShared` and the
//! API's requests from `ChanApi`.

use std::collections::VecDeque;
use std::io;
use std::sync::atomic::{
    AtomicBool,
    Ordering::{Acquire, Release},
};
use std::sync::{Arc, Condvar, Mutex, PoisonError, mpsc};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use mio::{Events, Poll, Token, Waker};

use crate::console::Control;
use crate::disk::Log;
use crate::limits::ChannelLimits;
use crate::netloop::lock;
use crate::vsock::VsockShared;
use crate::vsockhost::VsockHost;
#[cfg(test)]
use crate::{
    stream::Completer,
    vsockhost::{ConnId, Event, HostStats},
};
#[cfg(test)]
use std::{collections::HashMap, sync::atomic::AtomicUsize};

/// The waker's token; forwards register their sockets from `Token(1)` on (Task 11).
pub(crate) const WAKE: Token = Token(0);
/// API requests that wait for the loop; a sender past them waits for room.
pub(crate) const REQUESTS: usize = 1_024;
/// How long `end` waits for the thread before it leaves it running.
const STOP_WAIT: Duration = Duration::from_secs(2);

/// What an API caller asks of the loop; each is handled without waiting.
pub(crate) enum Request {
    /// Listens on a host port, accepts and holds; the count of connections held.
    #[cfg(test)]
    Hold(u32, Completer<Arc<AtomicUsize>>),
    #[cfg(test)]
    Stats(Completer<HostStats>),
}

struct ApiShared {
    queue: Mutex<VecDeque<Request>>,
    /// The loop took the queue, or shut.
    room: Condvar,
    waker: Arc<Waker>,
    down: AtomicBool,
    limits: ChannelLimits,
}

/// The API's end of the loop: any thread queues requests here.
#[derive(Clone)]
pub(crate) struct ChanApi(Arc<ApiShared>);

#[allow(dead_code)] // send, wake, limits and is_down are used by the embedding API (Task 9)
impl ChanApi {
    /// Queues `r`, waiting while `REQUESTS` wait; false once the loop has shut, and `r` is dropped
    /// (its result is `Lost`).
    pub(crate) fn send(&self, r: Request) -> bool {
        let a = &*self.0;
        let mut q = lock(&a.queue);
        while q.len() >= REQUESTS && !a.down.load(Acquire) {
            q = a.room.wait(q).unwrap_or_else(PoisonError::into_inner);
        }
        if a.down.load(Acquire) {
            // `r` is dropped at the return, after the guard: its drop may run a hook.
            return false;
        }
        let first = q.is_empty();
        q.push_back(r);
        drop(q);
        // The loop takes the whole queue each turn: only the first request needs a wake.
        if first {
            self.wake();
        }
        true
    }

    pub(crate) fn wake(&self) {
        let _ = self.0.waker.wake();
    }

    /// The loop's limits, clamped.
    pub(crate) fn limits(&self) -> &ChannelLimits {
        &self.0.limits
    }

    pub(crate) fn is_down(&self) -> bool {
        self.0.down.load(Acquire)
    }

    /// Refuses later requests, frees the senders that wait, and drops the queued requests.
    fn close(&self) {
        let dropped = {
            let mut q = lock(&self.0.queue);
            self.0.down.store(true, Release);
            std::mem::take(&mut *q)
        };
        self.0.room.notify_all();
        drop(dropped);
    }
}

/// One channel loop: its Poll, waker, protocol end and queues. `start` runs it on the thread
/// `chan`; tests turn it by hand.
pub(crate) struct ChanLoop {
    pub(crate) host: VsockHost,
    poll: Poll,
    events: Events,
    shared: Arc<VsockShared>,
    api: ChanApi,
    log: Log,
    stop: Arc<AtomicBool>,
    poll_failed: bool,
    #[cfg(test)]
    held: Held,
}

impl ChanLoop {
    /// The Poll and its waker, the queues and the protocol end, all with `limits` clamped.
    pub(crate) fn new(
        limits: &ChannelLimits,
        control: Arc<Control>,
        log: Log,
    ) -> io::Result<(ChanLoop, Arc<VsockShared>, ChanApi)> {
        let limits = limits.clamped();
        let poll = Poll::new()?;
        let waker = Arc::new(Waker::new(poll.registry(), WAKE)?);
        let w = waker.clone();
        let wake = Box::new(move || {
            let _ = w.wake();
        });
        let shared = VsockShared::new(control, &limits, wake);
        let api = ChanApi(Arc::new(ApiShared {
            queue: Mutex::new(VecDeque::new()),
            room: Condvar::new(),
            waker,
            down: AtomicBool::new(false),
            limits: limits.clone(),
        }));
        let lp = ChanLoop {
            host: VsockHost::new(&limits, log.clone()),
            poll,
            events: Events::with_capacity(256),
            shared: shared.clone(),
            api: api.clone(),
            log,
            stop: Arc::default(),
            poll_failed: false,
            #[cfg(test)]
            held: Held::default(),
        };
        Ok((lp, shared, api))
    }

    /// One poll, until the earliest of `limit` and the protocol end's deadline or a wake, and all
    /// it made ready.
    pub(crate) fn turn(&mut self, limit: Option<Duration>) {
        let timeout = self.timeout(limit);
        if let Err(e) = self.poll.poll(&mut self.events, timeout)
            && e.kind() != io::ErrorKind::Interrupted
        {
            if !std::mem::replace(&mut self.poll_failed, true) {
                (self.log)(&format!("[host] vsock: poll failed: {e}"));
            }
            // An error that stays must not spin the thread.
            thread::sleep(Duration::from_millis(10));
        }
        let now = Instant::now();
        if let Some((guest_cid, rx_max)) = self.shared.take_init() {
            self.host.device_ready(guest_cid, rx_max);
        }
        self.requests();
        // One guest packet at a time, while the to-guest queue has room: a packet may need an
        // answer, and its events reach their users before the next packet is read.
        while self.pay(now) {
            let Some(pkt) = self.shared.take_from_guest(1).pop() else {
                break;
            };
            self.host.input(&pkt, now);
            self.flush();
        }
        // A room wake is served by the pay above.
        self.shared.take_room();
        self.host.on_timer(now);
        self.flush();
        self.pay(now);
        self.shared.publish(&self.host.stats());
    }

    /// The poll's timeout: until the earliest of `limit` and the protocol end's deadline.
    fn timeout(&self, limit: Option<Duration>) -> Option<Duration> {
        let start = Instant::now();
        let deadline = [
            limit.and_then(|l| start.checked_add(l)),
            self.host.next_deadline(),
        ]
        .into_iter()
        .flatten()
        .min();
        // Read after the deadlines, so that a deadline of now is a zero timeout.
        let now = Instant::now();
        deadline.map(|d| d.saturating_duration_since(now))
    }

    /// Every queued request, each handled without waiting.
    fn requests(&mut self) {
        let requests = std::mem::take(&mut *lock(&self.api.0.queue));
        if requests.is_empty() {
            return;
        }
        self.api.0.room.notify_all();
        for r in requests {
            self.handle(r);
            self.flush();
        }
    }

    fn handle(&mut self, r: Request) {
        match r {
            #[cfg(test)]
            Request::Hold(port, done) => self.held.listen(&mut self.host, port, done),
            #[cfg(test)]
            Request::Stats(done) => done.complete(self.host.stats()),
        }
    }

    /// The to-guest queue's room is the protocol end's budget: what it owes goes out. False, after
    /// `want_room`, when no budget is left; so the queue passes its cap by one packet at most.
    fn pay(&mut self, now: Instant) -> bool {
        self.host.set_budget(self.shared.to_guest_room(), now);
        self.flush();
        if self.host.budget() > 0 {
            return true;
        }
        self.shared.want_room();
        false
    }

    /// The protocol end's events to their users, then its packets to the guest's queue: none
    /// waits there, so the room read next counts them.
    fn flush(&mut self) {
        let events = self.host.take_events();
        #[cfg(test)]
        for ev in &events {
            self.held.event(&mut self.host, ev);
        }
        // Sessions (Task 9) and forwards (Task 11) take the others.
        drop(events);
        for p in self.host.take_packets() {
            self.shared.push_to_guest(p);
        }
    }

    /// The machine ended: every connection ends with ECONNABORTED and `reason`, pending requests
    /// are `Lost`, later ones refused, and both queues emptied.
    pub(crate) fn shut(&mut self, reason: &str) {
        self.host.shutdown(reason);
        self.flush();
        self.api.close();
        self.shared.close();
    }
}

impl Drop for ChanLoop {
    /// A loop that ends without `shut` (a panic) still frees the API's callers.
    fn drop(&mut self) {
        self.api.close();
        self.shared.close();
    }
}

/// The running thread of a `ChanLoop`. Dropping it ends the thread.
pub(crate) struct ChanHandle {
    stop: Arc<AtomicBool>,
    waker: Arc<Waker>,
    /// The thread and the channel that closes when it ends.
    thread: Option<(JoinHandle<()>, mpsc::Receiver<()>)>,
    log: Log,
}

impl ChanHandle {
    /// Ends the thread after its turn and waits up to 2 s for it; then leaves it with a log line.
    pub(crate) fn end(&mut self) {
        let Some((thread, ended)) = self.thread.take() else {
            return;
        };
        self.stop.store(true, Release);
        let _ = self.waker.wake();
        match ended.recv_timeout(STOP_WAIT) {
            Err(mpsc::RecvTimeoutError::Timeout) => {
                (self.log)("[host] vsock: the channel thread did not stop within 2 s; left running")
            }
            _ => {
                let _ = thread.join();
            }
        }
    }
}

impl Drop for ChanHandle {
    fn drop(&mut self) {
        self.end();
    }
}

/// Runs `lp` on the thread `chan`: turns until stopped, then shuts it.
pub(crate) fn start(lp: ChanLoop) -> io::Result<ChanHandle> {
    let (stop, waker, log) = (lp.stop.clone(), lp.api.0.waker.clone(), lp.log.clone());
    let (done, ended) = mpsc::channel::<()>();
    let thread = thread::Builder::new().name("chan".into()).spawn(move || {
        // Dropped after `lp`, also in a panic, so an end's wait covers the loop's end.
        let _done = done;
        let mut lp = lp;
        while !lp.stop.load(Acquire) {
            lp.turn(None);
        }
        lp.shut("the kernel exited");
    })?;
    Ok(ChanHandle {
        stop,
        waker,
        thread: Some((thread, ended)),
        log,
    })
}

/// `Request::Hold`'s listeners and the connections they hold.
#[cfg(test)]
#[derive(Default)]
struct Held {
    ports: HashMap<u32, Arc<AtomicUsize>>,
    conns: HashMap<ConnId, Arc<AtomicUsize>>,
}

#[cfg(test)]
impl Held {
    /// A port already listened on drops `done`: its result is `Lost`.
    fn listen(&mut self, host: &mut VsockHost, port: u32, done: Completer<Arc<AtomicUsize>>) {
        if host.listen(port).is_ok() {
            let count = Arc::new(AtomicUsize::new(0));
            self.ports.insert(port, count.clone());
            done.complete(count);
        }
    }

    /// Accepts what waits on a held port; a held connection is released at its `Closed`.
    fn event(&mut self, host: &mut VsockHost, ev: &Event) {
        use std::sync::atomic::Ordering::SeqCst;
        match *ev {
            Event::Incoming(port) => {
                let Some(count) = self.ports.get(&port) else {
                    return;
                };
                while let Some(id) = host.accept(port) {
                    count.fetch_add(1, SeqCst);
                    self.conns.insert(id, count.clone());
                }
            }
            Event::Closed(id) => {
                if let Some(count) = self.conns.remove(&id) {
                    count.fetch_sub(1, SeqCst);
                    host.release(id);
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::Ordering::SeqCst;
    use std::sync::mpsc;
    use std::thread;

    use super::*;
    use crate::console::Wake;
    use crate::limits::MIN_QUEUE;
    use crate::stream::{Lost, oneshot};
    use crate::vsockhost::{HEADER, OP_REQUEST, OP_RESPONSE, OP_RST};
    use crate::vsocktest::{GuestSock, LoopRig, Pkt, ops};

    const SEC: Duration = Duration::from_secs(1);

    fn rig() -> LoopRig {
        LoopRig::new(ChannelLimits::closed())
    }

    #[test]
    fn the_loop_refuses_a_connect_to_a_port_nobody_listens_on() {
        let mut r = rig();
        assert!(r.guest(GuestSock::new(1000, 9).request()));
        let got = r.until(|p| !p.is_empty(), SEC);
        assert_eq!(ops(&got), [OP_RST]);
        assert_eq!((got[0].h.src_port, got[0].h.dst_port), (9, 1000));
        assert_eq!(r.control.wait_idle(Some(SEC)), Wake::Vsock);
        assert_eq!(r.shared.stats().connections, 0);
    }

    #[test]
    fn a_held_listener_accepts_and_the_stats_count_it() {
        let mut r = rig();
        let (c, w) = oneshot();
        assert!(r.api.send(Request::Hold(7000, c)));
        let mut g = GuestSock::new(1000, 7000);
        assert!(r.guest(g.request()));
        let got = r.until(|p| !p.is_empty(), SEC);
        assert_eq!(ops(&got), [OP_RESPONSE]);
        g.take(&got[0]);
        let held = w.wait(Some(SEC)).expect("a result").expect("a listener");
        assert_eq!(held.load(SeqCst), 1);
        assert_eq!(r.shared.stats().connections, 1);
        // The guest's RST ends it: released at its Closed, so the count and the cap's count fall.
        assert!(r.guest(g.pkt(OP_RST, 0, &[])));
        r.until(|_| held.load(SeqCst) == 0, SEC);
        assert_eq!(r.lp.host.conn_count(), 0);
    }

    #[test]
    fn init_reaches_the_protocol_end() {
        let mut r = rig();
        assert_eq!(r.shared.init(3, 32_768), 0);
        r.lp.turn(Some(SEC));
        assert_eq!(r.lp.host.max_payload(), 32_724);
    }

    #[test]
    fn the_loop_stops_taking_guest_packets_while_the_to_guest_queue_is_full() {
        const N: u32 = 10_000;
        // Caps of 0 are clamped to MIN_QUEUE: 5_962 REQUESTs or RSTs fill each queue.
        let limits = ChannelLimits {
            to_guest_queue: 0,
            from_guest_queue: 0,
            ..ChannelLimits::closed()
        };
        let mut r = LoopRig::new(limits);
        assert_eq!(r.api.limits().to_guest_queue, MIN_QUEUE);
        let (mut next, mut held, mut got) = (1, false, Vec::new());
        let end = Instant::now() + Duration::from_secs(20);
        while got.len() < N as usize {
            assert!(Instant::now() < end, "{} of {N} RSTs", got.len());
            // As the kernel: after -EAGAIN it sends again only after bit 6.
            if held && r.shared.take_irq() {
                held = false;
            }
            while !held && next <= N {
                if r.guest(GuestSock::new(next, 9).request()) {
                    next += 1;
                } else {
                    held = true;
                }
            }
            let before = r.shared.to_guest_bytes();
            r.lp.turn(Some(Duration::ZERO));
            let after = r.shared.to_guest_bytes();
            assert!(after <= MIN_QUEUE + HEADER, "{after} bytes for the guest");
            // No progress: the guest reads a batch, down to half the cap (or all, when under it),
            // so the loop goes on with guest packets left and a queue that is not empty.
            if after == before {
                let keep = if after > MIN_QUEUE / 2 {
                    MIN_QUEUE / 2
                } else {
                    0
                };
                while r.shared.to_guest_bytes() > keep {
                    got.push(Pkt::parse(&r.shared.take_to_guest().unwrap()));
                }
            }
        }
        assert!(r.shared.stats().refused > 0);
        assert!(got.iter().all(|p| (p.h.op, p.h.src_port) == (OP_RST, 9)));
        let ports: Vec<u32> = got.iter().map(|p| p.h.dst_port).collect();
        assert_eq!(ports, (1..=N).collect::<Vec<_>>());
    }

    #[test]
    fn timers_run_from_the_loop() {
        let mut r = rig();
        let now = Instant::now();
        r.lp.host
            .connect(1022, Duration::from_millis(300), now)
            .unwrap();
        // As a request does, so that the REQUEST goes in the next turn.
        r.api.wake();
        let got = r.until(|p| !p.is_empty(), SEC);
        assert_eq!(ops(&got), [OP_REQUEST]);
        let got = r.until(|p| !p.is_empty(), Duration::from_secs(3));
        let gap = now.elapsed();
        assert_eq!(ops(&got), [OP_RST]);
        assert!(
            gap >= Duration::from_millis(250) && gap <= Duration::from_secs(2),
            "{gap:?}"
        );
    }

    #[test]
    fn end_stops_the_thread_and_refuses_requests() {
        let LoopRig { lp, api, lines, .. } = rig();
        let mut handle = start(lp).unwrap();
        thread::sleep(Duration::from_millis(50));
        let t = Instant::now();
        handle.end();
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
        assert!(api.is_down());
        let (c, w) = oneshot();
        assert!(!api.send(Request::Hold(7000, c)));
        assert!(matches!(w.wait(Some(SEC)), Some(Err(Lost))));
        assert!(lines.lock().unwrap().is_empty());
    }

    #[test]
    fn requests_wait_for_room_and_never_hold_the_loop() {
        let mut r = rig();
        let mut waiters = Vec::new();
        for _ in 0..REQUESTS {
            let (c, w) = oneshot();
            assert!(r.api.send(Request::Stats(c)));
            waiters.push(w);
        }
        let (c, w) = oneshot();
        waiters.push(w);
        let (tx, rx) = mpsc::channel();
        let api = r.api.clone();
        thread::spawn(move || tx.send(api.send(Request::Stats(c))).unwrap());
        let waited = rx.recv_timeout(Duration::from_millis(100));
        assert_eq!(
            waited,
            Err(mpsc::RecvTimeoutError::Timeout),
            "the 1_025th waits"
        );
        let t = Instant::now();
        r.lp.turn(Some(SEC));
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
        assert_eq!(rx.recv_timeout(SEC), Ok(true));
        r.lp.turn(Some(SEC));
        assert_eq!(waiters.len(), REQUESTS + 1);
        for w in &waiters {
            assert!(matches!(w.wait(Some(SEC)), Some(Ok(_))));
        }
    }
}
