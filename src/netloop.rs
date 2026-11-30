// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The network thread: a `mio` loop that owns the stack and the backend, so neither needs a lock.
//! It takes the guest's frames from `NetShared`, the backend's events from an `EventSink`, and
//! runs the timers of both.

use std::collections::VecDeque;
use std::io;
use std::sync::atomic::{
    AtomicBool,
    Ordering::{Acquire, Release},
};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, mpsc};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use mio::{Events, Poll, Registry, Token, Waker};

use crate::console::Control;
use crate::disk::Log;
use crate::net::{NetBackendKind, NetShared};
use crate::netdirect::{DirectBackend, DirectConfig};
use crate::netstack::{Backend, Event, MAX_FRAME, NetStack, StackConfig};
#[cfg(test)]
use crate::netstack::{ConnId, FlowId, LookupError, NetError, QueryId};
use crate::netwisp::{WispBackend, WispConfig};
#[cfg(test)]
use std::net::SocketAddrV4;

/// The waker's token; backends register their sockets from `Token(1)` on.
pub(crate) const WAKE: Token = Token(0);
/// The least receive-queue cap, four maximum frames: a frame that waits for room fits once the
/// guest has taken the queue down to three quarters.
pub(crate) const MIN_RX_QUEUE: usize = 4 * MAX_FRAME;
/// How long a stop waits for the thread before it leaves it running.
const STOP_WAIT: Duration = Duration::from_secs(2);

pub(crate) fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Where a backend puts its events, from any thread; the loop hands them to the stack.
#[derive(Clone)]
pub(crate) struct EventSink {
    events: Arc<Mutex<VecDeque<Event>>>,
    waker: Arc<Waker>,
}

impl EventSink {
    pub(crate) fn new(registry: &Registry) -> io::Result<EventSink> {
        Ok(EventSink {
            events: Arc::default(),
            waker: Arc::new(Waker::new(registry, WAKE)?),
        })
    }

    /// Queues `ev`; the first event in an empty sink wakes the loop.
    pub(crate) fn push(&self, ev: Event) {
        let first = {
            let mut q = lock(&self.events);
            q.push_back(ev);
            q.len() == 1
        };
        if first {
            self.wake();
        }
    }

    /// Wakes the loop; the backend's `woken` runs on its next turn.
    pub(crate) fn wake(&self) {
        let _ = self.waker.wake();
    }

    /// Every event queued so far, oldest first.
    pub(crate) fn take(&self) -> VecDeque<Event> {
        std::mem::take(&mut *lock(&self.events))
    }
}

/// A backend the loop drives: its calls come from the loop thread, its answers go to the sink.
pub(crate) trait LoopBackend: Backend + Send {
    /// Readiness of a token it registered.
    fn ready(&mut self, _ev: &mio::event::Event) {}
    /// Every loop turn, after `ready`: take what its own threads sent, and do the reads it put
    /// off, before the stack sees the events.
    fn woken(&mut self) {}
    /// Now while it has reads or messages left over, so the loop does not sleep.
    fn next_deadline(&self) -> Option<Instant> {
        None
    }
    fn tick(&mut self, _now: Instant) {}
    /// Host sockets it holds.
    #[cfg(test)]
    fn sockets(&self) -> usize {
        0
    }
}

/// The backend `kind` names.
pub(crate) fn make_backend(
    kind: &NetBackendKind,
    registry: Registry,
    sink: EventSink,
    log: Log,
) -> io::Result<Box<dyn LoopBackend>> {
    match kind {
        NetBackendKind::Direct => Ok(Box::new(DirectBackend::new(
            registry,
            sink,
            DirectConfig::default(),
        ))),
        NetBackendKind::Wisp(url) => Ok(Box::new(WispBackend::new(
            url,
            sink,
            log,
            WispConfig::default(),
        ))),
        #[cfg(test)]
        NetBackendKind::Null(probe) => Ok(Box::new(NullBackend {
            probe: probe.clone(),
            sink,
        })),
    }
}

/// One network loop: its Poll, waker, sink, stack and backend. `start` runs it on the thread
/// `net`; tests turn it by hand.
pub(crate) struct Loop {
    pub(crate) stack: NetStack,
    pub(crate) backend: Box<dyn LoopBackend>,
    poll: Poll,
    events: Events,
    sink: EventSink,
    shared: Arc<NetShared>,
    stop: Arc<AtomicBool>,
    log: Log,
    poll_failed: bool,
}

impl Loop {
    /// Makes the Poll and waker, the `NetShared` (the policy's cap, at least `MIN_RX_QUEUE`; its
    /// wake is the waker) and the backend.
    pub(crate) fn new(
        cfg: StackConfig,
        control: Arc<Control>,
        kind: &NetBackendKind,
        log: Log,
    ) -> io::Result<(Loop, Arc<NetShared>)> {
        let backend_log = log.clone();
        let make = |registry, sink| make_backend(kind, registry, sink, backend_log);
        Loop::with_backend(cfg, control, make, log)
    }

    /// `new` with the backend that `make` builds from the loop's registry and sink.
    pub(crate) fn with_backend(
        cfg: StackConfig,
        control: Arc<Control>,
        make: impl FnOnce(Registry, EventSink) -> io::Result<Box<dyn LoopBackend>>,
        log: Log,
    ) -> io::Result<(Loop, Arc<NetShared>)> {
        let poll = Poll::new()?;
        let sink = EventSink::new(poll.registry())?;
        let waker = sink.waker.clone();
        let cap = cfg.policy.rx_queue_bytes.max(MIN_RX_QUEUE);
        let shared = NetShared::new(
            control,
            cap,
            Box::new(move || {
                let _ = waker.wake();
            }),
        );
        let backend = make(poll.registry().try_clone()?, sink.clone())?;
        let lp = Loop {
            stack: NetStack::new(cfg, log.clone()),
            backend,
            poll,
            events: Events::with_capacity(256),
            sink,
            shared: shared.clone(),
            stop: Arc::default(),
            log,
            poll_failed: false,
        };
        Ok((lp, shared))
    }

    /// One poll, until the earliest of `limit` and the stack's and the backend's deadlines or a
    /// wake, and all it made ready.
    pub(crate) fn turn(&mut self, limit: Option<Duration>) {
        let timeout = self.timeout(limit);
        if let Err(e) = self.poll.poll(&mut self.events, timeout)
            && e.kind() != io::ErrorKind::Interrupted
        {
            if !std::mem::replace(&mut self.poll_failed, true) {
                (self.log)(&format!("[host] net: poll failed: {e}"));
            }
            // An error that stays must not spin the thread.
            thread::sleep(Duration::from_millis(10));
        }
        for ev in self.events.iter() {
            if ev.token() != WAKE {
                self.backend.ready(ev);
            }
        }
        self.backend.woken();
        let now = Instant::now();
        let mut out = self.shared.output();
        let be = &mut *self.backend;
        for f in self.shared.take_tx() {
            self.stack.input(&f, now, &mut out, be);
        }
        // Events the stack's calls make go in the same turn.
        loop {
            let evs = self.sink.take();
            if evs.is_empty() {
                break;
            }
            for ev in evs {
                self.stack.event(ev, now, &mut out, be);
            }
        }
        if self.shared.take_room() {
            self.stack.on_room(now, &mut out, be);
        }
        be.tick(now);
        self.stack.on_timer(now, &mut out, be);
        self.shared.publish(&self.stack.stats());
    }

    /// The poll's timeout: until the earliest of `limit` and the stack's and the backend's
    /// deadlines.
    fn timeout(&self, limit: Option<Duration>) -> Option<Duration> {
        let start = Instant::now();
        let deadline = [
            limit.and_then(|l| start.checked_add(l)),
            self.stack.next_deadline(),
            self.backend.next_deadline(),
        ]
        .into_iter()
        .flatten()
        .min();
        // Read after the deadlines, so that a deadline of now is a zero timeout.
        let now = Instant::now();
        deadline.map(|d| d.saturating_duration_since(now))
    }

    /// Closes every connection, flow and lookup, then the backend.
    pub(crate) fn shut(&mut self) {
        self.stack.close(&mut *self.backend);
        self.backend.close_all();
    }
}

/// The running thread of a `Loop`. Dropping it stops the thread.
pub(crate) struct LoopHandle {
    stop: Arc<AtomicBool>,
    waker: Arc<Waker>,
    /// The thread and the channel that closes when it ends.
    thread: Option<(JoinHandle<()>, mpsc::Receiver<()>)>,
    log: Log,
}

impl LoopHandle {
    /// Ends the thread after its turn and waits up to 2 s for it; then leaves it with a log line.
    pub(crate) fn stop(&mut self) {
        let Some((thread, ended)) = self.thread.take() else {
            return;
        };
        self.stop.store(true, Release);
        let _ = self.waker.wake();
        match ended.recv_timeout(STOP_WAIT) {
            Err(mpsc::RecvTimeoutError::Timeout) => {
                (self.log)("[host] net: the network thread did not stop within 2 s; left running")
            }
            _ => {
                let _ = thread.join();
            }
        }
    }
}

impl Drop for LoopHandle {
    fn drop(&mut self) {
        self.stop();
    }
}

/// Runs `lp` on the thread `net`: turns until stopped, then shuts it.
pub(crate) fn start(lp: Loop) -> io::Result<LoopHandle> {
    let (stop, waker, log) = (lp.stop.clone(), lp.sink.waker.clone(), lp.log.clone());
    let (done, ended) = mpsc::channel::<()>();
    let thread = thread::Builder::new().name("net".into()).spawn(move || {
        // Dropped after `lp`, also in a panic, so a stop's wait covers the backend's end.
        let _done = done;
        let mut lp = lp;
        while !lp.stop.load(Acquire) {
            lp.turn(None);
        }
        lp.shut();
    })?;
    Ok(LoopHandle {
        stop,
        waker,
        thread: Some((thread, ended)),
        log,
    })
}

/// What a test sees of a `NullBackend`; equal by its flags' identity.
#[cfg(test)]
#[derive(Clone, Debug, Default)]
pub struct Probe {
    /// Connects succeed; else they are refused.
    pub accept: bool,
    /// Its deadline is always now, as a backend with work left over.
    pub busy: bool,
    closed: Arc<AtomicBool>,
    ended: Arc<AtomicBool>,
}

#[cfg(test)]
impl PartialEq for Probe {
    fn eq(&self, o: &Probe) -> bool {
        self.accept == o.accept
            && self.busy == o.busy
            && Arc::ptr_eq(&self.closed, &o.closed)
            && Arc::ptr_eq(&self.ended, &o.ended)
    }
}

#[cfg(test)]
impl Probe {
    /// `close_all` ran.
    pub(crate) fn closed(&self) -> bool {
        self.closed.load(Acquire)
    }

    /// The backend was dropped, with its loop.
    pub(crate) fn ended(&self) -> bool {
        self.ended.load(Acquire)
    }
}

/// A backend with no host: connects are accepted or refused, writes dropped, no UDP; a lookup is
/// NXDOMAIN, from a thread of its own after 50 ms.
#[cfg(test)]
pub(crate) struct NullBackend {
    probe: Probe,
    sink: EventSink,
}

#[cfg(test)]
impl Backend for NullBackend {
    fn connect(&mut self, id: ConnId, _to: SocketAddrV4) {
        self.sink.push(if self.probe.accept {
            Event::Connected(id)
        } else {
            Event::Closed(
                id,
                Some(NetError {
                    refused: true,
                    text: "no backend".into(),
                }),
            )
        });
    }

    fn write(&mut self, _id: ConnId, _data: &[u8]) {}

    fn end(&mut self, _id: ConnId) {}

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

    fn lookup(&mut self, id: QueryId, _name: &str) {
        let sink = self.sink.clone();
        thread::spawn(move || {
            thread::sleep(Duration::from_millis(50));
            sink.push(Event::Lookup(id, Err(LookupError::NotFound)));
        });
    }

    fn close_all(&mut self) {
        self.probe.closed.store(true, Release);
    }
}

#[cfg(test)]
impl LoopBackend for NullBackend {
    fn next_deadline(&self) -> Option<Instant> {
        self.probe.busy.then(Instant::now)
    }
}

#[cfg(test)]
impl Drop for NullBackend {
    fn drop(&mut self) {
        self.probe.ended.store(true, Release);
    }
}

#[cfg(test)]
mod tests {
    use std::net::Ipv4Addr;

    use super::*;
    use crate::console::Wake;
    use crate::netpolicy::Policy;
    use crate::netstack::{DEFAULT_MAC, DNS, GATEWAY, GATEWAY_MAC, Output};
    use crate::nettest::{
        BackendHarness, Guest, LoopHarness, arp_request, dns_query, parse, tcp, udp,
    };

    const SYN: u8 = 2;
    const RST: u8 = 4;
    const ACK: u8 = 16;

    fn null(accept: bool) -> (NetBackendKind, Probe) {
        let p = Probe {
            accept,
            ..Probe::default()
        };
        (NetBackendKind::Null(p.clone()), p)
    }

    fn null_harness(accept: bool) -> LoopHarness {
        LoopHarness::start(null(accept).0, Policy::open())
    }

    #[test]
    fn the_loop_answers_arp_from_the_send_queue() {
        let mut h = null_harness(false);
        h.send(arp_request(GATEWAY));
        let got = h.until(|f| !f.is_empty(), Duration::from_secs(1));
        assert_eq!(got.len(), 1);
        let f = &got[0].f;
        assert_eq!((got[0].ty, f[20], f[21]), (0x0806, 0, 2));
        assert_eq!(f[22..28], GATEWAY_MAC);
        let woke = h.control.wait_idle(Some(Duration::from_secs(1)));
        assert_eq!(woke, Wake::Net);
    }

    #[test]
    fn a_refused_connect_is_reset_in_the_same_turn() {
        let mut h = null_harness(false);
        let remote = Ipv4Addr::new(192, 0, 2, 1);
        h.send(tcp(40000, remote, 80, 1000, 0, SYN, &[], &[]));
        // One turn: the backend's Closed comes back from inside the stack's connect call.
        h.lp.turn(Some(Duration::from_secs(1)));
        let r = h.shared.take_rx().map(|f| parse(&f));
        let r = r.expect("a reset in the first turn");
        assert_eq!((r.flags, r.ack), (Some(RST | ACK), Some(1001)));
        let log = h.log.lock().unwrap().clone();
        assert_eq!(log, ["[net] tcp connect 192.0.2.1:80: no backend"]);
    }

    #[test]
    fn the_loop_retransmits_on_its_timer() {
        let mut h = null_harness(true);
        let remote = Ipv4Addr::new(192, 0, 2, 1);
        h.send(tcp(40000, remote, 80, 1000, 0, SYN, &[], &[]));
        let first = h.until(|f| !f.is_empty(), Duration::from_secs(1));
        let t = Instant::now();
        assert_eq!(first.len(), 1);
        assert_eq!(first[0].flags, Some(SYN | ACK));
        assert_eq!(first[0].ack, Some(1001));
        let second = h.until(|f| !f.is_empty(), Duration::from_secs(3));
        let gap = t.elapsed();
        assert!(
            gap >= Duration::from_millis(900) && gap <= Duration::from_secs(2),
            "{gap:?}"
        );
        assert_eq!(second[0].flags, Some(SYN | ACK));
        assert_eq!(second[0].seq, first[0].seq);
    }

    #[test]
    fn events_from_another_thread_reach_the_stack() {
        let mut h = null_harness(false);
        let t = Instant::now();
        h.send(udp(5353, DNS, 53, &dns_query("example.com", 1, 7)));
        let got = h.until(|f| !f.is_empty(), Duration::from_secs(1));
        let took = t.elapsed();
        assert!(took >= Duration::from_millis(50), "{took:?}");
        let r = &got[0];
        assert_eq!((r.src, r.sport, r.dport), (Some(DNS), Some(53), Some(5353)));
        assert_eq!(r.payload[..2], [0, 7]);
        assert_eq!(r.payload[3] & 0x0f, 3, "NXDOMAIN");
    }

    #[test]
    fn stop_closes_the_backend_and_ends_the_thread() {
        let (kind, probe) = null(false);
        let cfg = StackConfig {
            mac: DEFAULT_MAC,
            mtu: None,
            policy: Policy::open(),
            seed: 1,
        };
        let log: Log = Arc::new(|_: &str| {});
        let (lp, _shared) = Loop::new(cfg, Control::new(), &kind, log).unwrap();
        let mut handle = start(lp).unwrap();
        thread::sleep(Duration::from_millis(50));
        assert!(!probe.closed() && !probe.ended());
        let t = Instant::now();
        handle.stop();
        assert!(probe.closed(), "close_all ran");
        assert!(probe.ended(), "the thread ended");
        assert!(t.elapsed() < Duration::from_secs(1), "{:?}", t.elapsed());
    }

    #[test]
    fn the_receive_queue_holds_at_least_256_kib() {
        for (asked, cap) in [(1000, MIN_RX_QUEUE), (16 << 20, 16 << 20)] {
            let policy = Policy {
                rx_queue_bytes: asked,
                ..Policy::open()
            };
            let h = LoopHarness::start(null(false).0, policy);
            assert!(h.shared.output().fits(cap), "{asked}");
            assert!(!h.shared.output().fits(cap + 1), "{asked}");
        }
    }

    #[test]
    fn a_deadline_of_now_polls_without_waiting() {
        let p = Probe {
            busy: true,
            ..Probe::default()
        };
        let h = LoopHarness::start(NetBackendKind::Null(p), Policy::open());
        // Linux's epoll rounds a timeout under 1 ms up to 1 ms.
        for limit in [None, Some(Duration::from_secs(1))] {
            for _ in 0..100 {
                assert_eq!(h.lp.timeout(limit), Some(Duration::ZERO), "{limit:?}");
            }
        }
    }

    #[test]
    fn a_held_frame_at_the_least_queue_does_not_spin_the_loop() {
        let cell = Arc::new(Mutex::new(None));
        let c = cell.clone();
        let (kind, _) = null(true);
        let policy = Policy {
            rx_queue_bytes: 0,
            ..Policy::open()
        };
        let mut h = LoopHarness::with_backend(policy, move |registry, sink, log| {
            *c.lock().unwrap() = Some(sink.clone());
            make_backend(&kind, registry, sink, log)
        });
        let sink = cell.lock().unwrap().take().unwrap();
        // MSS 65495 and window scale 7: one segment as large as a frame goes, in the window.
        let opts = [2, 4, 0xff, 0xd7, 1, 3, 3, 7];
        Guest::connect(&mut h, 40000, (Ipv4Addr::new(192, 0, 2, 1), 80), &opts);
        assert!(h.run_for(Duration::from_millis(20)).is_empty());
        // The queue just under three quarters full: the room test passes, the frame does not fit.
        let mut fill = MIN_RX_QUEUE / 4 * 3 - 8;
        let mut out = h.shared.output();
        while fill > 0 {
            let n = fill.min(MAX_FRAME);
            assert!(out.push(vec![0; n]));
            fill -= n;
        }
        sink.push(Event::Data(ConnId(1), vec![1; 64 * 1024]));
        let end = Instant::now() + Duration::from_millis(200);
        let mut turns = 0;
        while Instant::now() < end {
            h.lp.turn(Some(end.saturating_duration_since(Instant::now())));
            turns += 1;
        }
        assert!(turns < 20, "{turns} turns in 200 ms");
    }

    #[test]
    fn the_null_backend_answers_lookups_from_its_own_thread() {
        let mut h = BackendHarness::new(|_, sink| NullBackend {
            probe: Probe::default(),
            sink,
        });
        let t = Instant::now();
        h.be.lookup(QueryId(3), "example.com");
        let got = h.until(|e| !e.is_empty(), Duration::from_secs(1));
        assert!(t.elapsed() >= Duration::from_millis(50));
        assert_eq!(got, [Event::Lookup(QueryId(3), Err(LookupError::NotFound))]);
    }
}
