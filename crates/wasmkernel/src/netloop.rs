// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The network thread: a `mio` loop that owns the stack and the backend, so neither needs a lock.
//! It takes the guest's frames from `NetShared`, the backend's events from an `EventSink`, and
//! runs the timers of both.

use std::collections::VecDeque;
use std::io;
use std::sync::atomic::Ordering::Acquire;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use mio::{Events, Poll, Registry, Token, Waker};

use crate::console::Control;
use crate::disk::Log;
use crate::loopthread::LoopThread;
use crate::net::{Net, NetBackendKind, NetShared};
use crate::netdirect::{DirectBackend, DirectConfig};
use crate::netroutes::RoutesBackend;
use crate::netsni::PolicyBackend;
use crate::netstack::{Backend, Event, MAX_FRAME, NetStack, StackConfig};
#[cfg(test)]
use crate::netstack::{ConnId, FlowId, LookupError, NetError, QueryId};
use crate::netwisp::{WispBackend, WispConfig};
#[cfg(test)]
use std::net::SocketAddrV4;
#[cfg(test)]
use std::sync::atomic::{AtomicBool, Ordering::Release};

/// The waker's token; backends register their sockets from `Token(1)` on.
pub(crate) const WAKE: Token = Token(0);
/// The least receive-queue cap, four maximum frames: a frame that waits for room fits once the
/// guest has taken the queue down to three quarters.
pub(crate) const MIN_RX_QUEUE: usize = 4 * MAX_FRAME;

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

    /// A sink with a queue of its own and this one's waker: a wrapper's inner backend pushes
    /// there, and the wrapper passes its events on.
    pub(crate) fn detached(&self) -> EventSink {
        EventSink {
            events: Arc::default(),
            waker: self.waker.clone(),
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
    /// A wrapper moves its inner backends' events to its sink; the loop calls it before each take.
    fn pass_on(&mut self) {}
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

/// The backend `net` names: the inner one (none for `NoHost`), the name policy around it, then
/// the routes around both, so routed names never reach the policy.
pub(crate) fn make_backend(
    net: &Net,
    registry: Registry,
    sink: EventSink,
    log: Log,
) -> io::Result<Box<dyn LoopBackend>> {
    let routed = !net.routes.is_empty() || net.backend == NetBackendKind::NoHost;
    let mid_sink = if routed {
        sink.detached()
    } else {
        sink.clone()
    };
    let inner_sink = match &net.name_policy {
        Some(_) => mid_sink.detached(),
        None => mid_sink.clone(),
    };
    let inner = inner_backend(net, registry, inner_sink.clone(), log.clone());
    let mid = match (inner, &net.name_policy) {
        (Some(inner), Some(p)) => {
            let policy =
                PolicyBackend::new(inner, inner_sink, p.clone(), mid_sink.clone(), log.clone());
            Some(Box::new(policy) as Box<dyn LoopBackend>)
        }
        (inner, _) => inner,
    };
    match mid {
        Some(mid) if !routed => Ok(mid),
        mid => {
            let routes = RoutesBackend::new(mid, mid_sink, &net.routes, sink, log);
            Ok(Box::new(routes.map_err(io::Error::other)?))
        }
    }
}

/// The backend the guest's traffic leaves the host through; None without a host network.
fn inner_backend(
    net: &Net,
    registry: Registry,
    sink: EventSink,
    log: Log,
) -> Option<Box<dyn LoopBackend>> {
    match &net.backend {
        NetBackendKind::Direct => {
            // A connect by name (a route's other port) reaches only what the policy allows.
            let cfg = DirectConfig {
                policy: net.policy.clone(),
                ..DirectConfig::default()
            };
            Some(Box::new(DirectBackend::new(registry, sink, cfg)))
        }
        NetBackendKind::Wisp(url) => Some(Box::new(WispBackend::new(
            url,
            sink,
            log,
            WispConfig::default(),
        ))),
        NetBackendKind::NoHost => None,
        #[cfg(test)]
        NetBackendKind::Null(probe) => Some(Box::new(NullBackend {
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
    log: Log,
    poll_failed: bool,
}

impl Loop {
    /// Makes the Poll and waker, the `NetShared` (the policy's cap, at least `MIN_RX_QUEUE`; its
    /// wake is the waker) and the backend.
    pub(crate) fn new(
        cfg: StackConfig,
        control: Arc<Control>,
        net: &Net,
        log: Log,
    ) -> io::Result<(Loop, Arc<NetShared>)> {
        let backend_log = log.clone();
        let make = |registry, sink| make_backend(net, registry, sink, backend_log);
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
        // Events the stack's calls make go in the same turn, a wrapper's inner's too.
        loop {
            be.pass_on();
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
pub(crate) type LoopHandle = LoopThread;

/// Runs `lp` on the thread `net`: turns until stopped, then shuts it.
pub(crate) fn start(lp: Loop) -> io::Result<LoopHandle> {
    let stuck = "[host] net: the network thread did not stop within 2 s; left running";
    let (waker, log) = (lp.sink.waker.clone(), lp.log.clone());
    LoopThread::spawn("net", stuck, waker, log, move |stop| {
        let mut lp = lp;
        while !stop.load(Acquire) {
            lp.turn(None);
        }
        lp.shut();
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
    /// Each write comes back as `Data`, and an end as `End` and a clean `Closed`.
    pub echo: bool,
    closed: Arc<AtomicBool>,
    ended: Arc<AtomicBool>,
}

#[cfg(test)]
impl PartialEq for Probe {
    fn eq(&self, o: &Probe) -> bool {
        self.accept == o.accept
            && self.busy == o.busy
            && self.echo == o.echo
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

/// A backend with no host: connects are accepted or refused, writes dropped (or echoed), no UDP;
/// a lookup is NXDOMAIN, from a thread of its own after 50 ms.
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

    fn write(&mut self, id: ConnId, data: &[u8]) {
        if self.probe.echo {
            self.sink.push(Event::Data(id, data.to_vec()));
        }
    }

    fn end(&mut self, id: ConnId) {
        if self.probe.echo {
            self.sink.push(Event::End(id));
            self.sink.push(Event::Closed(id, None));
        }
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

    fn fail_connect(&mut self, id: ConnId, err: NetError) {
        self.sink.push(Event::Closed(id, Some(err)));
    }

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
    use crate::net::Net;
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
        let net = Net::cli(kind, None);
        let (lp, _shared) = Loop::new(cfg, Control::new(), &net, log).unwrap();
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
        let net = Net::cli(null(true).0, None);
        let policy = Policy {
            rx_queue_bytes: 0,
            ..Policy::open()
        };
        let mut h = LoopHarness::with_backend(policy, move |registry, sink, log| {
            *c.lock().unwrap() = Some(sink.clone());
            make_backend(&net, registry, sink, log)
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

    /// A wrapper as the routes and the name policy are: its inner backend's events come on a
    /// queue of its own and go on to the loop unchanged; `passed` names each.
    struct PassThrough {
        inner: Box<dyn LoopBackend>,
        events: EventSink,
        sink: EventSink,
        passed: Arc<Mutex<Vec<String>>>,
    }

    impl Backend for PassThrough {
        fn connect(&mut self, id: ConnId, to: SocketAddrV4) {
            self.inner.connect(id, to);
        }

        fn connect_host(&mut self, id: ConnId, host: &str, port: u16) {
            self.inner.connect_host(id, host, port);
        }

        fn write(&mut self, id: ConnId, data: &[u8]) {
            self.inner.write(id, data);
        }

        fn end(&mut self, id: ConnId) {
            self.inner.end(id);
        }

        fn destroy(&mut self, id: ConnId) {
            self.inner.destroy(id);
        }

        fn pause(&mut self, id: ConnId) {
            self.inner.pause(id);
        }

        fn resume(&mut self, id: ConnId) {
            self.inner.resume(id);
        }

        fn buffered(&self, id: ConnId) -> usize {
            self.inner.buffered(id)
        }

        fn has_udp(&self) -> bool {
            self.inner.has_udp()
        }

        fn udp_open(&mut self, id: FlowId, to: SocketAddrV4) {
            self.inner.udp_open(id, to);
        }

        fn udp_send(&mut self, id: FlowId, data: &[u8]) {
            self.inner.udp_send(id, data);
        }

        fn udp_close(&mut self, id: FlowId) {
            self.inner.udp_close(id);
        }

        fn lookup(&mut self, id: QueryId, name: &str) {
            self.inner.lookup(id, name);
        }

        fn fail_connect(&mut self, id: ConnId, err: NetError) {
            self.inner.fail_connect(id, err);
        }

        fn answers_name(&self, name: &str) -> bool {
            self.inner.answers_name(name)
        }

        fn is_name_address(&self, a: Ipv4Addr) -> bool {
            self.inner.is_name_address(a)
        }

        fn close_all(&mut self) {
            self.inner.close_all();
        }
    }

    impl LoopBackend for PassThrough {
        fn ready(&mut self, ev: &mio::event::Event) {
            self.inner.ready(ev);
        }

        fn woken(&mut self) {
            self.inner.woken();
        }

        fn pass_on(&mut self) {
            self.inner.pass_on();
            for ev in self.events.take() {
                let name = format!("{ev:?}");
                let name = name.split('(').next().unwrap_or_default().to_string();
                self.passed.lock().unwrap().push(name);
                self.sink.push(ev);
            }
        }

        fn next_deadline(&self) -> Option<Instant> {
            self.inner.next_deadline()
        }

        fn tick(&mut self, now: Instant) {
            self.inner.tick(now);
        }
    }

    #[test]
    fn a_wrapper_passes_its_inner_events_in_order() {
        const FIN: u8 = 1;
        let passed = Arc::new(Mutex::new(Vec::new()));
        let p = passed.clone();
        let probe = Probe {
            accept: true,
            echo: true,
            ..Probe::default()
        };
        let mut h = LoopHarness::with_backend(Policy::open(), move |registry, sink, log| {
            let events = sink.detached();
            let net = Net::cli(NetBackendKind::Null(probe), None);
            let inner = make_backend(&net, registry, events.clone(), log)?;
            Ok(Box::new(PassThrough {
                inner,
                events,
                sink,
                passed: p,
            }))
        });
        let remote = Ipv4Addr::new(192, 0, 2, 1);
        let guest =
            |seq, ack, flags, data: &[u8]| tcp(40000, remote, 80, seq, ack, flags, data, &[]);
        h.send(guest(1000, 0, SYN, &[]));
        // One turn: the inner's Connected comes through the wrapper from inside the connect call.
        h.lp.turn(Some(Duration::from_secs(1)));
        let r = h.shared.take_rx().map(|f| parse(&f));
        let r = r.expect("a SYN-ACK in the first turn");
        assert_eq!((r.flags, r.ack), (Some(SYN | ACK), Some(1001)));
        let ack = r.seq.unwrap().wrapping_add(1);
        // The ACK, three segments and the FIN, in one turn: the inner echoes each write and
        // ends and closes after the FIN, all inside the stack's calls.
        h.send(guest(1001, ack, ACK, &[]));
        let mut seq = 1001;
        for w in ["one", "two", "three"] {
            h.send(guest(seq, ack, ACK, w.as_bytes()));
            seq += w.len() as u32;
        }
        h.send(guest(seq, ack, FIN | ACK, &[]));
        h.lp.turn(Some(Duration::from_secs(1)));
        let mut got = Vec::new();
        while let Some(f) = h.shared.take_rx() {
            let r = parse(&f);
            if !r.payload.is_empty() {
                got.push(String::from_utf8(r.payload).unwrap());
            }
            if r.flags.unwrap() & FIN != 0 {
                got.push("FIN".to_string());
            }
        }
        assert_eq!(got, ["one", "two", "three", "FIN"]);
        let passed = passed.lock().unwrap().clone();
        assert_eq!(
            passed,
            ["Connected", "Data", "Data", "Data", "End", "Closed"]
        );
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
