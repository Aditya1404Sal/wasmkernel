// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The channel thread: a `mio` loop that owns, without locks, the vsock end, its connections, the
//! forwards' sockets and the timers; packets come from `VsockShared`, requests from `ChanApi`.

use std::collections::{HashMap, HashSet, VecDeque};
use std::io;
use std::net::SocketAddr;
use std::sync::atomic::{
    AtomicBool, AtomicU64,
    Ordering::{Acquire, Relaxed, Release},
};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use mio::{Events, Poll, Token, Waker};

use crate::console::Control;
use crate::disk::Log;
use crate::forward::{ForwardId, Forwards};
use crate::limits::ChannelLimits;
use crate::loopthread::LoopThread;
use crate::netloop::lock;
use crate::stream::{Completer, WakeFn};
use crate::tty::{Cmd, Detachable, Ends, OpenSpec, Session};
use crate::vsock::{ForwardSpec, VsockShared};
#[cfg(test)]
use crate::vsockhost::HostStats;
use crate::vsockhost::{ConnId, Event, VsockHost};
#[cfg(test)]
use std::sync::atomic::AtomicUsize;

/// The waker's token; the forwards' sockets have tokens from `Token(1)` on.
pub(crate) const WAKE: Token = Token(0);
/// API requests that wait for the loop; a sender past them waits for room.
pub(crate) const REQUESTS: usize = 1_024;

/// A session's name on the loop, given by `ChanApi::next_key`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct SessionKey(pub u64);

/// What an API caller asks of the loop; each is handled without waiting.
pub(crate) enum Request {
    /// Starts a session to kwtty; its results and streams are in `ends`.
    Open {
        key: SessionKey,
        spec: OpenSpec,
        ends: Box<Ends>,
    },
    /// A command to a session; one for a session that has gone is dropped.
    Cmd(SessionKey, Cmd),
    /// Listens now on the spec's host address; the address has the port it picked.
    Forward(ForwardSpec, Completer<ForwardResult>),
    /// Stops accepting on a forward; its connections go on.
    Unforward(ForwardId),
    /// Listens on a host port, accepts and holds; the count of connections held.
    #[cfg(test)]
    Hold(u32, Completer<Arc<AtomicUsize>>),
    #[cfg(test)]
    Stats(Completer<HostStats>),
    #[cfg(test)]
    Detachables(Completer<Vec<Detachable>>),
}

/// A forward's id and address, or the error of its bind (`io::Error` is not `Clone`).
pub(crate) type ForwardResult = Result<(ForwardId, SocketAddr), (io::ErrorKind, String)>;

struct ApiShared {
    queue: Mutex<VecDeque<Request>>,
    /// The loop took the queue, or shut.
    room: Condvar,
    waker: Arc<Waker>,
    down: AtomicBool,
    limits: ChannelLimits,
    next_key: AtomicU64,
    /// Sessions whose pipes moved since the loop's last turn.
    marked: Mutex<HashSet<SessionKey>>,
}

/// The API's end of the loop: any thread queues requests here.
#[derive(Clone)]
pub(crate) struct ChanApi(Arc<ApiShared>);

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

    pub(crate) fn next_key(&self) -> SessionKey {
        SessionKey(self.0.next_key.fetch_add(1, Relaxed) + 1)
    }

    /// A pipe of this session has data or room: it is pumped at the next turn. Never waits.
    pub(crate) fn mark(&self, key: SessionKey) {
        let first = {
            let mut m = lock(&self.0.marked);
            let first = m.is_empty();
            m.insert(key);
            first
        };
        // The loop takes the whole set each turn: only the first mark needs a wake.
        if first {
            self.wake();
        }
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

/// One channel loop: its Poll, waker, protocol end, sessions, forwards and queues. `start` runs
/// it on the thread `chan`; tests turn it by hand.
pub(crate) struct ChanLoop {
    pub(crate) host: VsockHost,
    poll: Poll,
    events: Events,
    shared: Arc<VsockShared>,
    api: ChanApi,
    log: Log,
    poll_failed: bool,
    sessions: HashMap<SessionKey, Session>,
    /// The session of each connection that a session holds.
    by_conn: HashMap<ConnId, SessionKey>,
    forwards: Forwards,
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
            next_key: AtomicU64::new(0),
            marked: Mutex::new(HashSet::new()),
        }));
        let a = api.clone();
        let mark = Arc::new(move |key| a.mark(key));
        let forwards = Forwards::new(poll.registry().try_clone()?, &limits, log.clone(), mark);
        let lp = ChanLoop {
            host: VsockHost::new(&limits, log.clone()),
            poll,
            events: Events::with_capacity(256),
            shared: shared.clone(),
            api: api.clone(),
            log,
            poll_failed: false,
            sessions: HashMap::new(),
            by_conn: HashMap::new(),
            forwards,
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
        self.forward_events(now);
        self.requests(now);
        self.pump_marked(now);
        self.pump_forwards(now);
        // One guest packet at a time, while the to-guest queue has room: a packet may need an
        // answer, and its events reach their users before the next packet is read.
        while self.pay(now) {
            let Some(pkt) = self.shared.take_from_guest(1).pop() else {
                break;
            };
            self.host.input(&pkt, now);
            self.flush(now);
        }
        // A room wake is served by the pay above.
        self.shared.take_room();
        self.host.on_timer(now);
        self.session_timers(now);
        self.flush(now);
        self.pay(now);
        self.shared.publish(&self.host.stats());
    }

    /// The poll's timeout: until the earliest of `limit` and the deadlines of the protocol end
    /// and the sessions.
    fn timeout(&self, limit: Option<Duration>) -> Option<Duration> {
        let start = Instant::now();
        let sessions = self.sessions.values().filter_map(Session::next_deadline);
        let deadline = [
            limit.and_then(|l| start.checked_add(l)),
            self.host.next_deadline(),
            sessions.min(),
        ]
        .into_iter()
        .flatten()
        .min();
        // Read after the deadlines, so that a deadline of now is a zero timeout.
        let now = Instant::now();
        deadline.map(|d| d.saturating_duration_since(now))
    }

    /// Every queued request, each handled without waiting.
    fn requests(&mut self, now: Instant) {
        let requests = std::mem::take(&mut *lock(&self.api.0.queue));
        if requests.is_empty() {
            return;
        }
        self.api.0.room.notify_all();
        for r in requests {
            self.handle(r, now);
            self.flush(now);
        }
    }

    fn handle(&mut self, r: Request, now: Instant) {
        match r {
            Request::Open { key, spec, ends } => self.open(key, spec, *ends, now),
            Request::Cmd(key, cmd) => self.with_session(key, |s, h| s.command(cmd, h, now)),
            Request::Forward(spec, done) => {
                done.complete(self.forward(&spec).map_err(|e| (e.kind(), e.to_string())));
            }
            Request::Unforward(id) => self.forwards.unlisten(id),
            #[cfg(test)]
            Request::Hold(port, done) => self.held.listen(&mut self.host, port, done),
            #[cfg(test)]
            Request::Stats(done) => done.complete(self.host.stats()),
            #[cfg(test)]
            Request::Detachables(done) => done.complete(self.detachables()),
        }
    }

    /// The live detachable sessions, in the order they opened: what a snapshot lists.
    #[allow(dead_code)] // used by item 6 (a snapshot's list)
    pub(crate) fn detachables(&self) -> Vec<Detachable> {
        let listed = |(&key, s): (&SessionKey, &Session)| Some((key, s.detachable()?));
        let mut live: Vec<_> = self.sessions.iter().filter_map(listed).collect();
        live.sort_by_key(|&(key, _)| key);
        live.into_iter().map(|(_, d)| d).collect()
    }

    /// The to-guest queue's room is the protocol end's budget: what it owes goes out. False, after
    /// `want_room`, when no budget is left; so the queue passes its cap by one packet at most.
    fn pay(&mut self, now: Instant) -> bool {
        self.host.set_budget(self.shared.to_guest_room(), now);
        self.flush(now);
        if self.host.budget() > 0 {
            return true;
        }
        self.shared.want_room();
        false
    }

    /// The protocol end's events to their users until none is left, then its packets to the
    /// guest's queue: none waits there, so the room read next counts them.
    fn flush(&mut self, now: Instant) {
        loop {
            let events = self.host.take_events();
            if events.is_empty() {
                break;
            }
            for ev in &events {
                #[cfg(test)]
                self.held.event(&mut self.host, ev);
                self.dispatch(ev, now);
            }
        }
        for p in self.host.take_packets() {
            self.shared.push_to_guest(p);
        }
    }

    /// An event to the session of its connection.
    fn dispatch(&mut self, ev: &Event, now: Instant) {
        let (Event::Established(id)
        | Event::ConnectFailed(id, _)
        | Event::Readable(id)
        | Event::Writable(id)
        | Event::Closed(id)) = ev
        else {
            return;
        };
        if let Some(&key) = self.by_conn.get(id) {
            self.with_session(key, |s, h| s.on_event(ev, h, now));
        }
    }

    /// Starts a session whose pipes mark it when they move.
    fn open(&mut self, key: SessionKey, spec: OpenSpec, ends: Ends, now: Instant) {
        let api = self.api.clone();
        let hook: WakeFn = Arc::new(move || api.mark(key));
        ends.on_move(&hook);
        let s = Session::start(spec, ends, &mut self.host, now);
        if let Some(id) = s.conn() {
            self.by_conn.insert(id, key);
        }
        if !s.is_over() {
            self.sessions.insert(key, s);
        }
    }

    /// Runs `f` on the session `key`, if it is still there; its connection's entry follows it,
    /// and a session that is over leaves both maps.
    fn with_session(&mut self, key: SessionKey, f: impl FnOnce(&mut Session, &mut VsockHost)) {
        let Some(s) = self.sessions.get_mut(&key) else {
            return;
        };
        let before = s.conn();
        f(s, &mut self.host);
        let (after, over) = (s.conn(), s.is_over());
        if before != after {
            if let Some(id) = before {
                self.by_conn.remove(&id);
            }
            if let Some(id) = after {
                self.by_conn.insert(id, key);
            }
        }
        if over {
            self.sessions.remove(&key);
        }
    }

    /// The sessions whose pipes moved since the last turn, and their forwarded connections.
    fn pump_marked(&mut self, now: Instant) {
        let keys = std::mem::take(&mut *lock(&self.api.0.marked));
        for key in keys {
            self.with_session(key, |s, h| s.pump(h, now));
            self.flush(now);
            self.forwards.mark(key);
        }
    }

    /// Listens on `spec`'s host address now; before `start`, the boot's forwards.
    pub(crate) fn forward(&mut self, spec: &ForwardSpec) -> io::Result<(ForwardId, SocketAddr)> {
        self.forwards.listen(spec)
    }

    /// The forwards' socket events; each connection they accept starts its CONNECT session.
    fn forward_events(&mut self, now: Instant) {
        let mut opens = Vec::new();
        for ev in self.events.iter().filter(|ev| ev.token() != WAKE) {
            let api = &self.api;
            self.forwards.ready(ev, &mut |spec, ends| {
                let key = api.next_key();
                opens.push((key, spec, ends));
                key
            });
        }
        for (key, spec, ends) in opens {
            self.open(key, spec, ends, now);
            self.flush(now);
        }
    }

    /// The forwards' connections that moved; a reset they ask for goes to its session.
    fn pump_forwards(&mut self, now: Instant) {
        let mut cmds = Vec::new();
        self.forwards.pump(&mut |key, cmd| cmds.push((key, cmd)));
        for (key, cmd) in cmds {
            self.with_session(key, |s, h| s.command(cmd, h, now));
            self.flush(now);
        }
    }

    /// Every session whose deadline has come.
    fn session_timers(&mut self, now: Instant) {
        let due: Vec<SessionKey> = self
            .sessions
            .iter()
            .filter(|(_, s)| s.next_deadline().is_some_and(|d| d <= now))
            .map(|(&key, _)| key)
            .collect();
        for key in due {
            self.with_session(key, |s, h| s.on_timer(h, now));
            self.flush(now);
        }
    }

    /// The machine ended: sessions end as the kernel's exit says, before the host's own events,
    /// then forwards reset their sockets; connections end ECONNABORTED, requests `Lost` or refused.
    pub(crate) fn shut(&mut self, reason: &str) {
        for s in self.sessions.values_mut() {
            s.kernel_exited(&mut self.host);
        }
        self.sessions.clear();
        self.by_conn.clear();
        self.forwards.shut();
        self.host.shutdown(reason);
        self.flush(Instant::now());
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

#[cfg(test)]
impl ChanLoop {
    pub(crate) fn sessions(&self) -> usize {
        self.sessions.len()
    }

    pub(crate) fn forwards(&self) -> &Forwards {
        &self.forwards
    }
}

/// The running thread of a `ChanLoop`. Dropping it stops the thread.
pub(crate) type ChanHandle = LoopThread;

/// Runs `lp` on the thread `chan`: turns until stopped, then shuts it.
pub(crate) fn start(lp: ChanLoop) -> io::Result<ChanHandle> {
    let stuck = "[host] vsock: the channel thread did not stop within 2 s; left running";
    let (waker, log) = (lp.api.0.waker.clone(), lp.log.clone());
    LoopThread::spawn("chan", stuck, waker, log, move |stop| {
        let mut lp = lp;
        while !stop.load(Acquire) {
            lp.turn(None);
        }
        lp.shut("the kernel exited");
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

    use std::io::ErrorKind;

    use super::*;
    use crate::console::Wake;
    use crate::limits::MIN_QUEUE;
    use crate::stream::{Lost, PipeEnd, Read, oneshot};
    use crate::tty::{
        Cmd, End, FEAT_PIPES, Mode, SessionCode, SessionError, T_DATA, T_STDERR, TTY_PORT,
    };
    use crate::ttytest::{Handles, ends, frame, opened, spec};
    use crate::vsockhost::{HEADER, OP_REQUEST, OP_RESPONSE, OP_RST, OP_RW};
    use crate::vsocktest::{GuestSock, LoopRig, Pkt, ops};

    const SEC: Duration = Duration::from_secs(1);
    const PIPE: usize = 262_144;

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
        handle.stop();
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
        assert!(api.is_down());
        let (c, w) = oneshot();
        assert!(!api.send(Request::Hold(7000, c)));
        assert!(matches!(w.wait(Some(SEC)), Some(Err(Lost))));
        assert!(lines.lock().unwrap().is_empty());
    }

    /// Turns the loop, dropping what it sends the guest, until `done` holds; panics past `limit`.
    fn turns_until(r: &mut LoopRig, done: impl Fn(&ChanLoop) -> bool, limit: Duration) {
        let end = Instant::now() + limit;
        while !done(&r.lp) {
            assert!(Instant::now() < end, "not done within {limit:?}");
            r.lp.turn(Some(Duration::from_millis(10)));
            while r.shared.take_to_guest().is_some() {}
        }
    }

    /// A session on pipes from the API, played by the test as kwtty up to OPENED.
    fn opened_session(r: &mut LoopRig) -> (GuestSock, Handles, SessionKey) {
        let (e, h) = ends(PIPE);
        let key = r.api.next_key();
        let open = Request::Open {
            key,
            spec: spec(Mode::Pipes),
            ends: Box::new(e),
        };
        assert!(r.api.send(open));
        let got = r.until(|p| !p.is_empty(), SEC);
        assert_eq!(ops(&got), [OP_REQUEST]);
        let mut g = GuestSock::new(TTY_PORT, got[0].h.src_port);
        g.take(&got[0]);
        g.established = true;
        assert!(r.guest(g.pkt(OP_RESPONSE, 0, &[])));
        let got = r.until(|p| !p.is_empty(), SEC);
        assert_eq!(ops(&got), [OP_RW], "OPEN");
        got.iter().for_each(|p| g.take(p));
        assert!(r.guest(g.data(&opened(FEAT_PIPES, 7, 0))));
        r.until(|_| h.opened.peek().is_some(), SEC);
        assert!(matches!(h.opened.peek(), Some(Ok(Ok(_)))));
        (g, h, key)
    }

    #[test]
    fn the_loop_runs_a_session_on_its_pipes_and_forgets_it_at_its_end() {
        let mut r = rig();
        let (mut g, h, key) = opened_session(&mut r);
        assert_eq!(r.lp.sessions(), 1);
        // A write to stdin marks the session: its DATA goes out at the next turn.
        assert_eq!(h.input.try_write(b"hi"), Ok(2));
        let got = r.until(|p| !p.is_empty(), SEC);
        let bytes: Vec<u8> = got.iter().flat_map(|p| p.data.clone()).collect();
        assert_eq!(bytes, frame(T_DATA, 0, b"hi"));
        // A command for a key that has no session is dropped.
        assert!(r.api.send(Request::Cmd(SessionKey(key.0 + 1), Cmd::Close)));
        r.lp.turn(Some(Duration::ZERO));
        assert_eq!((r.lp.sessions(), h.ended.peek()), (1, None));
        // The guest's output reaches its pipe; the guest's reset ends the session and it goes.
        assert!(r.guest(g.data(&frame(T_STDERR, 0, b"e"))));
        assert!(r.guest(g.pkt(OP_RST, 0, &[])));
        turns_until(&mut r, |lp| lp.sessions() == 0, SEC);
        assert_eq!(h.ended.peek(), Some(Ok(Ok(End::Lost))));
        assert_eq!(h.err.try_read(8), Read::Bytes(b"e".to_vec()));
        assert_eq!(r.lp.host.conn_count(), 0);
    }

    #[test]
    fn shut_ends_every_session_as_the_kernels_exit_does() {
        let mut r = rig();
        let (_g, open, _) = opened_session(&mut r);
        let (e, opening) = ends(PIPE);
        let key = r.api.next_key();
        assert!(r.api.send(Request::Open {
            key,
            spec: spec(Mode::Pipes),
            ends: Box::new(e),
        }));
        assert_eq!(ops(&r.until(|p| !p.is_empty(), SEC)), [OP_REQUEST]);
        assert_eq!(r.lp.sessions(), 2);
        r.lp.shut("the kernel exited");
        assert_eq!(r.lp.sessions(), 0);
        assert_eq!(open.ended.peek(), Some(Ok(Ok(End::Lost))));
        assert!(matches!(
            open.input.try_write(b"x"),
            Err(PipeEnd::Failed(ErrorKind::ConnectionAborted, _))
        ));
        let exited = SessionError::new(SessionCode::Econnaborted, "kwtty: the kernel exited");
        assert_eq!(opening.opened.peek(), Some(Ok(Err(exited))));
        // Later opens are refused, their results lost.
        let (e, late) = ends(PIPE);
        assert!(!r.api.send(Request::Open {
            key: r.api.next_key(),
            spec: spec(Mode::Pipes),
            ends: Box::new(e),
        }));
        assert_eq!(late.opened.peek(), Some(Err(Lost)));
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
