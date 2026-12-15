// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The channel thread: a `mio` loop that owns, without locks, the vsock end, its connections, the
//! forwards' sockets, the 9p server and the timers; packets come from `VsockShared`, requests from
//! `ChanApi`, the 9p workers' results from `Results`.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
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
use serde_json::Value;

use crate::commands::{
    CMD_PORT, CommandCode, CommandDone, CommandError, CommandSpec, CommandTable,
};
use crate::console::Control;
use crate::disk::Log;
use crate::forward::{ForwardId, Forwards};
use crate::fs::Fs;
use crate::fswork::{Closer, Pool, Results};
use crate::guestrun::Op;
use crate::limits::ChannelLimits;
use crate::loopthread::LoopThread;
use crate::mounts::{Gate, MountError, MountId, MountInfo, MountSpec, MountTable, Restored};
use crate::netloop::lock;
use crate::p9::{self, ExportId, ExportOpts, Note, P9Server, StatCounters};
use crate::snapshot::TtySession;
use crate::stream::{Completer, WakeFn};
use crate::tty::{
    Cmd, Detachable, Ends, Mode, OpenSpec, Session, SessionCode, SessionError, aborted, kernel_gone,
};
use crate::vsock::{ForwardSpec, VsockShared};
use crate::vsockapi::{ConnSink, ListenerId, RawConns, RawParts};
use crate::vsockhost::{ConnId, Event, HostStats, VsockError, VsockHost};
#[cfg(test)]
use std::sync::atomic::AtomicUsize;

/// The waker's token; the forwards' sockets have tokens from `Token(1)` on.
pub(crate) const WAKE: Token = Token(0);
/// API requests that wait for the loop; a sender past them waits for room.
pub(crate) const REQUESTS: usize = 1_024;
/// A removed export's backend call still running this long after gets one log line.
const STUCK_AFTER: Duration = Duration::from_secs(2);
/// How long the machine's end waits for the backends' `close` and the files' drops.
const CLOSE_WAIT: Duration = Duration::from_secs(1);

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
    /// Serves a file system and mounts it in the guest.
    Mount {
        spec: MountSpec,
        done: Completer<Result<MountInfo, MountError>>,
    },
    /// Unmounts in the guest and stops serving; a mount that is gone is Ok.
    Unmount {
        id: MountId,
        timeout: Duration,
        done: Completer<Result<(), MountError>>,
    },
    Mounts(Completer<Vec<MountInfo>>),
    /// Adds or replaces a host command; a new name waits for its sync.
    AddCommand {
        spec: CommandSpec,
        timeout: Duration,
        done: CommandDone,
    },
    /// Removes a host command; a name the table lacks is Ok.
    RemoveCommand {
        name: String,
        timeout: Duration,
        done: CommandDone,
    },
    /// The host commands' names, in the order they were added.
    Commands(Completer<Vec<String>>),
    /// Listens on a host vsock port: for `accept`, or for the service sink's connections.
    Listen {
        port: u32,
        sink: Option<ConnSink>,
        done: Completer<Result<ListenerId, VsockError>>,
    },
    /// Stops a raw listener; its waiting accepts end and its backlog is reset.
    Unlisten(ListenerId),
    /// The next connection of a raw listener; None once it is closed.
    Accept {
        listener: ListenerId,
        done: Completer<Option<RawParts>>,
    },
    /// Connects to a guest port as a raw connection.
    RawConnect {
        port: u32,
        timeout: Duration,
        done: Completer<Result<RawParts, VsockError>>,
    },
    /// The vsock counts.
    Stats(Completer<HostStats>),
    /// At the snapshot point: the mounts and the detachable sessions, or why they cannot be
    /// saved now (a 9p request in flight, a mount still being made).
    SaveState(Completer<Result<ChanState, String>>),
    /// A restore, before the kernel runs: the saved mounts served again on the connections they
    /// had, the given mounts the snapshot lacks mounted as at a boot; the kept (guest port, host
    /// port) pairs, or why the saved mounts cannot be served.
    RestoreState {
        mounts: Option<Value>,
        given: Vec<MountSpec>,
        done: Completer<Result<Vec<(u32, u32)>, String>>,
    },
    /// Every connection not closed, as (guest port, host port): what a JIT reset keeps.
    KeepAll(Completer<Vec<(u32, u32)>>),
    /// Holds the loop thread for a while, as a loop that does not answer.
    #[cfg(test)]
    Stall(Duration),
    /// Listens on a host port, accepts and holds; the count of connections held.
    #[cfg(test)]
    Hold(u32, Completer<Arc<AtomicUsize>>),
    #[cfg(test)]
    Detachables(Completer<Vec<Detachable>>),
    /// The opens that wait at the gate.
    #[cfg(test)]
    Gated(Completer<usize>),
}

/// What the guest channel adds to a snapshot: the host file systems' state (Node's
/// `MountsSnapshot`, None without a mount) and the detachable sessions (the header's `ttys`).
#[derive(Debug, Default)]
pub(crate) struct ChanState {
    pub mounts: Option<Value>,
    pub ttys: Vec<TtySession>,
}

/// Whether an exec, spawn or connect may start.
enum Verdict {
    Open,
    Waiting,
    Fail(SessionError),
}

/// A forward's id and address, or the error of its bind (`io::Error` is not `Clone`).
pub(crate) type ForwardResult = Result<(ForwardId, SocketAddr), ForwardError>;

/// A bind's `io::Error` as parts: its errno when it has one, else its kind and text.
#[derive(Clone, Debug)]
pub(crate) struct ForwardError {
    errno: Option<i32>,
    kind: io::ErrorKind,
    message: String,
}

impl From<&io::Error> for ForwardError {
    fn from(e: &io::Error) -> ForwardError {
        ForwardError {
            errno: e.raw_os_error(),
            kind: e.kind(),
            message: e.to_string(),
        }
    }
}

impl From<ForwardError> for io::Error {
    fn from(e: ForwardError) -> io::Error {
        match e.errno {
            Some(n) => io::Error::from_raw_os_error(n),
            None => io::Error::new(e.kind, e.message),
        }
    }
}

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
    /// The counts at the machine's end, for a caller that asks after it.
    last_stats: Mutex<Option<HostStats>>,
    /// The loop's log for the services that run on threads; let go at the loop's end.
    log: Mutex<Option<Log>>,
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

    /// Queues `r` without waiting: false, and `r` dropped, once the loop has shut or while
    /// `REQUESTS` wait. CPU 0's bounded asks (S4) go this way.
    pub(crate) fn try_send(&self, r: Request) -> bool {
        let a = &*self.0;
        let mut q = lock(&a.queue);
        if a.down.load(Acquire) || q.len() >= REQUESTS {
            drop(q);
            // `r` is dropped at the return, after the guard: its drop may run a hook.
            return false;
        }
        let first = q.is_empty();
        q.push_back(r);
        drop(q);
        if first {
            self.wake();
        }
        true
    }

    /// Queues `r` from the loop thread itself, which never waits for room: it is who makes it.
    /// One per connection the loop gives up, so the queue stays within the connection caps.
    pub(crate) fn queue_local(&self, r: Request) {
        let mut q = lock(&self.0.queue);
        if self.0.down.load(Acquire) {
            return;
        }
        q.push_back(r);
        drop(q);
        self.wake();
    }

    pub(crate) fn wake(&self) {
        let _ = self.0.waker.wake();
    }

    /// The machine's log, for a service that runs on threads of its own.
    pub(crate) fn log(&self) -> Option<Log> {
        lock(&self.0.log).clone()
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

    /// The vsock counts the loop left at the machine's end.
    pub(crate) fn last_stats(&self) -> Option<HostStats> {
        *lock(&self.0.last_stats)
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
        let log = lock(&self.0.log).take();
        drop(log);
    }
}

/// What the mount table borrows from the loop for one call: the 9p server, the vsock end and the
/// exports' workers, and the Closer that every `Fs` goes to when it is let go.
pub(crate) struct LoopParts<'a> {
    pub(crate) p9: &'a mut P9Server,
    pub(crate) host: &'a mut VsockHost,
    pools: &'a mut BTreeMap<ExportId, (String, Pool)>,
    results: &'a Arc<Results>,
    closer: &'a mut Option<Closer>,
    log: &'a Log,
    limits: &'a ChannelLimits,
}

impl LoopParts<'_> {
    /// Serves `fs` under the next name ("fs1", "fs2", ...) with workers of its own; the first
    /// export listens on 564. The fid and open-file caps are the limits'.
    pub(crate) fn add_export(
        &mut self,
        fs: Arc<dyn Fs>,
        opts: ExportOpts,
        stats: Arc<StatCounters>,
    ) -> Result<(ExportId, String), VsockError> {
        let opts = ExportOpts {
            fids: self.limits.p9_fids,
            open_files: self.limits.p9_open_files,
            ..opts
        };
        let (id, name) = match self.p9.add(self.host, fs.clone(), opts, stats) {
            Ok(added) => added,
            Err(e) => {
                // `fs` may be the caller's last clone.
                self.let_go(p9::Release {
                    files: Vec::new(),
                    fs: Some(fs),
                    close: false,
                });
                return Err(e);
            }
        };
        let log = self.log;
        self.closer.get_or_insert_with(|| Closer::new(log.clone()));
        let pool = Pool::new(&name, self.results.clone());
        self.pools.insert(id, (name.clone(), pool));
        Ok((id, name))
    }

    /// Stops serving `id`: its connection is reset, its workers end after their calls (one still
    /// in a call 2 s later is logged), and what it held is let go on the Closer. The caller
    /// flushes.
    pub(crate) fn remove_export(&mut self, id: ExportId) {
        self.p9.remove(id, self.host, Instant::now());
        if let Some((name, pool)) = self.pools.remove(&id) {
            let busy = pool.busy();
            pool.close();
            if let Some(c) = &*self.closer {
                c.watch(name, busy, STUCK_AFTER);
            }
        }
    }

    /// Files and backends are dropped (and closed) on the Closer's thread, never here.
    pub(crate) fn let_go(&mut self, r: p9::Release) {
        let log = self.log;
        self.closer
            .get_or_insert_with(|| Closer::new(log.clone()))
            .send(r);
    }

    /// Anything else the loop must not drop (a host command's handler) goes the same way.
    pub(crate) fn let_go_any(&mut self, v: Box<dyn Send>) {
        let log = self.log;
        self.closer
            .get_or_insert_with(|| Closer::new(log.clone()))
            .send_any(v);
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
    /// The 9p server on port 564, which listens from the first export on.
    p9: P9Server,
    /// Each export's name and workers.
    pools: BTreeMap<ExportId, (String, Pool)>,
    /// The workers' results; a batch's first wakes the loop.
    results: Arc<Results>,
    /// Lets go of files and backends off the loop; started by the first export.
    closer: Option<Closer>,
    /// The host file systems mounted in the guest.
    mounts: MountTable,
    /// The host commands, and the listener of port 1020 once the first is added.
    commands: CommandTable,
    cmd_listener: Option<ListenerId>,
    /// The raw vsock listeners, and the raw connections.
    raw: RawConns,
    /// Opens held until the machine's own mounts have finished.
    gated: Vec<(SessionKey, OpenSpec, Ends)>,
    /// Jobs handed to workers, and results taken back.
    #[cfg(test)]
    p9_jobs: (usize, usize),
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
        let w = waker.clone();
        let results = Results::new(Arc::new(move || {
            let _ = w.wake();
        }));
        let shared = VsockShared::new(control, &limits, wake);
        let api = ChanApi(Arc::new(ApiShared {
            queue: Mutex::new(VecDeque::new()),
            room: Condvar::new(),
            waker,
            down: AtomicBool::new(false),
            limits: limits.clone(),
            next_key: AtomicU64::new(0),
            marked: Mutex::new(HashSet::new()),
            last_stats: Mutex::new(None),
            log: Mutex::new(Some(log.clone())),
        }));
        let a = api.clone();
        let mark = Arc::new(move |key| a.mark(key));
        let forwards = Forwards::new(poll.registry().try_clone()?, &limits, log.clone(), mark);
        let p9 = P9Server::new(log.clone());
        let mounts = MountTable::new(&limits, log.clone(), api.clone());
        let commands = CommandTable::new(&limits, log.clone(), api.clone());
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
            p9,
            pools: BTreeMap::new(),
            results,
            closer: None,
            mounts,
            commands,
            cmd_listener: None,
            raw: RawConns::default(),
            gated: Vec::new(),
            #[cfg(test)]
            p9_jobs: (0, 0),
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
        self.p9_results(now);
        self.take_guest_packets(now);
        // A room wake is served by the pay above.
        self.shared.take_room();
        self.host.on_timer(now);
        if self.p9.next_deadline().is_some_and(|d| d <= now) {
            self.p9.on_timer(&mut self.host, now);
        }
        self.session_timers(now);
        self.raw.on_timers(&mut self.host, now);
        self.run_tables(now);
        self.flush(now);
        self.pay(now);
        self.shared.publish(&self.host.stats());
    }

    /// The poll's timeout: until the earliest of `limit` and the deadlines of the protocol end,
    /// the 9p server and the sessions.
    fn timeout(&self, limit: Option<Duration>) -> Option<Duration> {
        let start = Instant::now();
        let sessions = self.sessions.values().filter_map(Session::next_deadline);
        let deadline = [
            limit.and_then(|l| start.checked_add(l)),
            self.host.next_deadline(),
            self.p9.next_deadline(),
            self.mounts.next_deadline(),
            self.commands.next_deadline(),
            self.raw.next_deadline(),
            self.forwards.next_deadline(),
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
            Request::Cmd(key, cmd) => self.command(key, cmd, now),
            Request::Forward(spec, done) => {
                done.complete(self.forward(&spec).map_err(|e| ForwardError::from(&e)));
            }
            Request::Unforward(id) => self.forwards.unlisten(id),
            Request::Mount { spec, done } => self.mount(spec, false, Some(done), now),
            Request::Unmount { id, timeout, done } => {
                self.mounts.unmount(id, timeout, done, now);
                self.run_tables(now);
            }
            Request::Mounts(done) => done.complete(self.mounts.list()),
            Request::AddCommand {
                spec,
                timeout,
                done,
            } => self.add_command(spec, timeout, done, now),
            Request::RemoveCommand {
                name,
                timeout,
                done,
            } => {
                let (_, commands, mut lp) = self.parts();
                commands.remove(&name, timeout, done, &mut lp, now);
                self.run_tables(now);
            }
            Request::Commands(done) => done.complete(self.commands.names()),
            Request::Listen { port, sink, done } => done.complete(self.listen(port, sink)),
            Request::Unlisten(id) => self.raw.remove_listener(id, &mut self.host, now),
            Request::Accept { listener, done } => {
                self.raw
                    .accept(listener, done, &mut self.host, &self.api, now);
            }
            Request::RawConnect {
                port,
                timeout,
                done,
            } => self
                .raw
                .connect(port, timeout, done, &mut self.host, &self.api, now),
            Request::Stats(done) => done.complete(self.host.stats()),
            Request::SaveState(done) => done.complete(self.save_state(now)),
            Request::RestoreState {
                mounts,
                given,
                done,
            } => done.complete(self.restore_state(mounts.as_ref(), given, now)),
            Request::KeepAll(done) => done.complete(self.keep_all(now)),
            #[cfg(test)]
            Request::Stall(d) => thread::sleep(d),
            #[cfg(test)]
            Request::Hold(port, done) => self.held.listen(&mut self.host, port, done),
            #[cfg(test)]
            Request::Detachables(done) => done.complete(self.detachables()),
            #[cfg(test)]
            Request::Gated(done) => done.complete(self.gated.len()),
        }
    }

    /// One guest packet at a time, while the to-guest queue has room: a packet may need an
    /// answer, and its events reach their users before the next packet is read.
    fn take_guest_packets(&mut self, now: Instant) {
        while self.pay(now) {
            let Some(pkt) = self.shared.take_from_guest(1).pop() else {
                break;
            };
            self.host.input(&pkt, now);
            self.flush(now);
        }
    }

    /// At the snapshot point: the guest packets still queued are taken first, so a kept
    /// connection's counters count them; then the mounts and the detachable sessions.
    fn save_state(&mut self, now: Instant) -> Result<ChanState, String> {
        self.take_guest_packets(now);
        if self.shared.guest_packets_waiting() {
            return Err("vsock packets".into());
        }
        let (table, _, lp) = self.parts();
        let mounts = table.save(&lp)?;
        let ttys = self.detachables().into_iter().map(|d| TtySession {
            id: d.id,
            pid: d.pid,
            pts: d.pts,
            cols: d.size.cols,
            rows: d.size.rows,
        });
        Ok(ChanState {
            mounts,
            ttys: ttys.collect(),
        })
    }

    /// A JIT reset: the guest packets still queued go first (the guest sent them before the
    /// copy, so a connect it asked for is kept), then every connection not closed.
    fn keep_all(&mut self, now: Instant) -> Vec<(u32, u32)> {
        self.take_guest_packets(now);
        self.host.established()
    }

    /// A restore (Node's `restoreMounts`, then `mountAll` of the rest): the kept pairs.
    fn restore_state(
        &mut self,
        saved: Option<&Value>,
        given: Vec<MountSpec>,
        now: Instant,
    ) -> Result<Vec<(u32, u32)>, String> {
        let (table, _, mut lp) = self.parts();
        let Restored { keep, rest } = table.restore(saved, given, &mut lp, now)?;
        self.boot_mounts(rest);
        Ok(keep)
    }

    /// The live detachable sessions, in the order they opened: what a snapshot lists.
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

    /// The protocol end's events to their users until none is left, the 9p server's jobs and
    /// releases to their threads, then the packets to the guest's queue: none waits there, so the
    /// room read next counts them.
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
        self.p9_hand_off();
        for p in self.host.take_packets() {
            self.shared.push_to_guest(p);
        }
    }

    /// An event to the session or raw connection that has its connection; `Incoming` to the
    /// raw listener or sink of its port; the others go to the 9p server, which takes
    /// `Incoming(564)` and its own connections' events and ignores the rest.
    fn dispatch(&mut self, ev: &Event, now: Instant) {
        let owner = match ev {
            Event::Incoming(port) => {
                if self.raw.owns_port(*port) {
                    return self.raw.incoming(*port, &mut self.host, &self.api, now);
                }
                None
            }
            Event::Established(id)
            | Event::ConnectFailed(id, _)
            | Event::Readable(id)
            | Event::Writable(id)
            | Event::Closed(id) => {
                if self.raw.owns(*id) {
                    return self.raw.on_event(ev, &mut self.host, now);
                }
                self.by_conn.get(id).copied()
            }
        };
        match owner {
            Some(key) => self.with_session(key, |s, h| s.on_event(ev, h, now)),
            None => self.p9.on_event(ev, &mut self.host, now),
        }
    }

    /// Listens on `port` for `accept`, or for `sink`.
    fn listen(&mut self, port: u32, sink: Option<ConnSink>) -> Result<ListenerId, VsockError> {
        self.host.listen(port)?;
        Ok(self.raw.add_listener(port, sink))
    }

    /// Hands the connections to `port` to `sink`, on the loop: before `start` or on the loop
    /// thread; the sink is this crate's code and never blocks.
    pub(crate) fn serve_port(
        &mut self,
        port: u32,
        sink: ConnSink,
    ) -> Result<ListenerId, VsockError> {
        self.listen(port, Some(sink))
    }

    /// Starts a session, unless it is exec, spawn or connect while the machine's own mounts run:
    /// then it waits. ATTACH never does.
    fn open(&mut self, key: SessionKey, spec: OpenSpec, ends: Ends, now: Instant) {
        if spec.mode == Mode::Attach {
            return self.open_now(key, spec, ends, now);
        }
        match self.verdict() {
            Verdict::Open => self.open_now(key, spec, ends, now),
            Verdict::Waiting => self.gated.push((key, spec, ends)),
            Verdict::Fail(e) => self.fail_open(key, ends, e),
        }
    }

    /// The gates in Node's order: the machine's own mounts, then its own commands. A mount's
    /// failure is the one the calls hear; the commands' is then only logged.
    fn verdict(&mut self) -> Verdict {
        match self.mounts.gate() {
            Gate::Waiting => Verdict::Waiting,
            Gate::Failed(e) => {
                self.commands.forgive();
                Verdict::Fail(SessionError::new(SessionCode::Mount(e.code), e.message))
            }
            Gate::Open => match self.commands.gate() {
                Gate::Open => Verdict::Open,
                Gate::Waiting => Verdict::Waiting,
                Gate::Failed(e) => {
                    Verdict::Fail(SessionError::new(SessionCode::Command(e.code), e.message))
                }
            },
        }
    }

    /// The open that waited at the gate failed with the gate's own error.
    fn fail_open(&mut self, key: SessionKey, ends: Ends, e: SessionError) {
        ends.fail(e);
        // A forward's connection hears of it at its next pump.
        self.api.mark(key);
    }

    /// A command to a session, or to an open that waits at the gate: it fails there on a cancel,
    /// close or reset.
    fn command(&mut self, key: SessionKey, cmd: Cmd, now: Instant) {
        if self.raw.has(key) {
            return self.raw.command(key, cmd, &mut self.host, now);
        }
        let Some(at) = self.gated.iter().position(|g| g.0 == key) else {
            return self.with_session(key, |s, h| s.command(cmd, h, now));
        };
        if matches!(cmd, Cmd::Cancel | Cmd::Close | Cmd::Reset) {
            let (key, _, ends) = self.gated.remove(at);
            ends.fail(aborted());
            self.api.mark(key);
        }
    }

    /// Starts a session whose pipes mark it when they move.
    fn open_now(&mut self, key: SessionKey, spec: OpenSpec, ends: Ends, now: Instant) {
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
            self.raw.pump(key, &mut self.host, now);
            self.flush(now);
            self.forwards.mark(key);
        }
    }

    /// Listens on `spec`'s host address now; before `start`, the boot's forwards.
    pub(crate) fn forward(&mut self, spec: &ForwardSpec) -> io::Result<(ForwardId, SocketAddr)> {
        self.forwards.listen(spec)
    }

    /// The forwards' socket events and accept retries; each connection they accept starts its
    /// CONNECT session.
    fn forward_events(&mut self, now: Instant) {
        let mut opens = Vec::new();
        let api = &self.api;
        let mut open = |spec, ends| {
            let key = api.next_key();
            opens.push((key, spec, ends));
            key
        };
        for ev in self.events.iter().filter(|ev| ev.token() != WAKE) {
            self.forwards.ready(ev, now, &mut open);
        }
        self.forwards.on_timer(now, &mut open);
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
            self.command(key, cmd, now);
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

    /// The parts of the loop that the tables work with, and the tables.
    fn parts(&mut self) -> (&mut MountTable, &mut CommandTable, LoopParts<'_>) {
        let parts = LoopParts {
            p9: &mut self.p9,
            host: &mut self.host,
            pools: &mut self.pools,
            results: &self.results,
            closer: &mut self.closer,
            log: &self.log,
            limits: &self.api.0.limits,
        };
        (&mut self.mounts, &mut self.commands, parts)
    }

    /// Adds a host command: the first one serves port 1020.
    fn add_command(
        &mut self,
        spec: CommandSpec,
        timeout: Duration,
        done: CommandDone,
        now: Instant,
    ) {
        if let Err(e) = self.serve_commands() {
            return done.complete(Err(e));
        }
        let (_, commands, mut lp) = self.parts();
        commands.add(spec, timeout, done, &mut lp, now);
        self.run_tables(now);
    }

    /// Listens on port 1020 for the guest's `kwcmd`, once.
    fn serve_commands(&mut self) -> Result<(), CommandError> {
        if self.cmd_listener.is_some() {
            return Ok(());
        }
        let sink = self.commands.sink();
        let id = self.serve_port(CMD_PORT, sink).map_err(|e| CommandError {
            code: CommandCode::Eaddrinuse,
            message: format!(
                "cannot serve host commands on vsock port {CMD_PORT}: {}",
                e.message
            ),
        })?;
        self.cmd_listener = Some(id);
        Ok(())
    }

    /// The machine's own commands: listened on and added before the kernel runs; exec, spawn and
    /// connect wait for their sync, after the mounts'.
    pub(crate) fn boot_commands(&mut self, specs: Vec<CommandSpec>) {
        if specs.is_empty() {
            return;
        }
        let now = Instant::now();
        let listened = self.serve_commands();
        let (_, commands, mut lp) = self.parts();
        match listened {
            Ok(()) => commands.boot(specs, &mut lp, now),
            Err(e) => commands.boot_failed(e),
        }
        self.run_tables(now);
    }

    /// Serves `fs` as a mount in the guest; its result goes to `done`.
    fn mount(
        &mut self,
        spec: MountSpec,
        boot: bool,
        done: Option<Completer<Result<MountInfo, MountError>>>,
        now: Instant,
    ) {
        let (table, _, mut lp) = self.parts();
        table.mount(spec, boot, done, &mut lp, now);
        self.run_tables(now);
    }

    /// The machine's own mounts: started before the kernel runs, all at once. Exec, spawn and
    /// connect wait until they have all finished.
    pub(crate) fn boot_mounts(&mut self, specs: Vec<MountSpec>) {
        let now = Instant::now();
        for spec in specs {
            let (table, _, mut lp) = self.parts();
            table.mount(spec, true, None, &mut lp, now);
        }
        self.run_tables(now);
    }

    /// The tables' turn, until they have nothing more to start; then the gate.
    fn run_tables(&mut self, now: Instant) {
        loop {
            let (mounts, commands, mut lp) = self.parts();
            let mut ops = mounts.turn(&mut lp, now);
            ops.extend(commands.turn(&mut lp, now));
            if ops.is_empty() {
                break;
            }
            for op in ops {
                match op {
                    Op::Open(key, spec, ends) => self.open_now(key, spec, *ends, now),
                    Op::Cmd(key, cmd) => self.with_session(key, |s, h| s.command(cmd, h, now)),
                }
                self.flush(now);
            }
        }
        self.flush(now);
        self.release_gate(now);
    }

    /// When the boot mounts and commands have finished, the opens that waited run, or fail with
    /// the first failure; later opens run.
    fn release_gate(&mut self, now: Instant) {
        let verdict = match self.verdict() {
            Verdict::Waiting => return,
            Verdict::Open => None,
            Verdict::Fail(e) => Some(e),
        };
        for (key, spec, ends) in std::mem::take(&mut self.gated) {
            match &verdict {
                None => self.open_now(key, spec, ends, now),
                Some(e) => self.fail_open(key, ends, e.clone()),
            }
            self.flush(now);
        }
    }

    /// Serves `fs` under the next name ("fs1", "fs2", ...) with workers of its own; the first
    /// export listens on 564. The fid and open-file caps are the limits'.
    #[cfg(test)]
    pub(crate) fn add_export(
        &mut self,
        fs: Arc<dyn Fs>,
        opts: ExportOpts,
        stats: Arc<StatCounters>,
    ) -> Result<(ExportId, String), VsockError> {
        self.parts().2.add_export(fs, opts, stats)
    }

    /// Stops serving `id`: its connection is reset, its workers end after their calls (one still
    /// in a call 2 s later is logged), and what it held is let go on the Closer.
    #[cfg(test)]
    pub(crate) fn remove_export(&mut self, id: ExportId) {
        self.parts().2.remove_export(id);
        self.flush(Instant::now());
    }

    /// The server's jobs to their export's workers; what it lets go to the Closer; a connection
    /// that came or went to the mount table.
    fn p9_hand_off(&mut self) {
        loop {
            let jobs = self.p9.take_jobs();
            let notes = self.p9.take_notes();
            if jobs.is_empty() && notes.is_empty() {
                return;
            }
            for (id, job) in jobs {
                #[cfg(test)]
                {
                    self.p9_jobs.0 += 1;
                }
                // Every export has its pool, and `P9Server::remove` takes the jobs not handed out
                // yet.
                let results = &self.results;
                let (_, pool) = self.pools.entry(id).or_insert_with(|| {
                    let name = format!("fs{}", id.0);
                    let pool = Pool::new(&name, results.clone());
                    (name, pool)
                });
                pool.push(job);
            }
            for note in notes {
                let (table, _, mut lp) = self.parts();
                match note {
                    Note::Release(r) => lp.let_go(r),
                    Note::Connected(id, up) => table.connected(id, up, &mut lp),
                }
            }
        }
    }

    /// The workers' results, each committed by the server; a Done may hold an opened file, so
    /// every one goes to `done`.
    fn p9_results(&mut self, now: Instant) {
        for d in self.results.take() {
            #[cfg(test)]
            {
                self.p9_jobs.1 += 1;
            }
            self.p9.done(d, &mut self.host, now);
            self.flush(now);
        }
    }

    /// The machine ended: sessions end as the kernel's exit says, before the host's own events,
    /// then forwards reset their sockets and every export is removed; connections end
    /// ECONNABORTED, requests `Lost` or refused. Last, up to 1 s for the backends' `close`.
    pub(crate) fn shut(&mut self, reason: &str) {
        if let Some(id) = self.cmd_listener.take() {
            self.raw.remove_listener(id, &mut self.host, Instant::now());
        }
        let (_, commands, mut lp) = self.parts();
        commands.shutdown(&mut lp);
        self.flush(Instant::now());
        for (key, _, ends) in std::mem::take(&mut self.gated) {
            ends.fail(kernel_gone());
            self.api.mark(key);
        }
        for s in self.sessions.values_mut() {
            s.kernel_exited(&mut self.host);
        }
        self.sessions.clear();
        self.by_conn.clear();
        self.raw.kernel_exited(&mut self.host);
        self.forwards.shut();
        let (table, _, mut lp) = self.parts();
        table.shutdown(&mut lp);
        let exports: Vec<ExportId> = self.pools.keys().copied().collect();
        for id in exports {
            self.parts().2.remove_export(id);
            self.flush(Instant::now());
        }
        self.p9.shutdown(&mut self.host);
        self.host.shutdown(reason);
        let now = Instant::now();
        self.flush(now);
        *lock(&self.api.0.last_stats) = Some(self.host.stats());
        // Later results are dropped on their workers; the queued ones let go of their files.
        self.results.close();
        self.p9_results(now);
        self.api.close();
        self.shared.close();
        // Inside the 2 s the stop gives this thread, so a backend's `close` has run when the
        // machine's exit is told.
        if let Some(c) = &self.closer {
            c.drain(CLOSE_WAIT);
        }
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

    pub(crate) fn forwards_mut(&mut self) -> &mut Forwards {
        &mut self.forwards
    }

    pub(crate) fn p9(&self) -> &P9Server {
        &self.p9
    }

    /// Jobs handed to workers so far.
    pub(crate) fn p9_handed(&self) -> usize {
        self.p9_jobs.0
    }

    /// Jobs handed out whose results have not been taken back.
    pub(crate) fn p9_in_flight(&self) -> usize {
        self.p9_jobs.0.saturating_sub(self.p9_jobs.1)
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
    use crate::fs::{Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags};
    use crate::limits::MIN_QUEUE;
    use crate::memfs::MemFs;
    use crate::p9::{ExportId, P9_PORT, QUEUE, StatCounters, T_READ, WINDOW};
    use crate::p9test::{Enc, P9Client, P9Net, opts, rread};
    use crate::stream::{Lost, PipeEnd, Read, oneshot};
    use crate::tty::{
        Cmd, End, FEAT_PIPES, Mode, SessionCode, SessionError, T_DATA, T_STDERR, TTY_PORT,
    };
    use crate::ttytest::{FakeKwtty, Handles, Prog, ends, frame, opened, spec};
    use crate::vsockapi::{ConnSink, RawParts, VsockStream};
    use crate::vsockhost::{HEADER, MAX_PAYLOAD, OP_REQUEST, OP_RESPONSE, OP_RST, OP_RW};
    use crate::vsocktest::{GuestSock, LoopRig, Pkt, ops};
    use std::io::{Read as _, Write as _};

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
    fn serve_port_hands_connections_to_its_sink() {
        let kw = FakeKwtty::new(Box::new(|_| Prog::Mute));
        let mut r = LoopRig::with_guest(ChannelLimits::closed(), kw);
        let got: Arc<std::sync::Mutex<Vec<RawParts>>> = Arc::default();
        let g = got.clone();
        let sink: ConnSink = Box::new(move |parts| g.lock().unwrap().push(parts));
        r.lp.serve_port(7000, sink).expect("the port is free");
        assert_eq!(
            r.lp.serve_port(7000, Box::new(|_| {})).unwrap_err().code,
            crate::vsockhost::VsockCode::Eaddrinuse
        );
        let end = r.kw().dial(7000);
        r.turn_until(|_| !got.lock().unwrap().is_empty(), SEC);
        let parts = got.lock().unwrap().remove(0);
        assert_eq!(parts.local, 7000);
        let stream = VsockStream::from_parts(parts, r.api.clone());
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            let mut b = [0; 4];
            (&stream).read_exact(&mut b).unwrap();
            (&stream).write_all(&b).unwrap();
            tx.send(b).unwrap();
        });
        end.write(b"ping");
        let mut echoed = None;
        r.turn_until(
            |_| {
                echoed = echoed.take().or_else(|| end.read_exact(4, Duration::ZERO));
                echoed.is_some()
            },
            SEC,
        );
        assert_eq!(echoed.as_deref(), Some(&b"ping"[..]));
        assert_eq!(rx.recv_timeout(SEC), Ok(*b"ping"));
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

    #[test]
    fn try_send_refuses_a_full_queue_at_once() {
        let mut r = rig();
        let mut waiters = Vec::new();
        for _ in 0..REQUESTS - 1 {
            let (c, w) = oneshot();
            assert!(r.api.send(Request::Stats(c)));
            waiters.push(w);
        }
        let (c, last) = oneshot();
        assert!(r.api.try_send(Request::Stats(c)), "the last room");
        let (c, refused) = oneshot::<HostStats>();
        let t = Instant::now();
        assert!(!r.api.try_send(Request::Stats(c)));
        assert!(t.elapsed() < SEC, "{:?}", t.elapsed());
        assert_eq!(refused.peek(), Some(Err(Lost)), "dropped, not queued");
        r.lp.turn(Some(SEC));
        assert!(matches!(last.wait(Some(SEC)), Some(Ok(_))));
        let (c, w) = oneshot();
        assert!(r.api.try_send(Request::Stats(c)), "room again");
        r.lp.turn(Some(SEC));
        assert!(matches!(w.wait(Some(SEC)), Some(Ok(_))));
        r.lp.shut("the kernel exited");
        let (c, w) = oneshot::<HostStats>();
        assert!(!r.api.try_send(Request::Stats(c)), "after the loop's end");
        assert_eq!(w.peek(), Some(Err(Lost)));
    }

    /// A rig whose guest's device is up, as after the kernel's `init`.
    fn p9_rig(limits: ChannelLimits) -> LoopRig {
        let r = LoopRig::new(limits);
        r.shared.init(3, (HEADER + MAX_PAYLOAD) as i32);
        r
    }

    fn export(r: &mut LoopRig, fs: Arc<dyn Fs>) -> (ExportId, String, Arc<StatCounters>) {
        let stats = Arc::new(StatCounters::default());
        let (id, name) = r.lp.add_export(fs, opts(), stats.clone()).unwrap();
        (id, name, stats)
    }

    fn until(what: &str, limit: Duration, mut done: impl FnMut() -> bool) {
        let end = Instant::now() + limit;
        while !done() {
            assert!(Instant::now() < end, "not within {limit:?}: {what}");
            thread::sleep(Duration::from_millis(1));
        }
    }

    /// A gate the test opens; reads wait at it.
    #[derive(Default)]
    struct Gate {
        open: Mutex<bool>,
        cv: Condvar,
        entered: AtomicUsize,
        /// A thread that read through the gate has ended.
        exited: AtomicBool,
    }

    impl Gate {
        fn wait(&self) {
            self.entered.fetch_add(1, SeqCst);
            let mut open = self.open.lock().unwrap();
            while !*open {
                open = self.cv.wait(open).unwrap();
            }
        }

        fn open(&self) {
            *self.open.lock().unwrap() = true;
            self.cv.notify_all();
        }
    }

    thread_local! {
        static ON_EXIT: std::cell::RefCell<Option<Exited>> = const { std::cell::RefCell::new(None) };
    }

    /// Marks its gate's `exited` when the thread that holds it ends.
    struct Exited(Arc<Gate>);

    impl Drop for Exited {
        fn drop(&mut self) {
            self.0.exited.store(true, SeqCst);
        }
    }

    struct GatedFile(Arc<Gate>);

    impl FsFile for GatedFile {
        fn read(&self, _: u64, _: u32) -> Result<Vec<u8>, FsError> {
            self.0.wait();
            ON_EXIT.with(|e| *e.borrow_mut() = Some(Exited(self.0.clone())));
            Ok(b"late".to_vec())
        }
    }

    /// A `MemFs` whose `close` and drop are recorded with their thread's name; with a gate, the
    /// files it opens read only once the gate is open.
    struct Backend {
        inner: MemFs,
        gate: Option<Arc<Gate>>,
        on: Arc<Mutex<Vec<String>>>,
        /// How long `close` takes.
        close_time: Duration,
    }

    type Seen = Arc<Mutex<Vec<String>>>;

    impl Backend {
        fn new(files: &[(&str, &str)], gate: Option<Arc<Gate>>) -> (Backend, Seen) {
            let inner = MemFs::new();
            for (path, text) in files {
                inner.write_file(path, *text).unwrap();
            }
            let on = Arc::new(Mutex::new(Vec::new()));
            let fs = Backend {
                inner,
                gate,
                on: on.clone(),
                close_time: Duration::ZERO,
            };
            (fs, on)
        }
    }

    fn on_thread(what: &str) -> String {
        format!("{what} on {}", thread::current().name().unwrap_or(""))
    }

    impl Fs for Backend {
        fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
            Fs::getattr(&self.inner, path)
        }

        fn readdir(&self, path: &str) -> Result<Vec<FsDirEntry>, FsError> {
            Fs::readdir(&self.inner, path)
        }

        fn open(&self, path: &str, flags: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
            match &self.gate {
                Some(g) => Ok(Box::new(GatedFile(g.clone()))),
                None => Fs::open(&self.inner, path, flags),
            }
        }

        fn close(&self) {
            thread::sleep(self.close_time);
            self.on.lock().unwrap().push(on_thread("close"));
        }
    }

    impl Drop for Backend {
        fn drop(&mut self) {
            self.on.lock().unwrap().push(on_thread("drop"));
        }
    }

    /// The host's id of the 9p connection from guest port `local`.
    fn p9_conn(r: &LoopRig, local: u32) -> ConnId {
        (1..=64)
            .map(ConnId)
            .find(|&id| r.lp.host.ports(id) == Some((P9_PORT, local)))
            .expect("the connection")
    }

    #[test]
    fn nothing_listens_on_564_before_the_first_export() {
        let mut r = p9_rig(ChannelLimits::closed());
        assert!(r.guest(GuestSock::new(1000, P9_PORT).request()));
        let got = r.until(|p| !p.is_empty(), SEC);
        assert_eq!(ops(&got), [OP_RST]);
        let (_, name, _) = export(&mut r, Arc::new(MemFs::new()));
        let mut c = r.p9_client();
        assert!(c.g.established, "accepted once something is exported");
        assert_eq!(c.attach(&mut r, &name, 0).unwrap().kind, 0x80);
    }

    #[test]
    fn a_guest_reaches_an_export_through_the_loop() {
        let mut r = p9_rig(ChannelLimits::closed());
        let fs = MemFs::new();
        fs.write_file("/hello.txt", "hello\n").unwrap();
        let (_, name, stats) = export(&mut r, Arc::new(fs));
        assert_eq!(name, "fs1");
        let mut c = r.p9_client();
        assert_eq!(c.attach(&mut r, &name, 0).unwrap().kind, 0x80);
        let fid = c.open(&mut r, "hello.txt", 0).unwrap();
        assert_eq!(c.read(&mut r, fid, 0, 100).unwrap(), b"hello\n");
        assert!(stats.requests.load(SeqCst) >= 3);
        assert_eq!(stats.bytes_read.load(SeqCst), 6);
    }

    #[test]
    fn worker_results_wake_the_loop() {
        let mut r = p9_rig(ChannelLimits::closed());
        let gate = Arc::new(Gate::default());
        let (fs, _) = Backend::new(&[("/f", "x")], Some(gate.clone()));
        let (_, name, _) = export(&mut r, Arc::new(fs));
        let mut c = r.p9_client();
        c.attach(&mut r, &name, 0).unwrap();
        let fid = c.open(&mut r, "f", 0).unwrap();
        // The Tread goes to a worker, which waits at the gate.
        let frame = Enc::new().u32(fid).u64(0).u32(64).frame(T_READ, 9);
        assert!(r.guest(c.g.data(&frame)));
        r.lp.turn(Some(Duration::ZERO));
        until("the read on a worker", SEC, || {
            gate.entered.load(SeqCst) == 1
        });
        assert_eq!(r.lp.p9_in_flight(), 1);
        // Only a wake ends a poll without a deadline; past 3 s the watchdog's does, and fails it.
        let (stop, stopped) = mpsc::channel::<()>();
        let api = r.api.clone();
        let watchdog = thread::spawn(move || {
            if stopped.recv_timeout(3 * SEC).is_err() {
                api.wake();
            }
        });
        let g = gate.clone();
        let opener = thread::spawn(move || {
            thread::sleep(Duration::from_millis(30));
            let at = Instant::now();
            g.open();
            at
        });
        let mut reply = None;
        while reply.is_none() {
            r.lp.turn(None);
            while let Some(p) = r.shared.take_to_guest() {
                let p = Pkt::parse(&p);
                if p.h.op == OP_RW && reply.is_none() {
                    reply = Some((Instant::now(), p));
                }
            }
        }
        let opened = opener.join().unwrap();
        let _ = stop.send(());
        watchdog.join().unwrap();
        let (at, p) = reply.unwrap();
        let gap = at - opened;
        assert!(gap < Duration::from_millis(100), "{gap:?}");
        c.g.take(&p);
        assert_eq!(rread(&c.g.rx), b"late");
    }

    #[test]
    fn a_guest_that_sends_without_reading_stalls_within_the_window() {
        const N: u16 = 200;
        const COUNT: u32 = 32_768;
        let limits = ChannelLimits {
            vsock_buffer: 4_096,
            ..ChannelLimits::closed()
        };
        let mut r = p9_rig(limits);
        let fs = MemFs::new();
        fs.write_file("/big", vec![7u8; COUNT as usize]).unwrap();
        let (_, name, stats) = export(&mut r, Arc::new(fs));
        let mut c = r.p9_client();
        c.attach(&mut r, &name, 0).unwrap();
        let fid = c.open(&mut r, "big", 0).unwrap();
        let before = r.lp.p9_handed();
        let mut out: VecDeque<u8> = (0..N)
            .flat_map(|i| Enc::new().u32(fid).u64(0).u32(COUNT).frame(T_READ, 100 + i))
            .collect();
        // Sends as the host's credit allows; the guest's kernel takes the host's packets, but its
        // reader takes none of their bytes, so its fwd_cnt stays.
        let send = |r: &mut LoopRig, c: &mut P9Client, out: &mut VecDeque<u8>| {
            let mut sent = false;
            loop {
                let k = (c.g.credit() as usize).min(out.len()).min(MAX_PAYLOAD);
                if k == 0 {
                    return sent;
                }
                let bytes: Vec<u8> = out.drain(..k).collect();
                let pkt = c.g.data(&bytes);
                r.guest_packet(&pkt);
                sent = true;
            }
        };
        let end = Instant::now() + 2 * SEC;
        loop {
            let mut moved = send(&mut r, &mut c, &mut out);
            for p in r.host_packets(c.g.local) {
                c.g.take(&p);
                moved = true;
            }
            if !moved {
                break;
            }
            assert!(Instant::now() < end, "the guest still moves after 2 s");
        }
        let whole = c.g.rx.len() / (COUNT as usize + 11);
        let held = r.lp.p9_handed() - before - whole;
        assert!(
            held <= WINDOW,
            "{held} handed-out requests without a whole reply"
        );
        assert_eq!(r.lp.p9().waiting(), QUEUE, "parsed and waiting");
        let unread = r.lp.host.readable(p9_conn(&r, c.g.local));
        assert!(unread <= 4_096, "{unread} bytes unread in vsock");
        // Once the guest reads, every reply comes.
        let end = Instant::now() + 20 * SEC;
        while c.stray.len() < usize::from(N) {
            assert!(Instant::now() < end, "{} of {N} replies", c.stray.len());
            send(&mut r, &mut c, &mut out);
            c.sync(&mut r);
        }
        let mut tags = c.stray.clone();
        tags.sort_unstable();
        assert_eq!(tags, (100..100 + N).collect::<Vec<_>>());
        assert_eq!(
            stats.bytes_read.load(SeqCst),
            u64::from(N) * u64::from(COUNT)
        );
        assert_eq!(stats.errors.load(SeqCst), 0);
    }

    #[test]
    fn the_machine_end_with_a_hung_worker_completes_and_closes_once() {
        let mut r = p9_rig(ChannelLimits::closed());
        let gate = Arc::new(Gate::default());
        let (hung, _) = Backend::new(&[("/f", "x")], Some(gate.clone()));
        let (mut counting, on) = Backend::new(&[("/a", "1")], None);
        counting.close_time = Duration::from_millis(100);
        let counting: Arc<dyn Fs> = Arc::new(counting);
        let (_, n1, _) = export(&mut r, Arc::new(hung));
        export(&mut r, counting.clone());
        export(&mut r, counting);
        let mut c = r.p9_client();
        c.attach(&mut r, &n1, 0).unwrap();
        let fid = c.open(&mut r, "f", 0).unwrap();
        r.p9_wait = Duration::ZERO;
        c.send(&mut r, T_READ, Enc::new().u32(fid).u64(0).u32(64), 9);
        until("the read on a worker", SEC, || {
            gate.entered.load(SeqCst) == 1
        });
        let t = Instant::now();
        r.lp.shut("the kernel exited");
        assert!(
            t.elapsed() < Duration::from_millis(1_500),
            "{:?}",
            t.elapsed()
        );
        assert_eq!(
            *on.lock().unwrap(),
            ["close on fs-close", "drop on fs-close"],
            "the backend at two exports closed once, before shut returned"
        );
        let line =
            "[9p] fs1: a backend call has not returned 2 s after its export ended; left running";
        let logged = || r.lines.lock().unwrap().iter().any(|l| l == line);
        until("the stuck line", 3 * SEC, logged);
        assert!(t.elapsed() < 3 * SEC, "{:?}", t.elapsed());
        gate.open();
        until("the hung worker's end", 2 * SEC, || {
            gate.exited.load(SeqCst)
        });
        let lines = r.lines.lock().unwrap().clone();
        assert_eq!(lines.iter().filter(|l| *l == line).count(), 1, "{lines:?}");
    }

    #[test]
    fn remove_export_resets_its_connection_and_releases_once() {
        let mut r = p9_rig(ChannelLimits::closed());
        let (fs, on) = Backend::new(&[("/a", "1")], None);
        let (id, name, _) = export(&mut r, Arc::new(fs));
        let mut c = r.p9_client();
        c.attach(&mut r, &name, 0).unwrap();
        r.lp.remove_export(id);
        c.sync(&mut r);
        assert!(c.g.was_reset, "the guest's connection got an RST");
        until("the release", 2 * SEC, || on.lock().unwrap().len() == 2);
        r.lp.remove_export(id);
        thread::sleep(Duration::from_millis(50));
        assert_eq!(
            *on.lock().unwrap(),
            ["close on fs-close", "drop on fs-close"]
        );
    }

    #[test]
    fn keep_all_keeps_every_connection_and_the_guests_queued_asks() {
        use crate::vsock::VsockDevice;
        let mut r = rig();
        let (c, w) = oneshot();
        assert!(r.api.send(Request::Hold(7000, c)));
        r.lp.turn(Some(SEC));
        w.wait(Some(SEC)).expect("a result").expect("a listener");
        let mut g = GuestSock::new(1000, 7000);
        assert!(r.guest(g.request()));
        let got = r.until(|p| !p.is_empty(), SEC);
        g.take(&got[0]);
        // A connect the guest asked for before the reset's copy still waits in the queue: a
        // turn reads requests before guest packets, so the answer counts it only if taken first.
        assert!(r.guest(GuestSock::new(1001, 7000).request()));
        let (c, w) = oneshot();
        assert!(r.api.send(Request::KeepAll(c)));
        r.lp.turn(Some(SEC));
        let mut pairs = w.wait(Some(SEC)).expect("a result").expect("pairs");
        pairs.sort();
        assert_eq!(pairs, [(1000, 7000), (1001, 7000)]);
        // The device sets the keep set from the answer.
        let dev = VsockDevice::new(Some(r.shared.clone()), false)
            .with_channel(Some(r.api.clone()), Vec::new());
        let asked = thread::spawn(move || dev.keep_all());
        while !asked.is_finished() {
            r.lp.turn(Some(Duration::from_millis(10)));
        }
        assert!(asked.join().unwrap(), "answered");
        let keeps = |g, h| r.shared.keep.keeps(g, h);
        assert!(keeps(1000, 7000) && keeps(1001, 7000));
        assert!(!keeps(1002, 7000));
        // A loop that does not answer within 2 s: the set is emptied.
        let dev = VsockDevice::new(Some(r.shared.clone()), false)
            .with_channel(Some(r.api.clone()), Vec::new());
        let t = Instant::now();
        assert!(!dev.keep_all(), "no answer");
        assert!(t.elapsed() >= Duration::from_secs(2), "{:?}", t.elapsed());
        assert!(!r.shared.keep.keeps(1000, 7000));
    }
}
