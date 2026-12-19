// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Console control between threads: input queue, window size, stop and sync requests; and the
//! output sink.

use std::collections::VecDeque;
use std::fmt;
use std::io::Write;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use crate::api::{StartError, StartErrorKind};
use crate::cycle::{Answer, Request};
use crate::snapshot::{Snapshot, SnapshotError, SnapshotOptions};
use crate::stream::Waiter;

/// A start's exit with a `Control` that another start took: its state is per machine.
pub(crate) const CONTROL_USED: &str = "this Control already ran a machine";
/// Console input bytes that wait for the kernel at most.
const INPUT_MAX: usize = 1 << 20;
/// The bytes of fd 2 kept as the panic text.
const TAIL: usize = 4096;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exit {
    pub code: i32,
    pub reason: String,
}

/// As the CLI's `[host] kernel exited:` line: `REASON (code N)`.
impl fmt::Display for Exit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (code {})", self.reason, self.code)
    }
}

impl std::error::Error for Exit {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Wake {
    Timeout,
    Input,
    Resize,
    Stop,
    Block,
    Sync,
    Net,
    Vsock,
    Shm,
    Snapshot,
    Ipi,
}

/// Why `Control::sync` ended without the flushes.
#[derive(Debug, PartialEq)]
pub enum SyncEnd {
    Timeout,
    Stopped,
}

/// A persistent disk's flushes, as `Control::sync` counts them.
struct Flushes {
    dev: usize,
    /// The raise of bit 4 that its last successful flush came after (0: none).
    raise: u64,
    /// The flushes started.
    started: u64,
    /// The flushes started when one last succeeded: a disk's flushes end in order.
    succeeded: u64,
}

/// A `Control::sync` that waits.
struct SyncWait {
    id: u64,
    /// The syncs the kernel had begun at the call.
    after: u64,
    /// Each persistent disk's started flushes when a sync that began after the call ended.
    marks: Option<Vec<u64>>,
}

struct State {
    input: VecDeque<u8>,
    size: u32,
    resized: bool,
    stop: Option<Exit>,
    /// The first task is about to run; never set after a stop.
    started: bool,
    // Wakes that no wait_idle has reported yet: one that comes before the wait still ends it.
    input_wake: bool,
    resize_wake: bool,
    block_wake: bool,
    net_wake: bool,
    vsock_wake: bool,
    shm_wake: bool,
    sync_wake: bool,
    snapshot_wake: bool,
    /// The snapshot request CPU 0 has not taken yet.
    snapshot: Option<Request>,
    /// A snapshot is queued, raised or at its point: another is refused.
    snapshot_busy: bool,
    /// CPU 0 waits at a snapshot's point for its commit or hold.
    held: bool,
    /// Each persistent disk's flushes.
    persistent: Vec<Flushes>,
    /// The raises of bit 4 so far.
    raised: u64,
    /// What the CPU thread does to bit 4 at its next `sched_yield` or `poll_oneoff`: raise it,
    /// or clear it.
    sync_irq: Option<bool>,
    /// The syncs that wait.
    syncs: Vec<SyncWait>,
    /// The next `SyncWait::id`.
    sync_id: u64,
    /// The kernel reports the syncs it runs (`wasm_sync_begin`, `wasm_sync_end`).
    sync_reports: bool,
    /// The kernel's syncs: begun so far, the one it runs, the newest that ended.
    begun: u64,
    running: u64,
    ended: u64,
    /// CPU 0 is in `wait_idle_watched`: an idle period, which `ipi()` ends.
    idle: bool,
    /// The idle periods so far.
    idle_seq: u64,
    /// `ipi()` came during this idle period.
    ipi_wake: bool,
    /// The machine ends: `next_idle` returns None.
    watch_closed: bool,
}

impl State {
    /// The sync `id` has its flushes; `mark` is the raise of bit 4 they come after without
    /// reports.
    fn synced(&self, id: u64, mark: u64) -> bool {
        if !self.sync_reports {
            return self.persistent.iter().all(|d| d.raise >= mark);
        }
        let wait = self.syncs.iter().find(|w| w.id == id);
        wait.and_then(|w| w.marks.as_ref()).is_some_and(|m| {
            self.persistent
                .iter()
                .zip(m)
                .all(|(d, &n)| d.succeeded >= n)
        })
    }

    /// The wake that ends an idle wait now, if any. A stop stays; the others are reported once.
    fn take_wake(&mut self) -> Option<Wake> {
        if self.stop.is_some() {
            return Some(Wake::Stop);
        }
        let wakes = [
            (&mut self.resize_wake, Wake::Resize),
            (&mut self.input_wake, Wake::Input),
            (&mut self.block_wake, Wake::Block),
            (&mut self.net_wake, Wake::Net),
            (&mut self.vsock_wake, Wake::Vsock),
            (&mut self.shm_wake, Wake::Shm),
            (&mut self.sync_wake, Wake::Sync),
            (&mut self.snapshot_wake, Wake::Snapshot),
        ];
        wakes
            .into_iter()
            .find_map(|(flag, wake)| std::mem::take(flag).then_some(wake))
    }
}

/// Shared by the CPU thread and the threads that feed it input, window sizes, stop and sync
/// requests. One machine's: a second start with it is refused.
pub struct Control {
    state: Mutex<State>,
    idle: Condvar,
    room: Condvar,
    start: Condvar,
    /// A flush of a persistent disk, or a stop.
    flush: Condvar,
    /// A new idle period, or the watch's close: for the `irq0` thread.
    watch: Condvar,
    /// `stop` was called: read without the lock at the other CPUs' stop points.
    stopping: AtomicBool,
    /// A snapshot request waits for CPU 0: read without the lock at each `device_irqs`.
    snapshot_queued: AtomicBool,
    /// A start took it: its state is one machine's.
    claimed: AtomicBool,
    #[cfg(test)]
    reset_probe: Mutex<ResetProbe>,
}

/// The tests' hold on JIT resets: force one, act at its point, see what was in flight.
#[cfg(test)]
#[derive(Default)]
pub(crate) struct ResetProbe {
    /// CPU 0 forces the budget's reset at its next look.
    pub(crate) force: bool,
    /// Run on CPU 0 at the next reset's point, before the copy.
    pub(crate) at_point: Option<Box<dyn FnOnce() + Send>>,
    /// For each reset's copy: block requests were in flight.
    pub(crate) block_busy: Vec<bool>,
    /// The next reset panics on the machine's thread after the other CPUs ended.
    pub(crate) panic: bool,
    /// That panic comes right after a stop with this exit.
    pub(crate) stop_first: Option<Exit>,
    /// The next reset fills the memory the lane maps with 0xff before it maps the new one.
    pub(crate) poison_old_memory: bool,
    /// The lane's system calls when that reset ended the old core.
    pub(crate) lane_syscalls: Option<u64>,
}

impl Control {
    pub fn new() -> Arc<Control> {
        Arc::new(Control {
            state: Mutex::new(State {
                input: VecDeque::new(),
                size: 0,
                resized: false,
                stop: None,
                started: false,
                input_wake: false,
                resize_wake: false,
                block_wake: false,
                net_wake: false,
                vsock_wake: false,
                shm_wake: false,
                sync_wake: false,
                snapshot_wake: false,
                snapshot: None,
                snapshot_busy: false,
                held: false,
                persistent: Vec::new(),
                raised: 0,
                sync_irq: None,
                syncs: Vec::new(),
                sync_id: 0,
                sync_reports: false,
                begun: 0,
                running: 0,
                ended: 0,
                idle: false,
                idle_seq: 0,
                ipi_wake: false,
                watch_closed: false,
            }),
            idle: Condvar::new(),
            room: Condvar::new(),
            start: Condvar::new(),
            flush: Condvar::new(),
            watch: Condvar::new(),
            stopping: AtomicBool::new(false),
            snapshot_queued: AtomicBool::new(false),
            claimed: AtomicBool::new(false),
            #[cfg(test)]
            reset_probe: Mutex::new(ResetProbe::default()),
        })
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Takes the Control for one machine; Err when another start took it first, or with the
    /// stop that came before any did.
    pub(crate) fn claim(&self) -> Result<(), StartError> {
        if self.claimed.swap(true, Ordering::SeqCst) {
            let exit = Exit {
                code: 1,
                reason: CONTROL_USED.into(),
            };
            let kind = StartErrorKind::ControlUsed;
            return Err(StartError { kind, exit });
        }
        let stopped = |exit| StartError {
            kind: StartErrorKind::Stopped,
            exit,
        };
        self.stop_requested().map_or(Ok(()), |e| Err(stopped(e)))
    }

    #[cfg(test)]
    pub(crate) fn reset_probe(&self) -> MutexGuard<'_, ResetProbe> {
        self.reset_probe
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// A test's forced JIT reset, as a used-up budget asks for one.
    #[cfg(test)]
    pub(crate) fn force_jit_reset(&self) {
        self.reset_probe().force = true;
        self.wake_snapshot();
    }

    /// CPU 0 takes a test's forced reset.
    #[cfg(test)]
    pub(crate) fn take_forced_reset(&self) -> bool {
        std::mem::take(&mut self.reset_probe().force)
    }

    /// Queues what fits and waits for room for the rest; after a stop the rest is dropped.
    pub fn push_input(&self, mut bytes: &[u8]) {
        let mut s = self.lock();
        while !bytes.is_empty() && s.stop.is_none() {
            let n = INPUT_MAX.saturating_sub(s.input.len()).min(bytes.len());
            if n == 0 {
                s = self.room.wait(s).unwrap_or_else(PoisonError::into_inner);
                continue;
            }
            s.input.extend(&bytes[..n]);
            bytes = &bytes[n..];
            s.input_wake = true;
            self.idle.notify_all();
        }
    }

    /// A zero side means unknown and an unchanged size is no resize (`js/core/kernel.ts` setConsoleSize).
    pub fn set_size(&self, cols: u16, rows: u16) {
        if cols == 0 || rows == 0 {
            return;
        }
        let word = u32::from(rows) << 16 | u32::from(cols);
        let mut s = self.lock();
        if s.size != word {
            s.size = word;
            s.resized = true;
            s.resize_wake = true;
            self.idle.notify_all();
        }
    }

    pub fn stop(&self, exit: Exit) {
        let mut s = self.lock();
        if s.stop.is_none() {
            s.stop = Some(exit);
        }
        // Under the lock: one who sees it and then locks finds the stop.
        self.stopping.store(true, Ordering::Relaxed);
        drop(s);
        self.idle.notify_all();
        self.room.notify_all();
        self.start.notify_all();
        self.flush.notify_all();
    }

    /// `run` calls it right before the first task: the kernel is loaded, compiled and instantiated.
    pub(crate) fn mark_started(&self) {
        let mut s = self.lock();
        if s.stop.is_none() {
            s.started = true;
        }
        drop(s);
        self.start.notify_all();
    }

    /// Waits until the first task is about to run (true) or a stop comes first (false).
    pub fn wait_started(&self) -> bool {
        let mut s = self.lock();
        loop {
            if s.started {
                return true;
            }
            if s.stop.is_some() {
                return false;
            }
            s = self.start.wait(s).unwrap_or_else(PoisonError::into_inner);
        }
    }

    pub(crate) fn read_input(&self, max: usize) -> Vec<u8> {
        let mut s = self.lock();
        let n = max.min(s.input.len());
        let bytes: Vec<u8> = s.input.drain(..n).collect();
        if s.input.is_empty() {
            s.input_wake = false;
        }
        if n > 0 {
            self.room.notify_all();
        }
        bytes
    }

    pub(crate) fn input_ready(&self) -> bool {
        !self.lock().input.is_empty()
    }

    pub(crate) fn queued(&self) -> usize {
        self.lock().input.len()
    }

    /// The input that waits for the kernel, left in the queue.
    pub(crate) fn queued_input(&self) -> Vec<u8> {
        self.lock().input.iter().copied().collect()
    }

    /// Saves the machine at the kernel's consistent point (`Machine::snapshot`). Blocks until the
    /// snapshot ends; never call it on a CPU thread.
    pub fn snapshot(&self, opts: SnapshotOptions) -> Result<Arc<Snapshot>, SnapshotError> {
        match self.request_snapshot(opts)?.take(None) {
            Some(Ok(r)) => r,
            // CPU 0 went away with the request: the machine has ended.
            _ => {
                let why = self.stop_requested().map(|e| e.reason);
                let why = why.unwrap_or_else(|| "the machine is gone".into());
                Err(SnapshotError::Ended(ended_before_the_point(&why)))
            }
        }
    }

    /// Queues a snapshot for CPU 0, or refuses it in Node's order; the answer's slot.
    pub(crate) fn request_snapshot(
        &self,
        opts: SnapshotOptions,
    ) -> Result<Waiter<Answer>, SnapshotError> {
        let answer = {
            let mut s = self.lock();
            if !s.started || s.stop.is_some() {
                let text = "snapshot: the kernel is not running";
                return Err(SnapshotError::Ended(text.into()));
            }
            if s.snapshot_busy {
                return Err(SnapshotError::Busy("snapshot: one is in progress".into()));
            }
            if opts.hold.is_some() && opts.commit.is_none() {
                let text = "snapshot: hold must be a function, and needs commit";
                return Err(SnapshotError::Failed(text.into()));
            }
            let (req, answer) = Request::new(opts);
            s.snapshot = Some(req);
            s.snapshot_busy = true;
            s.snapshot_wake = true;
            self.snapshot_queued.store(true, Ordering::Release);
            answer
        };
        self.idle.notify_all();
        Ok(answer)
    }

    /// CPU 0 waits at a snapshot's point for its commit or hold: the disks are sealed.
    pub(crate) fn set_held(&self, held: bool) {
        self.lock().held = held;
    }

    /// The queued request, for CPU 0's raise: one atomic load when there is none.
    pub(crate) fn take_snapshot_request(&self) -> Option<Request> {
        if !self.snapshot_queued.load(Ordering::Acquire) {
            return None;
        }
        let mut s = self.lock();
        self.snapshot_queued.store(false, Ordering::Relaxed);
        s.snapshot.take()
    }

    /// The snapshot in progress has its answer: another may start.
    pub(crate) fn snapshot_ended(&self) {
        self.lock().snapshot_busy = false;
    }

    /// The machine has ended with `exit`: a request CPU 0 never took fails.
    pub(crate) fn end_snapshots(&self, exit: &Exit) {
        let req = {
            let mut s = self.lock();
            self.snapshot_queued.store(false, Ordering::Relaxed);
            s.snapshot_busy = false;
            s.snapshot.take()
        };
        if let Some(req) = req {
            req.fail(SnapshotError::Ended(ended_before_the_point(&exit.reason)));
        }
    }

    pub(crate) fn size_word(&self) -> i32 {
        self.lock().size as i32
    }

    /// A restore's console size: the snapshot's when this one is unknown. True when this one
    /// differs, which word 0 tells the kernel (so no earlier resize is raised again).
    pub(crate) fn restore_size(&self, saved: i32) -> bool {
        let mut s = self.lock();
        let resized = s.size != 0 && s.size != saved as u32;
        if s.size == 0 {
            s.size = saved as u32;
        }
        s.resized = false;
        s.resize_wake = false;
        resized
    }

    /// The input a snapshot saved, ahead of any typed since: it was typed before.
    pub(crate) fn restore_input(&self, bytes: &[u8]) {
        let mut s = self.lock();
        if bytes.is_empty() || s.stop.is_some() {
            return;
        }
        for &b in bytes.iter().rev() {
            s.input.push_front(b);
        }
        s.input_wake = true;
        drop(s);
        self.idle.notify_all();
    }

    pub(crate) fn take_resize(&self) -> bool {
        let mut s = self.lock();
        s.resize_wake = false;
        std::mem::take(&mut s.resized)
    }

    /// A pending block request can be reaped now.
    pub(crate) fn wake_block(&self) {
        self.lock().block_wake = true;
        self.idle.notify_all();
    }

    /// A frame is waiting in the receive queue.
    pub(crate) fn wake_net(&self) {
        self.lock().net_wake = true;
        self.idle.notify_all();
    }

    /// A vsock packet is waiting for the guest, or the kernel may send again.
    pub(crate) fn wake_vsock(&self) {
        self.lock().vsock_wake = true;
        self.idle.notify_all();
    }

    /// A kwshm request or copy job is waiting for the CPU thread.
    pub(crate) fn wake_shm(&self) {
        self.lock().shm_wake = true;
        self.idle.notify_all();
    }

    /// `stop` was called; no lock, for the hot stop points.
    pub(crate) fn stopping(&self) -> bool {
        self.stopping.load(Ordering::Relaxed)
    }

    /// The first stop that was asked for.
    pub fn stop_requested(&self) -> Option<Exit> {
        self.lock().stop.clone()
    }

    /// Raises IRQ_SYNC at the next `sched_yield` or `poll_oneoff` and waits; the time it took.
    /// With reports: a sync begun after the call has ended and each persistent disk's
    /// newest flush started by the end of that sync has succeeded.
    /// Without reports: every persistent disk has a FLUSH that succeeded after the raise.
    /// Without persistent disks it is `Ok` at once.
    pub fn sync(&self, timeout: Duration) -> Result<Duration, SyncEnd> {
        let t = Instant::now();
        let deadline = t.checked_add(timeout);
        let mut s = self.lock();
        if s.persistent.is_empty() {
            return Ok(Duration::ZERO);
        }
        if s.stop.is_some() {
            return Err(SyncEnd::Stopped);
        }
        // Held at a snapshot's point: the disks were sealed there and nothing has run since.
        if s.held {
            return Ok(t.elapsed());
        }
        // A flush counts when it comes after the next raise: one running at the call does not.
        let mark = s.raised + 1;
        // A reported sync counts when it began after the call: one running at the call does not.
        let (id, after) = (s.sync_id, s.begun);
        s.sync_id += 1;
        s.syncs.push(SyncWait {
            id,
            after,
            marks: None,
        });
        s.sync_irq = Some(true);
        s.sync_wake = true;
        self.idle.notify_all();
        let end = loop {
            // The flushes first: a power off right after them is no reason to give up.
            if s.synced(id, mark) {
                break Ok(t.elapsed());
            }
            if s.stop.is_some() {
                break Err(SyncEnd::Stopped);
            }
            let left = deadline.map(|d| d.saturating_duration_since(Instant::now()));
            s = match left {
                Some(l) if l.is_zero() => break Err(SyncEnd::Timeout),
                Some(l) => match self.flush.wait_timeout(s, l) {
                    Ok((g, _)) => g,
                    Err(e) => e.into_inner().0,
                },
                None => self.flush.wait(s).unwrap_or_else(PoisonError::into_inner),
            };
        };
        s.syncs.retain(|w| w.id != id);
        // The last sync to give up clears the bit: a kernel without IRQ_SYNC never does.
        if matches!(end, Err(SyncEnd::Timeout)) && s.syncs.is_empty() {
            s.sync_irq = Some(false);
            s.sync_wake = true;
            self.idle.notify_all();
        }
        end
    }

    /// The disks whose flushes outlive the process: those a sync waits for.
    pub(crate) fn set_persistent(&self, devs: Vec<usize>) {
        let flushes = |dev| Flushes {
            dev,
            raise: 0,
            started: 0,
            succeeded: 0,
        };
        self.lock().persistent = devs.into_iter().map(flushes).collect();
    }

    /// The kernel imports `wasm_sync_end`: a sync waits for the end of one it runs.
    pub(crate) fn set_sync_reports(&self, on: bool) {
        self.lock().sync_reports = on;
    }

    /// `wasm_sync_begin`: the kernel starts a sync.
    pub(crate) fn sync_began(&self) {
        let mut s = self.lock();
        s.begun += 1;
        s.running = s.begun;
    }

    /// `wasm_sync_end`: the sync it runs has written back and flushed. Each sync that waits for
    /// one that began after its call notes the disks' started flushes now.
    pub(crate) fn sync_ended(&self) {
        let mut guard = self.lock();
        let s = &mut *guard;
        s.ended = s.ended.max(s.running);
        let ended = s.ended;
        for w in s
            .syncs
            .iter_mut()
            .filter(|w| w.marks.is_none() && w.after < ended)
        {
            w.marks = Some(s.persistent.iter().map(|d| d.started).collect());
        }
        self.flush.notify_all();
    }

    /// A FLUSH of disk `dev` starts.
    pub(crate) fn flush_issued(&self, dev: usize) {
        let mut s = self.lock();
        if let Some(d) = s.persistent.iter_mut().find(|d| d.dev == dev) {
            d.started += 1;
        }
    }

    /// A FLUSH of disk `dev` succeeded: the newest one it started.
    pub(crate) fn flushed(&self, dev: usize) {
        let mut s = self.lock();
        let raised = s.raised;
        if let Some(d) = s.persistent.iter_mut().find(|d| d.dev == dev) {
            d.raise = raised;
            d.succeeded = d.started;
            self.flush.notify_all();
        }
    }

    /// What the CPU thread does to bit 4 now: Some(true) raise it, Some(false) clear it.
    pub(crate) fn take_sync_irq(&self) -> Option<bool> {
        let mut s = self.lock();
        s.sync_wake = false;
        let irq = s.sync_irq.take();
        if irq == Some(true) {
            s.raised += 1;
        }
        irq
    }

    /// Waits for a stop, a new resize, new input, a block completion, a network frame, a vsock
    /// wake, a sync request or the timeout. A stop stays and ends every wait.
    pub(crate) fn wait_idle(&self, timeout: Option<Duration>) -> Wake {
        let deadline = timeout.and_then(|t| Instant::now().checked_add(t));
        self.wait(self.lock(), deadline, false).1
    }

    /// As `wait_idle`, and also ends on `ipi()`; returns `Ipi` at once when `pending()`.
    pub(crate) fn wait_idle_watched(
        &self,
        timeout: Option<Duration>,
        pending: &dyn Fn() -> bool,
    ) -> Wake {
        let deadline = timeout.and_then(|t| Instant::now().checked_add(t));
        let mut s = self.lock();
        s.idle = true;
        s.idle_seq += 1;
        self.watch.notify_all();
        // Read under the lock with `idle` set: a raise after this reaches the watcher (D3.4).
        let (mut s, wake) = if pending() {
            (s, Wake::Ipi)
        } else {
            self.wait(s, deadline, true)
        };
        s.idle = false;
        s.ipi_wake = false;
        wake
    }

    /// The wait of `wait_idle`; when `watched`, also for `ipi()`.
    fn wait<'a>(
        &'a self,
        mut s: MutexGuard<'a, State>,
        deadline: Option<Instant>,
        watched: bool,
    ) -> (MutexGuard<'a, State>, Wake) {
        loop {
            if let Some(wake) = s.take_wake() {
                return (s, wake);
            }
            if watched && s.ipi_wake {
                return (s, Wake::Ipi);
            }
            s = match deadline {
                None => self.idle.wait(s).unwrap_or_else(PoisonError::into_inner),
                Some(d) => {
                    let now = Instant::now();
                    if now >= d {
                        return (s, Wake::Timeout);
                    }
                    match self.idle.wait_timeout(s, d - now) {
                        Ok((g, _)) => g,
                        Err(e) => e.into_inner().0,
                    }
                }
            };
        }
    }

    /// The watcher: blocks until an idle period newer than `after` starts; None once closed.
    pub(crate) fn next_idle(&self, after: u64) -> Option<u64> {
        let mut s = self.lock();
        loop {
            if s.watch_closed {
                return None;
            }
            if s.idle_seq > after {
                return Some(s.idle_seq);
            }
            s = self.watch.wait(s).unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Ends the current idle wait, if CPU 0 is in one.
    pub(crate) fn ipi(&self) {
        let mut s = self.lock();
        if s.idle {
            s.ipi_wake = true;
            self.idle.notify_all();
        }
    }

    pub(crate) fn close_watch(&self) {
        self.lock().watch_closed = true;
        self.watch.notify_all();
    }

    /// After a JIT reset: the next core's `irq0` watches again (its old one has ended).
    pub(crate) fn reopen_watch(&self) {
        self.lock().watch_closed = false;
    }

    /// Ends CPU 0's idle wait, so that it looks for a cycle to raise: a wanted JIT reset.
    pub(crate) fn wake_snapshot(&self) {
        self.lock().snapshot_wake = true;
        self.idle.notify_all();
    }

    /// A sync waits for its flushes.
    pub(crate) fn sync_waits(&self) -> bool {
        !self.lock().syncs.is_empty()
    }
}

/// Node's text for a snapshot whose machine ended with `reason` before the point.
pub(crate) fn ended_before_the_point(reason: &str) -> String {
    format!("snapshot: the kernel ended before its consistent point ({reason})")
}

/// The kernel's console output: fd 1 goes to the sink, fd 2 is kept as the panic text.
pub(crate) struct Output {
    sink: Mutex<Box<dyn Write + Send>>,
    tail: Mutex<Vec<u8>>,
    closed: AtomicBool,
}

impl Output {
    pub(crate) fn new(out: Box<dyn Write + Send>) -> Self {
        Self {
            sink: Mutex::new(out),
            tail: Mutex::new(Vec::new()),
            closed: AtomicBool::new(false),
        }
    }

    /// Returns false once the sink has failed; later fd 1 output is dropped.
    pub(crate) fn write(&self, fd: u32, data: &[u8]) -> bool {
        match fd {
            1 if !self.closed() => {
                let mut sink = self.sink.lock().unwrap_or_else(PoisonError::into_inner);
                if sink.write_all(data).and_then(|()| sink.flush()).is_err() {
                    self.closed.store(true, Ordering::Relaxed);
                }
            }
            2 => {
                let mut t = self.tail.lock().unwrap_or_else(PoisonError::into_inner);
                t.extend_from_slice(&data[data.len().saturating_sub(TAIL)..]);
                let cut = t.len().saturating_sub(TAIL);
                t.drain(..cut);
            }
            _ => {}
        }
        !self.closed()
    }

    pub(crate) fn panic_text(&self) -> String {
        let t = self.tail.lock().unwrap_or_else(PoisonError::into_inner);
        // The cut may fall inside a character: skip its continuation bytes.
        let skip = t.iter().take(3).take_while(|&&b| b & 0xc0 == 0x80).count();
        String::from_utf8_lossy(&t[skip..]).trim().to_string()
    }

    pub(crate) fn closed(&self) -> bool {
        self.closed.load(Ordering::Relaxed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::thread;
    use std::time::{Duration, Instant};

    #[test]
    fn an_exit_is_an_error_with_its_reason_and_code() {
        let e = exit(1, "cannot load the kernel");
        assert_eq!(e.to_string(), "cannot load the kernel (code 1)");
        let boxed: Box<dyn std::error::Error> = Box::new(e);
        assert_eq!(boxed.to_string(), "cannot load the kernel (code 1)");
    }

    fn exit(code: i32, reason: &str) -> Exit {
        Exit {
            code,
            reason: reason.into(),
        }
    }

    #[test]
    fn input_queue_is_bounded_and_ordered() {
        const TOTAL: usize = 3 << 20;
        let ctl = Control::new();
        let c = ctl.clone();
        let pusher = thread::spawn(move || {
            let data: Vec<u8> = (0..TOTAL).map(|i| (i % 251) as u8).collect();
            for piece in data.chunks(64 << 10) {
                c.push_input(piece);
            }
        });
        let t = Instant::now();
        let mut got = 0;
        while got < TOTAL {
            assert!(
                t.elapsed() < Duration::from_secs(60),
                "stalled after {got} bytes"
            );
            assert!(ctl.queued() <= 1 << 20);
            let b = ctl.read_input(512);
            if b.is_empty() {
                ctl.wait_idle(Some(Duration::from_millis(10)));
                continue;
            }
            for (i, &x) in b.iter().enumerate() {
                assert_eq!(x, ((got + i) % 251) as u8, "byte {}", got + i);
            }
            got += b.len();
        }
        pusher.join().unwrap();
        assert_eq!(ctl.queued(), 0);
        assert!(!ctl.input_ready());
    }

    #[test]
    fn a_stop_releases_a_push_into_a_full_queue() {
        let ctl = Control::new();
        ctl.push_input(&vec![7; 1 << 20]);
        let (tx, rx) = mpsc::channel();
        let c = ctl.clone();
        thread::spawn(move || {
            c.push_input(b"more");
            let _ = tx.send(());
        });
        assert!(
            rx.recv_timeout(Duration::from_millis(100)).is_err(),
            "the push must wait for room"
        );
        assert_eq!(ctl.queued(), 1 << 20);
        ctl.stop(exit(124, "timeout"));
        assert!(
            rx.recv_timeout(Duration::from_secs(5)).is_ok(),
            "the stop must release the push"
        );
    }

    #[test]
    fn wait_started_returns_on_start_and_on_stop() {
        let waiter = |ctl: &Arc<Control>| {
            let (c, (tx, rx)) = (ctl.clone(), mpsc::channel());
            thread::spawn(move || {
                let _ = tx.send(c.wait_started());
            });
            assert!(
                rx.recv_timeout(Duration::from_millis(100)).is_err(),
                "it must wait"
            );
            rx
        };
        let ctl = Control::new();
        let rx = waiter(&ctl);
        ctl.mark_started();
        assert_eq!(rx.recv_timeout(Duration::from_secs(5)), Ok(true));
        ctl.stop(exit(0, "halt"));
        assert!(ctl.wait_started(), "it started before the stop");

        // A run that fails before its first task ends with a stop: the waiter must not hang.
        let ctl = Control::new();
        let rx = waiter(&ctl);
        ctl.stop(exit(1, "cannot load the kernel"));
        assert_eq!(rx.recv_timeout(Duration::from_secs(5)), Ok(false));
        ctl.mark_started();
        assert!(!ctl.wait_started(), "the stop came first");
    }

    #[test]
    fn first_stop_wins() {
        let ctl = Control::new();
        assert_eq!(ctl.stop_requested(), None);
        ctl.stop(exit(124, "timeout"));
        ctl.stop(exit(0, "user quit"));
        assert_eq!(ctl.stop_requested(), Some(exit(124, "timeout")));
    }

    #[test]
    fn stopping_is_set_by_stop_and_needs_no_lock() {
        let ctl = Control::new();
        assert!(!ctl.stopping());
        ctl.stop(exit(124, "timeout"));
        // Another thread holds the lock: the answer still comes.
        let held = ctl.lock();
        let (c, (tx, rx)) = (ctl.clone(), mpsc::channel());
        thread::spawn(move || {
            let _ = tx.send(c.stopping());
        });
        assert_eq!(rx.recv_timeout(Duration::from_secs(5)), Ok(true));
        drop(held);
    }

    #[test]
    fn a_wake_before_the_wait_is_not_lost() {
        let ctl = Control::new();
        let long = Some(Duration::from_secs(30));
        let t = Instant::now();
        ctl.push_input(b"a");
        assert_eq!(ctl.wait_idle(long), Wake::Input);
        ctl.set_size(80, 24);
        assert_eq!(ctl.wait_idle(long), Wake::Resize);
        assert!(t.elapsed() < Duration::from_secs(5));
        // Each wake is reported once; the byte and the resize stay for their readers.
        assert_eq!(
            ctl.wait_idle(Some(Duration::from_millis(30))),
            Wake::Timeout
        );
        assert!(ctl.input_ready());
        assert!(ctl.take_resize());
        ctl.stop(exit(0, "halt"));
        assert_eq!(ctl.wait_idle(None), Wake::Stop);
        assert_eq!(ctl.wait_idle(None), Wake::Stop);
    }

    /// `wake` from another thread ends a long idle wait as `expected`.
    fn a_wake_ends_the_idle_wait(wake: fn(&Control), expected: Wake) {
        let ctl = Control::new();
        let long = Some(Duration::from_secs(30));
        let c = ctl.clone();
        let t = Instant::now();
        let waker = thread::spawn(move || {
            thread::sleep(Duration::from_millis(50));
            wake(&c);
        });
        assert_eq!(ctl.wait_idle(long), expected);
        assert!(t.elapsed() < Duration::from_secs(2));
        waker.join().unwrap();
        // A wake before the wait ends it at once, and is reported once.
        wake(&ctl);
        let t = Instant::now();
        assert_eq!(ctl.wait_idle(long), expected);
        assert!(t.elapsed() < Duration::from_secs(2));
        assert_eq!(
            ctl.wait_idle(Some(Duration::from_millis(30))),
            Wake::Timeout
        );
    }

    #[test]
    fn a_block_wake_ends_the_idle_wait() {
        a_wake_ends_the_idle_wait(Control::wake_block, Wake::Block);
    }

    #[test]
    fn a_net_wake_ends_the_idle_wait() {
        a_wake_ends_the_idle_wait(Control::wake_net, Wake::Net);
    }

    #[test]
    fn a_vsock_wake_ends_the_idle_wait() {
        a_wake_ends_the_idle_wait(Control::wake_vsock, Wake::Vsock);
    }

    #[test]
    fn a_shm_wake_ends_the_idle_wait() {
        a_wake_ends_the_idle_wait(Control::wake_shm, Wake::Shm);
    }

    #[test]
    fn a_device_wake_still_ends_a_watched_wait() {
        let ctl = Control::new();
        let long = Some(Duration::from_secs(30));
        let quiet = || false;
        let c = ctl.clone();
        let t = Instant::now();
        let waker = thread::spawn(move || {
            thread::sleep(Duration::from_millis(50));
            c.wake_net();
        });
        assert_eq!(ctl.wait_idle_watched(long, &quiet), Wake::Net);
        assert!(t.elapsed() < Duration::from_secs(2));
        waker.join().unwrap();
        // A wake before the wait ends it at once and once; an ipi() outside an idle wait is no wake.
        ctl.wake_net();
        ctl.ipi();
        assert_eq!(ctl.wait_idle_watched(long, &quiet), Wake::Net);
        let short = Some(Duration::from_millis(30));
        assert_eq!(ctl.wait_idle_watched(short, &quiet), Wake::Timeout);
        ctl.stop(exit(0, "halt"));
        assert_eq!(ctl.wait_idle_watched(None, &quiet), Wake::Stop);
    }

    /// A sync on another thread, and the CPU thread's wake for it.
    fn syncing(ctl: &Arc<Control>, timeout: Duration) -> mpsc::Receiver<Result<Duration, SyncEnd>> {
        let (c, (tx, rx)) = (ctl.clone(), mpsc::channel());
        thread::spawn(move || {
            let _ = tx.send(c.sync(timeout));
        });
        assert_eq!(ctl.wait_idle(Some(Duration::from_secs(5))), Wake::Sync);
        rx
    }

    #[test]
    fn sync_waits_for_a_flush_of_every_persistent_disk() {
        let ctl = Control::new();
        ctl.set_persistent(vec![0, 2]);
        let rx = syncing(&ctl, Duration::from_secs(5));
        assert_eq!(ctl.take_sync_irq(), Some(true));
        assert_eq!(ctl.take_sync_irq(), None, "raised once");
        ctl.flushed(0);
        // Disk 1 is not persistent: its flush is no answer.
        ctl.flushed(1);
        assert!(rx.recv_timeout(Duration::from_millis(100)).is_err());
        ctl.flushed(2);
        let d = rx.recv_timeout(Duration::from_secs(5)).unwrap().unwrap();
        assert!(d < Duration::from_secs(5), "{d:?}");
        assert_eq!(ctl.take_sync_irq(), None);
    }

    #[test]
    fn a_flush_before_the_call_does_not_count() {
        let ctl = Control::new();
        ctl.set_persistent(vec![0]);
        ctl.flushed(0);
        let t = Instant::now();
        assert_eq!(ctl.sync(Duration::from_millis(200)), Err(SyncEnd::Timeout));
        assert!(t.elapsed() >= Duration::from_millis(200));
        // A kernel that never takes the bit gets it cleared.
        assert_eq!(ctl.take_sync_irq(), Some(false));
        assert_eq!(ctl.take_sync_irq(), None);
    }

    #[test]
    fn a_flush_before_the_raise_does_not_count() {
        // One that was running at the call ends before the CPU thread's next poll_oneoff.
        let ctl = Control::new();
        ctl.set_persistent(vec![0, 1]);
        let rx = syncing(&ctl, Duration::from_secs(5));
        ctl.flushed(0);
        assert_eq!(ctl.take_sync_irq(), Some(true));
        ctl.flushed(1);
        assert!(rx.recv_timeout(Duration::from_millis(100)).is_err());
        ctl.flushed(0);
        assert!(rx.recv_timeout(Duration::from_secs(5)).unwrap().is_ok());
    }

    #[test]
    fn sync_without_persistent_disks_is_at_once() {
        let ctl = Control::new();
        let t = Instant::now();
        assert_eq!(ctl.sync(Duration::from_secs(20)), Ok(Duration::ZERO));
        assert!(t.elapsed() < Duration::from_secs(10), "it waited");
        assert_eq!(ctl.take_sync_irq(), None);
        ctl.set_persistent(vec![]);
        assert!(ctl.sync(Duration::from_secs(5)).is_ok());
    }

    #[test]
    fn a_stop_ends_a_sync() {
        let ctl = Control::new();
        ctl.set_persistent(vec![0]);
        let rx = syncing(&ctl, Duration::from_secs(5));
        assert_eq!(ctl.take_sync_irq(), Some(true));
        let t = Instant::now();
        ctl.stop(exit(0, "halt"));
        let end = rx.recv_timeout(Duration::from_secs(2)).unwrap();
        assert_eq!(end, Err(SyncEnd::Stopped));
        assert!(t.elapsed() < Duration::from_secs(1));
        // After the stop a sync ends at once, and asks nothing of the CPU thread.
        assert_eq!(ctl.sync(Duration::from_secs(5)), Err(SyncEnd::Stopped));
        assert_eq!(ctl.take_sync_irq(), None);
    }

    #[test]
    fn a_stop_after_the_flush_keeps_the_answer() {
        // The machine powers off right after the guest's sync: the waiter wakes to both.
        let ctl = Control::new();
        ctl.set_persistent(vec![0]);
        let rx = syncing(&ctl, Duration::from_secs(5));
        assert_eq!(ctl.take_sync_irq(), Some(true));
        ctl.flushed(0);
        ctl.stop(exit(0, "halt"));
        assert!(rx.recv_timeout(Duration::from_secs(5)).unwrap().is_ok());
    }

    #[test]
    fn a_reported_sync_waits_for_one_that_began_after_the_call() {
        let ctl = Control::new();
        ctl.set_sync_reports(true);
        ctl.set_persistent(vec![0]);
        // The kernel runs a sync at the call: it may have passed the data before the request.
        ctl.sync_began();
        let rx = syncing(&ctl, Duration::from_secs(5));
        assert_eq!(ctl.take_sync_irq(), Some(true));
        ctl.flushed(0);
        assert!(rx.recv_timeout(Duration::from_millis(100)).is_err());
        ctl.sync_ended();
        assert!(rx.recv_timeout(Duration::from_millis(100)).is_err());
        ctl.sync_began();
        ctl.flush_issued(0);
        ctl.flushed(0);
        ctl.sync_ended();
        assert!(rx.recv_timeout(Duration::from_secs(5)).unwrap().is_ok());
    }

    #[test]
    fn a_flush_before_the_sync_begins_does_not_answer_a_reported_sync() {
        // The guest also flushes for other reasons, before its sync writes back.
        let ctl = Control::new();
        ctl.set_sync_reports(true);
        ctl.set_persistent(vec![0]);
        let rx = syncing(&ctl, Duration::from_millis(500));
        assert_eq!(ctl.take_sync_irq(), Some(true));
        ctl.flush_issued(0);
        ctl.flushed(0);
        let end = rx.recv_timeout(Duration::from_secs(5)).unwrap();
        assert_eq!(end, Err(SyncEnd::Timeout));
    }

    #[test]
    fn a_failed_newest_flush_holds_a_reported_sync() {
        let ctl = Control::new();
        ctl.set_sync_reports(true);
        ctl.set_persistent(vec![0]);
        let rx = syncing(&ctl, Duration::from_secs(5));
        assert_eq!(ctl.take_sync_irq(), Some(true));
        ctl.sync_began();
        // The sync's FLUSH failed: started, never flushed.
        ctl.flush_issued(0);
        ctl.sync_ended();
        assert!(rx.recv_timeout(Duration::from_millis(100)).is_err());
        ctl.flush_issued(0);
        ctl.flushed(0);
        assert!(rx.recv_timeout(Duration::from_secs(5)).unwrap().is_ok());
    }

    #[test]
    fn a_reported_sync_with_an_unflushed_disk_answers_at_its_end() {
        let ctl = Control::new();
        ctl.set_sync_reports(true);
        ctl.set_persistent(vec![0, 1]);
        let rx = syncing(&ctl, Duration::from_secs(5));
        assert_eq!(ctl.take_sync_irq(), Some(true));
        ctl.sync_began();
        ctl.flush_issued(0);
        ctl.flushed(0);
        // Disk 1 had no flush to wait for.
        ctl.sync_ended();
        assert!(rx.recv_timeout(Duration::from_secs(5)).unwrap().is_ok());
    }

    #[test]
    fn a_snapshot_request_is_taken_once_and_refuses_another_until_it_ends() {
        let failed = |t: &str| Some(SnapshotError::Failed(t.into()));
        let busy = |t: &str| Some(SnapshotError::Busy(t.into()));
        let ended = |t: &str| Some(SnapshotError::Ended(t.into()));
        let ctl = Control::new();
        ctl.mark_started();
        let asking = |ctl: &Arc<Control>| {
            let c = ctl.clone();
            thread::spawn(move || c.snapshot(SnapshotOptions::default()).err())
        };
        let first = asking(&ctl);
        let t = Instant::now();
        while ctl.lock().snapshot.is_none() {
            assert!(t.elapsed() < Duration::from_secs(5), "never queued");
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(ctl.wait_idle(Some(Duration::from_secs(5))), Wake::Snapshot);
        let one = "snapshot: one is in progress";
        assert_eq!(ctl.snapshot(SnapshotOptions::default()).err(), busy(one));
        let req = ctl.take_snapshot_request().expect("the request");
        assert!(ctl.take_snapshot_request().is_none(), "taken once");
        // Taken, it is still in progress until its answer.
        assert_eq!(ctl.snapshot(SnapshotOptions::default()).err(), busy(one));
        ctl.snapshot_ended();
        req.fail(SnapshotError::Failed("snapshot: errno 16".into()));
        assert_eq!(first.join().unwrap(), failed("snapshot: errno 16"));
        // A hold needs a commit.
        let hold = SnapshotOptions {
            hold: Some(Box::new(|_, _| crate::snapshot::HoldDecision::Stop)),
            ..SnapshotOptions::default()
        };
        let text = "snapshot: hold must be a function, and needs commit";
        assert_eq!(ctl.snapshot(hold).err(), failed(text));
        // The machine's end fails a request CPU 0 never took.
        let second = asking(&ctl);
        while ctl.lock().snapshot.is_none() {
            thread::sleep(Duration::from_millis(5));
        }
        let end = exit(0, "halt");
        ctl.stop(end.clone());
        ctl.end_snapshots(&end);
        let text = "snapshot: the kernel ended before its consistent point (halt)";
        assert_eq!(second.join().unwrap(), ended(text));
        let text = "snapshot: the kernel is not running";
        assert_eq!(ctl.snapshot(SnapshotOptions::default()).err(), ended(text));
    }

    #[test]
    fn queued_input_is_a_copy() {
        let ctl = Control::new();
        ctl.push_input(b"ab");
        assert_eq!(ctl.queued_input(), b"ab");
        assert_eq!(ctl.read_input(8), b"ab");
        assert!(ctl.queued_input().is_empty());
    }

    #[test]
    fn size_and_resize() {
        let ctl = Control::new();
        assert_eq!(ctl.size_word(), 0);
        assert!(!ctl.take_resize());
        ctl.set_size(80, 24);
        assert_eq!(ctl.size_word(), 24 << 16 | 80);
        assert!(ctl.take_resize());
        assert!(!ctl.take_resize());
        ctl.set_size(80, 24);
        assert!(!ctl.take_resize(), "an unchanged size is no resize");
        ctl.set_size(0, 30);
        assert_eq!(
            ctl.size_word(),
            24 << 16 | 80,
            "a zero side is unknown, so ignored"
        );
        ctl.set_size(132, 43);
        assert!(ctl.take_resize());
        assert_eq!(ctl.size_word(), 43 << 16 | 132);
    }

    #[test]
    fn panic_text_starts_on_a_whole_character() {
        let out = Output::new(Box::new(std::io::sink()));
        // 6000 bytes of 3-byte characters: the last 4096 start inside one.
        assert!(out.write(2, "€".repeat(2000).as_bytes()));
        assert_eq!(out.panic_text(), "€".repeat(1365));
    }
}
