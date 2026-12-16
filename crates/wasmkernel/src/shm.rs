// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The kwshm device (design 5.12, `js/core/shm.ts`): the requests the host sends the kernel, and
//! the copies in and out of the pages the kernel exports. The pages are kernel memory, which only
//! the CPU thread touches, so a copy is a job that thread runs at its interrupt points.

use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::sync::atomic::{
    AtomicBool, AtomicU64,
    Ordering::{AcqRel, Acquire, Relaxed, Release},
};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError, Weak};
use std::time::{Duration, Instant};

use crate::console::Control;
use crate::disk::Log;
use crate::fs::Errno;
use crate::mem::GuestMem;
use crate::stream::{Completer, oneshot};

/// The kernel's IRQ bit for kwshm.
pub(crate) const IRQ_SHM: u32 = 1 << 7;
/// `sizeof(struct kwshm_req)`: op, tag, id, flags (u32), size (u64), name[256].
pub(crate) const REQ_SIZE: usize = 280;
const NAME_AT: usize = 24;
const NAME_MAX: usize = 255;
pub(crate) const PAGE: usize = 4_096;
/// The kernel's own cap on exports.
pub(crate) const MAX_EXPORTS: usize = 4_096;
pub(crate) const OP_OPEN: u32 = 1;
pub(crate) const OP_CREATE: u32 = 2;
pub(crate) const OP_REFRESH: u32 = 3;
pub(crate) const OP_CHECK: u32 = 4;
pub(crate) const OP_CLOSE: u32 = 5;
pub(crate) const REFRESH_FORCE: u32 = 1;
/// `wasm_driver_shm_attach` flags.
pub(crate) const FLAG_WRITABLE: u32 = 1;
pub(crate) const FLAG_GUEST: u32 = 2;
/// The first serial of the exports a restore gives the host.
const RESTORED_SERIAL: u64 = 1 << 40;

/// The kwshm device's bounds and its clock hook's switch.
#[derive(Clone, Debug, PartialEq)]
pub struct Shm {
    /// Requests and copy jobs that wait for the CPU thread, together.
    pub requests: usize,
    /// How long a call waits for room and then for the kernel's answer.
    pub timeout: Duration,
    /// `clock_time_get` runs the device's jobs and raises bit 7 (design M4).
    pub clock_hook: bool,
}

impl Shm {
    /// The CLI's: 1,024 requests, 10 s, the hook on.
    pub fn cli() -> Shm {
        Shm {
            requests: 1_024,
            timeout: Duration::from_secs(10),
            clock_hook: true,
        }
    }

    /// The library's default: 64 requests, 10 s, the hook on.
    pub fn closed() -> Shm {
        Shm {
            requests: 64,
            ..Shm::cli()
        }
    }

    /// `UNKERNEL_VSOCK_CLOCK_HOOK=0`, read through `read`, turns the hook off, as for vsock.
    pub fn with_env(self, read: impl Fn(&str) -> Option<String>) -> Shm {
        let off = read("UNKERNEL_VSOCK_CLOCK_HOOK").as_deref() == Some("0");
        Shm {
            clock_hook: self.clock_hook && !off,
            ..self
        }
    }
}

impl Default for Shm {
    fn default() -> Shm {
        Shm::closed()
    }
}

/// Why a shm call failed: an errno of the table, or the number of one it lacks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShmCode {
    Errno(Errno),
    Other(i32),
}

impl ShmCode {
    /// "ENOENT", or "E<n>" for an errno the table lacks.
    pub fn name(&self) -> String {
        match self {
            ShmCode::Errno(e) => e.name().to_string(),
            ShmCode::Other(n) => format!("E{n}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct ShmError {
    pub code: ShmCode,
    pub message: String,
}

impl ShmError {
    pub(crate) fn new(errno: Errno, message: impl Into<String>) -> ShmError {
        ShmError {
            code: ShmCode::Errno(errno),
            message: message.into(),
        }
    }

    /// The kernel's answer `-n`: the text is `WHAT: CODE`.
    fn from_answer(n: u32, what: &str) -> ShmError {
        let code = Errno::from_linux(n).map_or_else(
            || ShmCode::Other(i32::try_from(n).unwrap_or(i32::MAX)),
            ShmCode::Errno,
        );
        ShmError {
            message: format!("{what}: {}", code.name()),
            code,
        }
    }
}

impl fmt::Display for ShmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for ShmError {}

fn exited() -> ShmError {
    ShmError::new(Errno::Econnaborted, "the kernel exited")
}

fn exited_for(what: &str) -> ShmError {
    ShmError::new(Errno::Econnaborted, format!("{what}: the kernel exited"))
}

fn no_export(what: &str, id: u32) -> ShmError {
    ShmError::new(Errno::Enoent, format!("{what}: no export {id}"))
}

/// An export as the kernel last described it.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ExportInfo {
    pub id: u32,
    pub size: u64,
    pub pages: u32,
    pub generation: u32,
    pub writable: bool,
    pub guest: bool,
}

/// A request to the kernel.
pub(crate) enum ShmOp {
    Open { name: Vec<u8> },
    Create { name: Vec<u8>, size: u64, mode: u32 },
    Refresh { id: u32, force: bool },
    Check { id: u32 },
    Close { id: u32 },
}

impl ShmOp {
    fn name(&self) -> Option<&[u8]> {
        match self {
            ShmOp::Open { name } | ShmOp::Create { name, .. } => Some(name),
            _ => None,
        }
    }

    /// An OPEN or CREATE: its answer is an export the host holds.
    fn takes_an_export(&self) -> bool {
        self.name().is_some()
    }

    /// The kernel's layout: op, tag, id, flags, size, then the name; the name fits (checked).
    fn encode(&self, tag: u32) -> [u8; REQ_SIZE] {
        let (op, id, flags, size, name) = match self {
            ShmOp::Open { name } => (OP_OPEN, 0, 0, 0, &name[..]),
            ShmOp::Create { name, size, mode } => (OP_CREATE, 0, mode & 0o777, *size, &name[..]),
            ShmOp::Refresh { id, force } => (
                OP_REFRESH,
                *id,
                if *force { REFRESH_FORCE } else { 0 },
                0,
                &[][..],
            ),
            ShmOp::Check { id } => (OP_CHECK, *id, 0, 0, &[][..]),
            ShmOp::Close { id } => (OP_CLOSE, *id, 0, 0, &[][..]),
        };
        let mut b = [0u8; REQ_SIZE];
        for (i, v) in [op, tag, id, flags].into_iter().enumerate() {
            b[4 * i..4 * i + 4].copy_from_slice(&v.to_le_bytes());
        }
        b[16..24].copy_from_slice(&size.to_le_bytes());
        b[NAME_AT..NAME_AT + name.len()].copy_from_slice(name);
        b
    }
}

struct Queued {
    tag: u32,
    bytes: [u8; REQ_SIZE],
}

struct Pending {
    what: String,
    takes_an_export: bool,
    done: Completer<Result<i32, ShmError>>,
}

enum Xfer {
    Read { len: u64 },
    Write(Vec<u8>),
}

/// A copy the CPU thread runs; `serial` names the export it was made for.
struct Job {
    seq: u64,
    what: &'static str,
    id: u32,
    serial: u64,
    offset: u64,
    xfer: Xfer,
    done: Completer<Result<Vec<u8>, ShmError>>,
}

struct State {
    reqs: VecDeque<Queued>,
    jobs: VecDeque<Job>,
    pending: HashMap<u32, Pending>,
    /// Tags of OPENs and CREATEs that timed out after the kernel took them (at most `cap`).
    lost: VecDeque<u32>,
    /// Exports whose late answer needs a CLOSE (at most `cap`).
    owed_closes: VecDeque<u32>,
    exports: HashMap<u32, (u64, ExportInfo)>,
    /// The page runs of each export, for a snapshot and for a device that was not there.
    runs: HashMap<u32, Vec<Run>>,
    /// The live handles of each export (at most the embedder's own).
    handles: HashMap<u32, Vec<Weak<HandleState>>>,
    next_tag: u32,
    next_seq: u64,
    closed: bool,
}

impl State {
    fn queued(&self) -> usize {
        self.reqs.len() + self.jobs.len()
    }

    /// The next tag: from 1, past `u32::MAX` back to 1, none that is still in use.
    fn alloc_tag(&mut self) -> u32 {
        loop {
            let t = self.next_tag;
            self.next_tag = if t == u32::MAX { 1 } else { t + 1 };
            if !self.pending.contains_key(&t) && !self.lost.contains(&t) {
                return t;
            }
        }
    }
}

enum Gone {
    Closed,
    TimedOut,
}

/// What the CPU thread and the callers of other threads share: the one bounded queue of requests
/// and copy jobs, the answers they wait for, and the exports' latest descriptions.
pub(crate) struct ShmShared {
    cap: usize,
    timeout: Duration,
    driver: bool,
    control: Arc<Control>,
    log: Log,
    state: Mutex<State>,
    /// Room in the queue, or the end.
    room: Condvar,
    /// A job or a raise waits for the CPU thread.
    attn: AtomicBool,
    /// Bit 7 is owed: a request waits for the kernel.
    owed: AtomicBool,
    counters: Arc<Counters>,
    /// Runs once inside the next `submitted`, between its two stores.
    #[cfg(test)]
    between_stores: Mutex<Option<Box<dyn FnOnce() + Send>>>,
}

/// What `Machine::shm_stats` reports.
#[derive(Default)]
struct Counters {
    open: AtomicU64,
    reads: AtomicU64,
    bytes_read: AtomicU64,
    writes: AtomicU64,
    bytes_written: AtomicU64,
}

fn wait_until<'a, T>(
    cond: &Condvar,
    g: MutexGuard<'a, T>,
    deadline: Option<Instant>,
) -> Option<MutexGuard<'a, T>> {
    let Some(d) = deadline else {
        return Some(cond.wait(g).unwrap_or_else(PoisonError::into_inner));
    };
    let left = d.checked_duration_since(Instant::now())?;
    if left.is_zero() {
        return None;
    }
    let (g, _) = cond
        .wait_timeout(g, left)
        .unwrap_or_else(PoisonError::into_inner);
    Some(g)
}

fn remaining(deadline: Option<Instant>) -> Option<Duration> {
    deadline.map(|d| d.saturating_duration_since(Instant::now()))
}

impl ShmShared {
    /// `driver`: the kernel imports `wasm_driver_shm_init`; without it every request is ENODEV.
    pub(crate) fn new(cfg: &Shm, driver: bool, control: Arc<Control>, log: Log) -> Arc<ShmShared> {
        Arc::new(ShmShared {
            cap: cfg.requests.max(1),
            timeout: cfg.timeout,
            driver,
            control,
            log,
            state: Mutex::new(State {
                reqs: VecDeque::new(),
                jobs: VecDeque::new(),
                pending: HashMap::new(),
                lost: VecDeque::new(),
                owed_closes: VecDeque::new(),
                exports: HashMap::new(),
                runs: HashMap::new(),
                handles: HashMap::new(),
                next_tag: 1,
                next_seq: 0,
                closed: false,
            }),
            room: Condvar::new(),
            attn: AtomicBool::new(false),
            owed: AtomicBool::new(false),
            counters: Arc::default(),
            #[cfg(test)]
            between_stores: Mutex::new(None),
        })
    }

    fn lock(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    #[cfg(test)]
    fn lock_hook(&self) -> MutexGuard<'_, Option<Box<dyn FnOnce() + Send>>> {
        self.between_stores
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    #[cfg(test)]
    pub(crate) fn control(&self) -> &Arc<Control> {
        &self.control
    }

    #[cfg(test)]
    pub(crate) fn driver(&self) -> bool {
        self.driver
    }

    #[cfg(test)]
    pub(crate) fn is_closed(&self) -> bool {
        self.lock().closed
    }

    fn log(&self, line: &str) {
        (self.log)(line);
    }

    fn timed_out(&self, what: &str) -> ShmError {
        let ms = self.timeout.as_millis();
        ShmError::new(
            Errno::Etimedout,
            format!("{what}: no answer from the kernel within {ms} ms"),
        )
    }

    /// Waits until the queue has room (a cap delays and never drops), the deadline or the end.
    fn wait_for_room<'a>(
        &self,
        mut st: MutexGuard<'a, State>,
        deadline: Option<Instant>,
    ) -> Result<MutexGuard<'a, State>, Gone> {
        while st.queued() >= self.cap && !st.closed {
            st = wait_until(&self.room, st, deadline).ok_or(Gone::TimedOut)?;
        }
        if st.closed { Err(Gone::Closed) } else { Ok(st) }
    }

    /// The CPU thread has work (and for a request, a bit to raise): wakes its idle wait. `owed`
    /// goes first, so a `serve` that sees `attn` sees it too.
    fn submitted(&self, raise: bool) {
        if raise {
            self.owed.store(true, Release);
        }
        #[cfg(test)]
        {
            let hook = self.lock_hook().take();
            if let Some(f) = hook {
                f();
            }
        }
        self.attn.store(true, Release);
        self.control.wake_shm();
    }

    /// Queues `op`, wakes the kernel and waits for its answer (>= 0) within the timeout.
    pub(crate) fn request(&self, op: ShmOp, what: &str) -> Result<i32, ShmError> {
        let deadline = Instant::now().checked_add(self.timeout);
        let (done, waiter) = oneshot();
        let tag = {
            let st = self.lock();
            if st.closed {
                return Err(exited());
            }
            if !self.driver {
                let text = format!("{what}: the kernel has no kwshm");
                return Err(ShmError::new(Errno::Enodev, text));
            }
            if let Some(name) = op.name() {
                if name.len() > NAME_MAX {
                    let text = format!("{what}: name longer than {NAME_MAX} bytes");
                    return Err(ShmError::new(Errno::Enametoolong, text));
                }
                if name.contains(&0) {
                    return Err(ShmError::new(
                        Errno::Einval,
                        format!("{what}: name contains NUL"),
                    ));
                }
            }
            let mut st = match self.wait_for_room(st, deadline) {
                Ok(st) => st,
                Err(Gone::Closed) => return Err(exited_for(what)),
                Err(Gone::TimedOut) => return Err(self.timed_out(what)),
            };
            let tag = st.alloc_tag();
            let bytes = op.encode(tag);
            st.pending.insert(
                tag,
                Pending {
                    what: what.to_string(),
                    takes_an_export: op.takes_an_export(),
                    done,
                },
            );
            st.reqs.push_back(Queued { tag, bytes });
            tag
        };
        self.submitted(true);
        match waiter.wait(remaining(deadline)) {
            Some(Ok(r)) => r,
            Some(Err(_)) => Err(exited_for(what)),
            None => self.give_up(tag, what, &waiter),
        }
    }

    /// The wait for `tag` ran out: the request is removed; a late answer to an OPEN or CREATE
    /// that the kernel had taken will ask for a CLOSE.
    fn give_up(
        &self,
        tag: u32,
        what: &str,
        waiter: &crate::stream::Waiter<Result<i32, ShmError>>,
    ) -> Result<i32, ShmError> {
        let mut st = self.lock();
        let Some(p) = st.pending.remove(&tag) else {
            // The answer came between the wait and the lock.
            drop(st);
            return match waiter.peek() {
                Some(Ok(r)) => r,
                _ => Err(self.timed_out(what)),
            };
        };
        if let Some(i) = st.reqs.iter().position(|q| q.tag == tag) {
            st.reqs.remove(i);
        } else if p.takes_an_export {
            if st.lost.len() >= self.cap {
                st.lost.pop_front();
            }
            st.lost.push_back(tag);
        }
        drop(st);
        self.room.notify_all();
        Err(self.timed_out(what))
    }

    /// Reads `len` bytes of export `id` (the one `serial` names) on the CPU thread.
    pub(crate) fn read(
        &self,
        id: u32,
        serial: u64,
        offset: u64,
        len: u64,
    ) -> Result<Vec<u8>, ShmError> {
        self.job("read", id, serial, offset, Xfer::Read { len })
    }

    pub(crate) fn write(
        &self,
        id: u32,
        serial: u64,
        offset: u64,
        data: Vec<u8>,
    ) -> Result<(), ShmError> {
        self.job("write", id, serial, offset, Xfer::Write(data))
            .map(drop)
    }

    fn job(
        &self,
        what: &'static str,
        id: u32,
        serial: u64,
        offset: u64,
        xfer: Xfer,
    ) -> Result<Vec<u8>, ShmError> {
        let deadline = Instant::now().checked_add(self.timeout);
        let (done, waiter) = oneshot();
        let seq = {
            let st = self.lock();
            if st.closed {
                return Err(exited());
            }
            if st.exports.get(&id).is_none_or(|(s, _)| *s != serial) {
                return Err(no_export(what, id));
            }
            let mut st = match self.wait_for_room(st, deadline) {
                Ok(st) => st,
                Err(Gone::Closed) => return Err(exited_for(what)),
                Err(Gone::TimedOut) => return Err(self.timed_out(what)),
            };
            let seq = st.next_seq;
            st.next_seq += 1;
            st.jobs.push_back(Job {
                seq,
                what,
                id,
                serial,
                offset,
                xfer,
                done,
            });
            seq
        };
        self.submitted(false);
        match waiter.wait(remaining(deadline)) {
            Some(Ok(r)) => r,
            Some(Err(_)) => Err(exited_for(what)),
            None => {
                let mut st = self.lock();
                if let Some(i) = st.jobs.iter().position(|j| j.seq == seq) {
                    st.jobs.remove(i);
                    drop(st);
                    self.room.notify_all();
                    return Err(self.timed_out(what));
                }
                drop(st);
                // The CPU thread took it and is copying: its answer is a moment away.
                match waiter.wait(None) {
                    Some(Ok(r)) => r,
                    _ => Err(exited_for(what)),
                }
            }
        }
    }

    /// The serial and the latest description of export `id`.
    pub(crate) fn export(&self, id: u32) -> Option<(u64, ExportInfo)> {
        self.lock().exports.get(&id).cloned()
    }

    /// The kernel exited: what waits fails ECONNABORTED and every export is forgotten.
    pub(crate) fn close(&self) {
        let (pending, jobs, handles) = {
            let mut st = self.lock();
            if st.closed {
                return;
            }
            st.closed = true;
            st.reqs.clear();
            st.lost.clear();
            st.owed_closes.clear();
            st.exports.clear();
            st.runs.clear();
            (
                std::mem::take(&mut st.pending),
                std::mem::take(&mut st.jobs),
                std::mem::take(&mut st.handles),
            )
        };
        self.attn.store(false, Release);
        self.owed.store(false, Release);
        self.room.notify_all();
        for p in pending.into_values() {
            p.done.complete(Err(exited_for(&p.what)));
        }
        for j in jobs {
            j.done.complete(Err(exited_for(j.what)));
        }
        for h in handles.into_values().flatten().filter_map(|w| w.upgrade()) {
            h.end(ShmClose::Exit);
        }
    }

    /// The kernel took the next request: its bytes. Late CLOSEs follow the queued requests.
    fn next_request(&self) -> Option<[u8; REQ_SIZE]> {
        let mut st = self.lock();
        if let Some(q) = st.reqs.pop_front() {
            drop(st);
            self.room.notify_all();
            return Some(q.bytes);
        }
        let id = st.owed_closes.pop_front()?;
        let tag = st.alloc_tag();
        // Nobody waits for its answer, so the kernel's reply to this tag is ignored.
        Some(ShmOp::Close { id }.encode(tag))
    }

    fn take_job(&self) -> Option<Job> {
        let job = self.lock().jobs.pop_front();
        if job.is_some() {
            self.room.notify_all();
        }
        job
    }

    /// The kernel's answer to `tag`; one for a request the host gave up on closes its export.
    fn answer(&self, tag: u32, result: i32) {
        let mut st = self.lock();
        if let Some(p) = st.pending.remove(&tag) {
            drop(st);
            let r = if result < 0 {
                Err(ShmError::from_answer(result.unsigned_abs(), &p.what))
            } else {
                Ok(result)
            };
            p.done.complete(r);
            return;
        }
        let Some(i) = st.lost.iter().position(|&t| t == tag) else {
            return;
        };
        st.lost.remove(i);
        if result < 0 {
            return;
        }
        if st.owed_closes.len() >= self.cap {
            st.owed_closes.pop_front();
            self.log("[host] shm: too many late exports to close: the oldest stays pinned");
        }
        st.owed_closes.push_back(result as u32);
        drop(st);
        self.submitted(true);
    }

    fn set_export(&self, id: u32, serial: u64, info: ExportInfo, runs: Vec<Run>) {
        let mut st = self.lock();
        if !st.closed {
            st.exports.insert(id, (serial, info));
            st.runs.insert(id, runs);
        }
    }

    /// The export is gone: its handles end `Released` (`Closed` for the one closing it).
    fn remove_export(&self, id: u32) {
        let handles = {
            let mut st = self.lock();
            st.exports.remove(&id);
            st.runs.remove(&id);
            st.handles.remove(&id)
        };
        for h in handles.into_iter().flatten().filter_map(|w| w.upgrade()) {
            h.released();
        }
    }

    /// A handle for export `id`, registered while the export still exists.
    fn new_handle(
        &self,
        id: u32,
        what: &str,
    ) -> Result<(Arc<HandleState>, u64, ExportInfo), ShmError> {
        let mut st = self.lock();
        if st.closed {
            return Err(exited());
        }
        let Some((serial, info)) = st.exports.get(&id).cloned() else {
            return Err(no_export(what, id));
        };
        let state = Arc::new(HandleState {
            inner: Mutex::new(HandleInner {
                ended: None,
                closing: false,
            }),
            ended: Condvar::new(),
            counters: self.counters.clone(),
        });
        let list = st.handles.entry(id).or_default();
        list.retain(|w| w.strong_count() > 0);
        list.push(Arc::downgrade(&state));
        self.counters.open.fetch_add(1, Relaxed);
        Ok((state, serial, info))
    }

    /// A handle that ended on its own leaves the registry.
    fn forget(&self, id: u32, state: &Arc<HandleState>) {
        let mut st = self.lock();
        if let Some(list) = st.handles.get_mut(&id) {
            list.retain(|w| w.upgrade().is_some_and(|h| !Arc::ptr_eq(&h, state)));
            if list.is_empty() {
                st.handles.remove(&id);
            }
        }
    }

    /// Asks the kernel to close export `id` and does not wait for its answer.
    fn close_nowait(&self, id: u32) {
        let mut st = self.lock();
        if st.closed || !self.driver {
            return;
        }
        if st.owed_closes.len() >= self.cap {
            st.owed_closes.pop_front();
            self.log("[host] shm: too many late exports to close: the oldest stays pinned");
        }
        st.owed_closes.push_back(id);
        drop(st);
        self.submitted(true);
    }

    pub(crate) fn stats(&self) -> ShmStats {
        let c = &self.counters;
        ShmStats {
            open: c.open.load(Relaxed),
            reads: c.reads.load(Relaxed),
            bytes_read: c.bytes_read.load(Relaxed),
            writes: c.writes.load(Relaxed),
            bytes_written: c.bytes_written.load(Relaxed),
        }
    }

    /// Requests queued or waiting for the kernel's answer (a snapshot refuses then).
    pub(crate) fn busy(&self) -> bool {
        let st = self.lock();
        !st.reqs.is_empty() || !st.pending.is_empty()
    }

    /// Node's `{exports:[{info, runOff, runAddr, runLen}], nextTag}`; Err(`shm requests`) while
    /// a request is pending.
    pub(crate) fn save_state(&self) -> Result<serde_json::Value, String> {
        use serde_json::json;
        let st = self.lock();
        if !st.reqs.is_empty() || !st.pending.is_empty() {
            return Err("shm requests".into());
        }
        let mut ids: Vec<u32> = st.exports.keys().copied().collect();
        ids.sort_unstable();
        let exports: Vec<_> = ids
            .iter()
            .map(|id| {
                let (_, i) = &st.exports[id];
                let runs = st.runs.get(id).map_or(&[][..], |r| r.as_slice());
                json!({
                    "info": {"id": i.id, "size": i.size, "pages": i.pages, "writable": i.writable,
                             "guest": i.guest, "generation": i.generation},
                    "runOff": runs.iter().map(|r| r.off).collect::<Vec<_>>(),
                    "runAddr": runs.iter().map(|r| r.addr).collect::<Vec<_>>(),
                    "runLen": runs.iter().map(|r| r.len).collect::<Vec<_>>(),
                })
            })
            .collect();
        Ok(json!({"exports": exports, "nextTag": st.next_tag}))
    }

    /// The restored kernel does not announce its exports again: take them, and the tag counter,
    /// from the state. The old exports end `Released`. Nothing changes when the state is bad.
    pub(crate) fn restore_state(&self, v: &serde_json::Value) -> Result<(), String> {
        let list = v["exports"].as_array().ok_or("shm: no exports list")?;
        if list.len() > MAX_EXPORTS {
            return Err(format!(
                "shm: {} exports are past {MAX_EXPORTS}",
                list.len()
            ));
        }
        let mut exports = HashMap::new();
        let mut runs = HashMap::new();
        for (n, e) in list.iter().enumerate() {
            let num = |x: &serde_json::Value, what: &str| {
                x.as_u64()
                    .ok_or_else(|| format!("shm: export {n}: bad {what}"))
            };
            let i = &e["info"];
            let id = u32::try_from(num(&i["id"], "id")?).map_err(|_| "shm: bad id")?;
            let pages = u32::try_from(num(&i["pages"], "pages")?).map_err(|_| "shm: bad pages")?;
            let gen_ = u32::try_from(num(&i["generation"], "generation")?)
                .map_err(|_| "shm: bad generation")?;
            let info = ExportInfo {
                id,
                size: num(&i["size"], "size")?,
                pages,
                generation: gen_,
                writable: i["writable"].as_bool().ok_or("shm: bad writable")?,
                guest: i["guest"].as_bool().ok_or("shm: bad guest")?,
            };
            let col = |k: &str| -> Result<Vec<u64>, String> {
                e[k].as_array()
                    .ok_or_else(|| format!("shm: export {id}: no {k}"))?
                    .iter()
                    .map(|x| num(x, k))
                    .collect()
            };
            let (off, addr, len) = (col("runOff")?, col("runAddr")?, col("runLen")?);
            if off.len() != addr.len() || off.len() != len.len() {
                return Err(format!("shm: export {id}: the runs differ in length"));
            }
            let r: Vec<Run> = (0..off.len())
                .map(|k| Run {
                    off: off[k],
                    addr: addr[k],
                    len: len[k],
                })
                .collect();
            check_runs(&r, &info).map_err(|why| format!("shm: export {id}: {why}"))?;
            // A restored export gets a serial no live attach has had.
            let serial = RESTORED_SERIAL + n as u64;
            if exports.insert(id, (serial, info)).is_some() {
                return Err(format!("shm: export {id} twice"));
            }
            runs.insert(id, r);
        }
        let next_tag = v["nextTag"].as_u64().unwrap_or(0) as u32;
        let handles = {
            let mut st = self.lock();
            if st.closed {
                return Err("shm: the kernel exited".into());
            }
            st.exports = exports;
            st.runs = runs;
            st.next_tag = next_tag.max(1);
            std::mem::take(&mut st.handles)
        };
        for h in handles.into_values().flatten().filter_map(|w| w.upgrade()) {
            h.released();
        }
        Ok(())
    }

    /// Every export as the device keeps it, with its serial and runs.
    fn restored_exports(&self) -> HashMap<u32, Export> {
        let st = self.lock();
        let export = |(id, (serial, info)): (&u32, &(u64, ExportInfo))| {
            let runs = st.runs.get(id).cloned().unwrap_or_default();
            let (serial, size, writable) = (*serial, info.size, info.writable);
            // An export with pages or bytes and no runs had a list the host refused.
            let refused = runs.is_empty() && (info.pages > 0 || size > 0);
            let e = Export {
                serial,
                size,
                writable,
                runs,
                refused,
            };
            (*id, e)
        };
        st.exports.iter().map(export).collect()
    }

    /// The description and page runs of export `id` when it is the one `serial` names.
    fn export_runs(&self, id: u32, serial: u64) -> Option<(ExportInfo, Vec<Run>)> {
        let st = self.lock();
        let (s, info) = st.exports.get(&id)?;
        (*s == serial).then(|| (info.clone(), st.runs.get(&id).cloned().unwrap_or_default()))
    }

    #[cfg(test)]
    pub(crate) fn queued(&self) -> usize {
        self.lock().queued()
    }

    #[cfg(test)]
    pub(crate) fn set_next_tag(&self, tag: u32) {
        self.lock().next_tag = tag;
    }
}

/// A run of consecutive pages of an export: its offset in the export, its address, its length.
#[derive(Clone)]
struct Run {
    off: u64,
    addr: u64,
    len: u64,
}

/// What the CPU thread keeps of an export: its page runs, or why the host refused its list.
struct Export {
    serial: u64,
    size: u64,
    writable: bool,
    runs: Vec<Run>,
    refused: bool,
}

/// A restored export's runs as `page_runs` makes them: aligned pages below 4 GiB (a wasm32
/// memory), one after another from offset 0, `pages` in all, holding `size`; or none (refused).
fn check_runs(runs: &[Run], info: &ExportInfo) -> Result<(), String> {
    if runs.is_empty() {
        return Ok(());
    }
    let page = PAGE as u64;
    let mut off = 0u64;
    for r in runs {
        let inside = r.addr.checked_add(r.len).is_some_and(|end| end <= 1 << 32);
        if r.len == 0 || !r.len.is_multiple_of(page) || !r.addr.is_multiple_of(page) || !inside {
            return Err(format!("a bad run at {:#x}", r.addr));
        }
        if r.off != off {
            return Err(format!("a run at offset {} where {off} was due", r.off));
        }
        off = off.saturating_add(r.len);
    }
    if off != u64::from(info.pages) * page || info.size > off {
        return Err(format!(
            "{} pages and {} bytes do not match its runs",
            info.pages, info.size
        ));
    }
    Ok(())
}

/// The runs of the page list at `at` (`n` u32 addresses) for an export of `size` bytes, or why
/// it is refused. Nothing in it is trusted.
fn page_runs(m: &GuestMem, at: u64, size: u64, n: u32) -> Result<Vec<Run>, String> {
    let page = PAGE as u64;
    if u64::from(n) > m.len() / page {
        return Err(format!("{n} pages are more than the memory holds"));
    }
    if size.div_ceil(page) > u64::from(n) {
        return Err(format!("{n} pages are short for {size} bytes"));
    }
    if n == 0 {
        return Ok(Vec::new());
    }
    let list = m
        .get(at, u64::from(n) * 4)
        .map_err(|_| format!("the list at {at:#x} lies outside memory"))?;
    let mut runs: Vec<Run> = Vec::new();
    for (i, c) in list.as_chunks::<4>().0.iter().enumerate() {
        let p = u64::from(u32::from_le_bytes(*c));
        if !p.is_multiple_of(page) {
            return Err(format!("page {i} at {p:#x} is not aligned"));
        }
        if p + page > m.len() {
            return Err(format!("page {i} at {p:#x} lies outside memory"));
        }
        match runs.last_mut() {
            Some(r) if r.addr + r.len == p => r.len += page,
            _ => runs.push(Run {
                off: i as u64 * page,
                addr: p,
                len: page,
            }),
        }
    }
    Ok(runs)
}

/// Calls `f(address, position, length)` for each piece of `[offset, offset + len)` in `runs`.
/// The range is inside the export (checked); Err: the runs do not hold it, or `f` failed.
fn walk(
    runs: &[Run],
    offset: u64,
    len: u64,
    mut f: impl FnMut(u64, usize, usize) -> Result<(), ()>,
) -> Result<(), ()> {
    let mut i = runs.partition_point(|r| r.off <= offset).saturating_sub(1);
    let mut pos = 0u64;
    while pos < len {
        let r = runs.get(i).ok_or(())?;
        let in_run = (offset + pos).checked_sub(r.off).ok_or(())?;
        if in_run >= r.len {
            return Err(());
        }
        let n = (r.len - in_run).min(len - pos);
        f(r.addr + in_run, pos as usize, n as usize)?;
        pos += n;
        i += 1;
    }
    Ok(())
}

/// The device the CPU thread serves, or none (no `--shm`).
pub(crate) struct ShmDevice {
    shared: Option<Arc<ShmShared>>,
    hook: bool,
    /// The kernel asked for the device (`wasm_driver_shm_init`).
    probed: bool,
    exports: HashMap<u32, Export>,
    next_serial: u64,
    bad_buffer_logged: bool,
    over_cap_logged: bool,
}

impl ShmDevice {
    pub(crate) fn new(shared: Option<Arc<ShmShared>>, clock_hook: bool) -> ShmDevice {
        ShmDevice {
            shared,
            hook: clock_hook,
            probed: false,
            exports: HashMap::new(),
            next_serial: 1,
            bad_buffer_logged: false,
            over_cap_logged: false,
        }
    }

    /// -ENODEV without the device, -EINVAL for another request size, else 0.
    pub(crate) fn init(&mut self, req_size: i32) -> i32 {
        self.probed = true;
        if self.shared.is_none() {
            -19
        } else if req_size as u32 as usize != REQ_SIZE {
            -22
        } else {
            0
        }
    }

    /// Requests wait for the kernel (a snapshot refuses then).
    pub(crate) fn busy(&self) -> bool {
        self.shared.as_ref().is_some_and(|s| s.busy())
    }

    /// The machine has the device and the kernel's driver started it.
    pub(crate) fn started(&self) -> bool {
        self.shared.is_some() && self.probed
    }

    /// A restored kernel's exports and tag counter, from its snapshot; its driver had started.
    /// The device keeps the restored serials, so a refresh's attach keeps a handle's.
    pub(crate) fn restore(&mut self, state: &serde_json::Value) -> Result<(), String> {
        let Some(sh) = &self.shared else {
            return Ok(());
        };
        sh.restore_state(state)?;
        self.exports = sh.restored_exports();
        self.probed = true;
        Ok(())
    }

    /// What a snapshot keeps: None without the device, null before the driver's init, else
    /// Node's state, or Err(`shm requests`) while one waits.
    pub(crate) fn state(&self) -> Option<Result<serde_json::Value, String>> {
        let shared = self.shared.as_ref()?;
        Some(match self.probed {
            true => shared.save_state(),
            false => Ok(serde_json::Value::Null),
        })
    }

    /// Copies the next request, cut to `max`, to `buf`: its size, or 0 for none. A `buf` outside
    /// memory drops the request (its caller times out).
    pub(crate) fn request(&mut self, m: &mut GuestMem, buf: u64, max: i32) -> i32 {
        let Some(sh) = &self.shared else {
            return 0;
        };
        let Some(req) = sh.next_request() else {
            return 0;
        };
        let n = (max as u32 as usize).min(REQ_SIZE);
        match m.get_mut(buf, n as u64) {
            Ok(dst) => {
                dst.copy_from_slice(&req[..n]);
                n as i32
            }
            Err(_) => {
                if !std::mem::replace(&mut self.bad_buffer_logged, true) {
                    sh.log(
                        "[host] shm: a request buffer lies outside memory: the request is dropped",
                    );
                }
                0
            }
        }
    }

    /// Takes the page list during the call. A list the host refuses leaves a broken export.
    #[allow(clippy::too_many_arguments)] // the import's own
    pub(crate) fn attach(
        &mut self,
        m: &GuestMem,
        id: i32,
        flags: i32,
        generation: i32,
        size: i64,
        pages: i64,
        npages: i32,
    ) {
        let Some(sh) = self.shared.clone() else {
            return;
        };
        let id = id as u32;
        if !self.exports.contains_key(&id) && self.exports.len() >= MAX_EXPORTS {
            if !std::mem::replace(&mut self.over_cap_logged, true) {
                sh.log(&format!(
                    "[host] shm: export {id} is past the {MAX_EXPORTS} the host keeps: ignored"
                ));
            }
            return;
        }
        let (size, n) = (size as u64, npages as u32);
        let (runs, refused) = match page_runs(m, pages as u64, size, n) {
            Ok(runs) => (runs, false),
            Err(why) => {
                sh.log(&format!("[host] shm: export {id}: a bad page list ({why})"));
                (Vec::new(), true)
            }
        };
        // A re-attach of a live id (a refresh) keeps its serial; a new export gets a new one.
        let serial = self.exports.get(&id).map_or_else(
            || {
                self.next_serial += 1;
                self.next_serial - 1
            },
            |e| e.serial,
        );
        let writable = flags as u32 & FLAG_WRITABLE != 0;
        let shared_runs = runs.clone();
        self.exports.insert(
            id,
            Export {
                serial,
                size,
                writable,
                runs,
                refused,
            },
        );
        let info = ExportInfo {
            id,
            size,
            pages: n,
            generation: generation as u32,
            writable,
            guest: flags as u32 & FLAG_GUEST != 0,
        };
        sh.set_export(id, serial, info, shared_runs);
    }

    /// Forgets the runs before it returns; the kernel frees the pages after.
    pub(crate) fn detach(&mut self, id: i32) {
        let id = id as u32;
        // A restored export is only in the shared state, so it goes whether or not this device has it.
        self.exports.remove(&id);
        if let Some(sh) = &self.shared {
            sh.remove_export(id);
        }
    }

    pub(crate) fn reply(&mut self, tag: i32, result: i32) {
        if let Some(sh) = &self.shared {
            sh.answer(tag as u32, result);
        }
    }

    /// Runs the queued copy jobs; true when bit 7 is owed.
    pub(crate) fn serve(&mut self, m: &mut GuestMem) -> bool {
        if !self.shared.as_ref().is_some_and(|s| s.attn.load(Acquire)) {
            return false;
        }
        let Some(sh) = self.shared.clone() else {
            return false;
        };
        sh.attn.store(false, Release);
        while let Some(job) = sh.take_job() {
            self.adopt(&sh, &job);
            let r = self.copy(m, &job);
            job.done.complete(r);
        }
        sh.owed.swap(false, AcqRel)
    }

    /// The hook is on and a job or a raise waits: one atomic load.
    pub(crate) fn hook_pending(&self) -> bool {
        self.hook && self.shared.as_ref().is_some_and(|s| s.attn.load(Acquire))
    }

    /// A restored export is known to the host only: take its runs when the job names it.
    fn adopt(&mut self, sh: &ShmShared, job: &Job) {
        if self
            .exports
            .get(&job.id)
            .is_some_and(|e| e.serial == job.serial)
        {
            return;
        }
        if let Some((info, runs)) = sh.export_runs(job.id, job.serial) {
            let export = Export {
                serial: job.serial,
                size: info.size,
                writable: info.writable,
                runs,
                refused: false,
            };
            self.exports.insert(job.id, export);
        }
    }

    fn copy(&self, m: &mut GuestMem, job: &Job) -> Result<Vec<u8>, ShmError> {
        let what = job.what;
        let Some(e) = self.exports.get(&job.id).filter(|e| e.serial == job.serial) else {
            return Err(no_export(what, job.id));
        };
        if e.refused {
            let text = format!(
                "{what}: export {} has a page list this host refused",
                job.id
            );
            return Err(ShmError::new(Errno::Eio, text));
        }
        let len = match &job.xfer {
            Xfer::Read { len } => *len,
            Xfer::Write(data) => {
                if !e.writable {
                    let text = format!("write: export {} is read-only for the host", job.id);
                    return Err(ShmError::new(Errno::Eacces, text));
                }
                data.len() as u64
            }
        };
        if job.offset.checked_add(len).is_none_or(|end| end > e.size) {
            let text = format!(
                "{what}: {}+{len} is outside export {} ({} bytes)",
                job.offset, job.id, e.size
            );
            return Err(ShmError::new(Errno::Einval, text));
        }
        let unreadable = || {
            ShmError::new(
                Errno::Eio,
                format!("{what}: export {}'s pages are not in memory", job.id),
            )
        };
        match &job.xfer {
            Xfer::Read { .. } => {
                let mut out = vec![0; len as usize];
                walk(&e.runs, job.offset, len, |addr, pos, n| {
                    let src = m.get(addr, n as u64).map_err(drop)?;
                    out[pos..pos + n].copy_from_slice(src);
                    Ok(())
                })
                .map_err(|()| unreadable())?;
                Ok(out)
            }
            Xfer::Write(data) => {
                walk(&e.runs, job.offset, len, |addr, pos, n| {
                    let dst = m.get_mut(addr, n as u64).map_err(drop)?;
                    dst.copy_from_slice(&data[pos..pos + n]);
                    Ok(())
                })
                .map_err(|()| unreadable())?;
                Ok(Vec::new())
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn export_count(&self) -> usize {
        self.exports.len()
    }
}

/// Where an export came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShmOrigin {
    Host,
    Guest,
}

/// An export as one handle sees it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShmInfo {
    pub id: u32,
    pub name: Option<String>,
    pub origin: ShmOrigin,
    pub size: u64,
    pub pages: u32,
    pub writable: bool,
    pub generation: u32,
}

/// How a handle ended: closed by its own `close`, released by the kernel, or at the machine's end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShmClose {
    Closed,
    Released,
    Exit,
}

impl ShmClose {
    fn name(self) -> &'static str {
        match self {
            ShmClose::Closed => "closed",
            ShmClose::Released => "released",
            ShmClose::Exit => "exit",
        }
    }
}

/// The machine's handles and copies so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ShmStats {
    pub open: u64,
    pub reads: u64,
    pub bytes_read: u64,
    pub writes: u64,
    pub bytes_written: u64,
}

struct HandleInner {
    ended: Option<ShmClose>,
    closing: bool,
}

/// What a handle and the registry share: how the handle ended.
pub(crate) struct HandleState {
    inner: Mutex<HandleInner>,
    ended: Condvar,
    counters: Arc<Counters>,
}

impl HandleState {
    fn lock(&self) -> MutexGuard<'_, HandleInner> {
        self.inner.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn end(&self, how: ShmClose) {
        let mut g = self.lock();
        if g.ended.is_none() {
            g.ended = Some(how);
            self.counters.open.fetch_sub(1, Relaxed);
            self.ended.notify_all();
        }
    }

    fn released(&self) {
        let closing = self.lock().closing;
        self.end(if closing {
            ShmClose::Closed
        } else {
            ShmClose::Released
        });
    }

    fn how(&self) -> Option<ShmClose> {
        self.lock().ended
    }
}

/// A handle to one export of the kernel's (Node's `ShmFile`): copies in and out, no views.
/// Dropping a live one closes it without waiting.
pub struct ShmFile {
    shared: Arc<ShmShared>,
    state: Arc<HandleState>,
    id: u32,
    serial: u64,
    name: Option<String>,
    origin: ShmOrigin,
    last: Mutex<ExportInfo>,
}

impl ShmFile {
    /// A handle to export `id` (an answer of the kernel's or a known id); `what` names the call.
    pub(crate) fn attach(
        shared: &Arc<ShmShared>,
        id: u32,
        what: &str,
        name: Option<&str>,
    ) -> Result<ShmFile, ShmError> {
        let (state, serial, info) = shared.new_handle(id, what)?;
        let origin = if info.guest {
            ShmOrigin::Guest
        } else {
            ShmOrigin::Host
        };
        Ok(ShmFile {
            shared: shared.clone(),
            state,
            id,
            serial,
            name: name.map(str::to_string),
            origin,
            last: Mutex::new(info),
        })
    }

    /// Size, pages and generation of the latest page list the kernel gave.
    pub fn info(&self) -> ShmInfo {
        let latest = self
            .shared
            .export(self.id)
            .filter(|(s, _)| *s == self.serial)
            .map(|(_, e)| e);
        let mut last = self.last.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(e) = latest {
            *last = e;
        }
        ShmInfo {
            id: self.id,
            name: self.name.clone(),
            origin: self.origin,
            size: last.size,
            pages: last.pages,
            writable: last.writable,
            generation: last.generation,
        }
    }

    fn live(&self, what: &str) -> Result<(), ShmError> {
        match self.state.how() {
            None => Ok(()),
            Some(h) => Err(ShmError::new(
                Errno::Ebadf,
                format!("{what}: the handle is closed ({})", h.name()),
            )),
        }
    }

    pub fn read(&self, offset: u64, len: u64) -> Result<Vec<u8>, ShmError> {
        self.live("read")?;
        let data = self.shared.read(self.id, self.serial, offset, len)?;
        let c = &self.shared.counters;
        c.reads.fetch_add(1, Relaxed);
        c.bytes_read.fetch_add(data.len() as u64, Relaxed);
        Ok(data)
    }

    /// The whole export, as its size was when this handle last looked.
    pub fn read_all(&self) -> Result<Vec<u8>, ShmError> {
        self.live("read")?;
        self.read(0, self.info().size)
    }

    pub fn write(&self, offset: u64, data: &[u8]) -> Result<(), ShmError> {
        self.live("write")?;
        self.shared
            .write(self.id, self.serial, offset, data.to_vec())?;
        let c = &self.shared.counters;
        c.writes.fetch_add(1, Relaxed);
        c.bytes_written.fetch_add(data.len() as u64, Relaxed);
        Ok(())
    }

    /// Asks the kernel for a new page list (`force`: even when the file did not change).
    pub fn refresh(&self, force: bool) -> Result<bool, ShmError> {
        self.live("refresh")?;
        let before = self.info().generation;
        let op = ShmOp::Refresh { id: self.id, force };
        self.shared.request(op, &format!("refresh {}", self.id))?;
        Ok(self.info().generation != before)
    }

    /// True when the file changed since the last page list.
    pub fn is_stale(&self) -> Result<bool, ShmError> {
        self.live("isStale")?;
        let what = format!("isStale {}", self.id);
        let r = self.shared.request(ShmOp::Check { id: self.id }, &what)?;
        Ok(r == 1)
    }

    /// Closes a host export for every handle of it; a guest export ends only this handle.
    pub fn close(&self) -> Result<(), ShmError> {
        if self.state.how().is_some() {
            return Ok(());
        }
        if self.origin == ShmOrigin::Host {
            self.state.lock().closing = true;
            let what = format!("close {}", self.id);
            let r = self.shared.request(ShmOp::Close { id: self.id }, &what);
            self.state.lock().closing = false;
            match r {
                Ok(_) => {}
                Err(e) if e.code == ShmCode::Errno(Errno::Enoent) => {}
                Err(e) => {
                    if self.state.how().is_none() {
                        return Err(e);
                    }
                }
            }
        }
        self.state.end(ShmClose::Closed);
        self.shared.forget(self.id, &self.state);
        Ok(())
    }

    pub fn closed(&self) -> Option<ShmClose> {
        self.state.how()
    }

    /// Waits for the handle to end: how it did, or None at the timeout (None: no timeout).
    pub fn wait_closed(&self, timeout: Option<Duration>) -> Option<ShmClose> {
        let deadline = timeout.and_then(|t| Instant::now().checked_add(t));
        let mut g = self.state.lock();
        while g.ended.is_none() {
            g = wait_until(&self.state.ended, g, deadline)?;
        }
        g.ended
    }
}

impl fmt::Debug for ShmFile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShmFile")
            .field("id", &self.id)
            .field("name", &self.name)
            .field("closed", &self.closed())
            .finish()
    }
}

impl Drop for ShmFile {
    fn drop(&mut self) {
        if self.state.how().is_some() {
            return;
        }
        if self.origin == ShmOrigin::Host {
            self.shared.close_nowait(self.id);
        }
        self.state.end(ShmClose::Closed);
        self.shared.forget(self.id, &self.state);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::console::Wake;
    use crate::shmtest::FakeKwshm;
    use crate::vsocktest::{Rng, kept_log};
    use std::sync::Mutex;
    use std::thread::{self, JoinHandle};

    const MS: Duration = Duration::from_millis(1);
    const BUF: u64 = 0x100;
    const MEM: usize = 1 << 20;

    type Lines = Arc<Mutex<Vec<String>>>;

    struct Rig {
        ctl: Arc<Control>,
        sh: Arc<ShmShared>,
        lines: Lines,
    }

    fn rig_with(cfg: &Shm, driver: bool) -> Rig {
        let ctl = Control::new();
        let (log, lines) = kept_log();
        let sh = ShmShared::new(cfg, driver, ctl.clone(), log);
        Rig { ctl, sh, lines }
    }

    fn cfg(requests: usize, timeout: Duration) -> Shm {
        Shm {
            requests,
            timeout,
            clock_hook: true,
        }
    }

    fn rig(timeout: Duration) -> Rig {
        rig_with(&cfg(64, timeout), true)
    }

    /// The device on a 1 MiB memory.
    struct Dev {
        rig: Rig,
        dev: ShmDevice,
        mem: Vec<u8>,
    }

    fn dev(timeout: Duration) -> Dev {
        let rig = rig(timeout);
        let dev = ShmDevice::new(Some(rig.sh.clone()), true);
        Dev {
            rig,
            dev,
            mem: vec![0; MEM],
        }
    }

    impl Dev {
        fn attach(&mut self, id: i32, flags: i32, gen_: i32, size: i64, pages: i64, npages: i32) {
            let m = GuestMem::new(&mut self.mem);
            self.dev.attach(&m, id, flags, gen_, size, pages, npages);
        }

        fn put_pages(&mut self, at: usize, pages: &[u32]) {
            for (i, p) in pages.iter().enumerate() {
                self.mem[at + 4 * i..at + 4 * i + 4].copy_from_slice(&p.to_le_bytes());
            }
        }

        fn request(&mut self, buf: u64, max: i32) -> i32 {
            self.dev
                .request(&mut GuestMem::new(&mut self.mem), buf, max)
        }

        fn serve(&mut self) -> bool {
            self.dev.serve(&mut GuestMem::new(&mut self.mem))
        }

        /// Serves until `h` ends.
        fn drive<T>(&mut self, h: JoinHandle<T>) -> T {
            let t = Instant::now();
            while !h.is_finished() {
                self.serve();
                assert!(t.elapsed() < Duration::from_secs(10), "the job never ended");
                thread::sleep(MS);
            }
            h.join().unwrap()
        }

        fn lines(&self) -> Vec<String> {
            self.rig.lines.lock().unwrap().clone()
        }
    }

    fn until(what: &str, f: impl Fn() -> bool) {
        let t = Instant::now();
        while !f() {
            assert!(t.elapsed() < Duration::from_secs(10), "never: {what}");
            thread::sleep(MS);
        }
    }

    fn open(sh: &Arc<ShmShared>, name: &str) -> JoinHandle<Result<i32, ShmError>> {
        let (sh, name) = (sh.clone(), name.to_string());
        thread::spawn(move || {
            let op = ShmOp::Open {
                name: name.clone().into_bytes(),
            };
            sh.request(op, &format!("open {name:?}"))
        })
    }

    fn read(
        sh: &Arc<ShmShared>,
        id: u32,
        serial: u64,
        at: u64,
        len: u64,
    ) -> JoinHandle<Result<Vec<u8>, ShmError>> {
        let sh = sh.clone();
        thread::spawn(move || sh.read(id, serial, at, len))
    }

    fn write(
        sh: &Arc<ShmShared>,
        id: u32,
        serial: u64,
        at: u64,
        data: &[u8],
    ) -> JoinHandle<Result<(), ShmError>> {
        let (sh, data) = (sh.clone(), data.to_vec());
        thread::spawn(move || sh.write(id, serial, at, data))
    }

    fn u32_le(b: &[u8], at: usize) -> u32 {
        u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
    }

    fn errno(r: Result<impl std::fmt::Debug, ShmError>, code: Errno, text: &str) {
        let e = r.expect_err("an error");
        assert_eq!((e.code, e.message.as_str()), (ShmCode::Errno(code), text));
    }

    #[test]
    fn the_presets_hold_the_designs_values() {
        let want = |requests| Shm {
            requests,
            timeout: Duration::from_secs(10),
            clock_hook: true,
        };
        assert_eq!(Shm::cli(), want(1_024));
        assert_eq!(Shm::closed(), want(64));
        assert_eq!(Shm::default(), Shm::closed());
        let env = |v: &'static str| {
            move |k: &str| (k == "UNKERNEL_VSOCK_CLOCK_HOOK").then(|| v.to_string())
        };
        assert!(!Shm::cli().with_env(env("0")).clock_hook);
        assert!(!Shm::closed().with_env(env("0")).clock_hook);
        assert!(Shm::cli().with_env(env("1")).clock_hook);
        assert!(Shm::cli().with_env(|_| None).clock_hook);
        let off = Shm {
            clock_hook: false,
            ..Shm::cli()
        };
        assert!(!off.with_env(|_| None).clock_hook);
    }

    #[test]
    fn init_answers_as_nodes() {
        assert_eq!(ShmDevice::new(None, true).init(280), -19);
        let mut d = dev(MS * 100);
        assert_eq!(d.dev.init(279), -22);
        assert_eq!(d.dev.init(281), -22);
        assert_eq!(d.dev.init(280), 0);
    }

    #[test]
    fn a_request_is_copied_in_nodes_layout() {
        let mut d = dev(Duration::from_secs(10));
        let sh = d.rig.sh.clone();
        let a = open(&sh, "big");
        until("queued", || sh.queued() == 1);
        assert_eq!(d.request(BUF, 280), 280);
        let b = BUF as usize;
        let req = d.mem[b..b + 280].to_vec();
        assert_eq!(
            [
                u32_le(&req, 0),
                u32_le(&req, 4),
                u32_le(&req, 8),
                u32_le(&req, 12)
            ],
            [1, 1, 0, 0]
        );
        assert_eq!(&req[16..24], &[0; 8]);
        let mut name = [0u8; 256];
        name[..3].copy_from_slice(b"big");
        assert_eq!(&req[24..], &name);
        assert_eq!(d.request(BUF, 280), 0);

        let c = {
            let sh = sh.clone();
            thread::spawn(move || {
                let op = ShmOp::Create {
                    name: b"c".to_vec(),
                    size: 5000,
                    mode: 0o644,
                };
                sh.request(op, "create \"c\"")
            })
        };
        until("queued", || sh.queued() == 1);
        d.mem[b..b + 280].fill(0xee);
        assert_eq!(d.request(BUF, 100), 100);
        let req = &d.mem[b..b + 280];
        assert_eq!(
            [
                u32_le(req, 0),
                u32_le(req, 4),
                u32_le(req, 8),
                u32_le(req, 12)
            ],
            [2, 2, 0, 0o644]
        );
        assert_eq!(u64::from_le_bytes(req[16..24].try_into().unwrap()), 5000);
        assert_eq!(&req[24..26], b"c\0");
        assert!(
            req[100..].iter().all(|&x| x == 0xee),
            "a cut request writes no more"
        );

        sh.close();
        assert_eq!(
            a.join().unwrap().unwrap_err().code,
            ShmCode::Errno(Errno::Econnaborted)
        );
        assert_eq!(
            c.join().unwrap().unwrap_err().code,
            ShmCode::Errno(Errno::Econnaborted)
        );
    }

    #[test]
    fn the_other_ops_use_the_id_and_flags_fields() {
        let mut d = dev(Duration::from_secs(10));
        let sh = d.rig.sh.clone();
        let ops = [
            (ShmOp::Refresh { id: 7, force: true }, [3, 7, 1]),
            (
                ShmOp::Refresh {
                    id: 8,
                    force: false,
                },
                [3, 8, 0],
            ),
            (ShmOp::Check { id: 9 }, [4, 9, 0]),
            (ShmOp::Close { id: 10 }, [5, 10, 0]),
        ];
        for (op, [code, id, flags]) in ops {
            let s = sh.clone();
            let h = thread::spawn(move || s.request(op, "x"));
            until("queued", || sh.queued() == 1);
            assert_eq!(d.request(BUF, 280), 280);
            let req = &d.mem[BUF as usize..BUF as usize + 280];
            assert_eq!(
                [u32_le(req, 0), u32_le(req, 8), u32_le(req, 12)],
                [code, id, flags]
            );
            let tag = u32_le(req, 4) as i32;
            d.dev.reply(tag, 0);
            assert_eq!(h.join().unwrap().unwrap(), 0);
        }
        // Tags count from 1 and go on past 4: unique.
        let h = open(&sh, "t");
        until("queued", || sh.queued() == 1);
        d.request(BUF, 280);
        assert_eq!(u32_le(&d.mem, BUF as usize + 4), 5);
        sh.close();
        h.join().unwrap().unwrap_err();
    }

    #[test]
    fn a_name_too_long_or_with_a_nul_is_refused_before_it_is_queued() {
        let d = dev(Duration::from_secs(10));
        let sh = &d.rig.sh;
        let r = sh.request(
            ShmOp::Open {
                name: vec![b'a'; 256],
            },
            "open",
        );
        errno(r, Errno::Enametoolong, "open: name longer than 255 bytes");
        let r = sh.request(
            ShmOp::Open {
                name: b"a\0b".to_vec(),
            },
            "open",
        );
        errno(r, Errno::Einval, "open: name contains NUL");
        assert_eq!(sh.queued(), 0);
    }

    #[test]
    fn a_reply_completes_its_request_and_an_unknown_tag_is_ignored() {
        let mut d = dev(Duration::from_secs(10));
        let sh = d.rig.sh.clone();
        let a = open(&sh, "x");
        until("queued", || sh.queued() == 1);
        d.request(BUF, 280);
        d.dev.reply(1, 7);
        assert_eq!(a.join().unwrap().unwrap(), 7);

        let b = open(&sh, "x");
        until("queued", || sh.queued() == 1);
        d.request(BUF, 280);
        d.dev.reply(2, -2);
        errno(b.join().unwrap(), Errno::Enoent, "open \"x\": ENOENT");

        let c = open(&sh, "x");
        until("queued", || sh.queued() == 1);
        d.request(BUF, 280);
        d.dev.reply(99, 0);
        thread::sleep(MS * 30);
        assert!(!c.is_finished(), "an unknown tag completes nothing");
        // An errno the table lacks is Node's "E<n>".
        d.dev.reply(3, -4_000);
        let e = c.join().unwrap().unwrap_err();
        assert_eq!(
            (e.code, e.message.as_str()),
            (ShmCode::Other(4_000), "open \"x\": E4000")
        );
        assert_eq!(e.to_string(), "open \"x\": E4000");
    }

    #[test]
    fn tags_wrap_past_u32_max_to_1() {
        let d = dev(Duration::from_secs(10));
        d.rig.sh.set_next_tag(u32::MAX);
        let sh = d.rig.sh.clone();
        let mut d = d;
        let a = open(&sh, "a");
        until("queued", || sh.queued() == 1);
        d.request(BUF, 280);
        assert_eq!(u32_le(&d.mem, BUF as usize + 4), u32::MAX);
        let b = open(&sh, "b");
        until("queued", || sh.queued() == 1);
        d.request(BUF, 280);
        assert_eq!(u32_le(&d.mem, BUF as usize + 4), 1);
        sh.close();
        a.join().unwrap().unwrap_err();
        b.join().unwrap().unwrap_err();
    }

    /// 0x10000, 0x11000 and 0x20000 filled with a pattern.
    fn three_pages(d: &mut Dev) -> Vec<u8> {
        let pages = [0x10000u32, 0x11000, 0x20000];
        for (i, p) in pages.iter().enumerate() {
            for b in 0..4096 {
                d.mem[*p as usize + b] = (i * 40 + b % 37) as u8;
            }
        }
        d.put_pages(0x1000, &pages);
        d.attach(5, FLAG_WRITABLE as i32, 1, 10_000, 0x1000, 3);
        let mut want = d.mem[0x10000..0x12000].to_vec();
        want.extend_from_slice(&d.mem[0x20000..0x20000 + 1808]);
        want
    }

    #[test]
    fn attach_keeps_runs_and_copies_across_them() {
        let mut d = dev(Duration::from_secs(10));
        let want = three_pages(&mut d);
        let (serial, info) = d.rig.sh.export(5).unwrap();
        let expected = ExportInfo {
            id: 5,
            size: 10_000,
            pages: 3,
            generation: 1,
            writable: true,
            guest: false,
        };
        assert_eq!(info, expected);
        let sh = d.rig.sh.clone();
        let h = read(&sh, 5, serial, 0, 10_000);
        assert_eq!(d.drive(h).unwrap(), want);
        // Inside a run, then across the gap between two runs.
        let h = read(&sh, 5, serial, 4_095, 10);
        assert_eq!(d.drive(h).unwrap(), want[4_095..4_105]);
        let h = read(&sh, 5, serial, 8_190, 10);
        assert_eq!(d.drive(h).unwrap(), want[8_190..8_200]);
        let h = read(&sh, 5, serial, 10_000, 0);
        assert_eq!(d.drive(h).unwrap(), Vec::<u8>::new());

        let h = write(&sh, 5, serial, 8_190, &[1, 2, 3, 4]);
        d.drive(h).unwrap();
        assert_eq!(&d.mem[0x11ffe..0x12000], &[1, 2]);
        assert_eq!(&d.mem[0x20000..0x20002], &[3, 4]);
        assert_eq!(
            d.mem[0x20002], want[8_194],
            "the bytes after are not touched"
        );
    }

    #[test]
    fn host_copies_are_checked_against_the_export() {
        let mut d = dev(Duration::from_secs(10));
        three_pages(&mut d);
        let sh = d.rig.sh.clone();
        let (serial, _) = sh.export(5).unwrap();
        let h = read(&sh, 5, serial, 9_999, 2);
        errno(
            d.drive(h),
            Errno::Einval,
            "read: 9999+2 is outside export 5 (10000 bytes)",
        );
        let h = read(&sh, 5, serial, u64::MAX, 2);
        errno(
            d.drive(h),
            Errno::Einval,
            &format!("read: {}+2 is outside export 5 (10000 bytes)", u64::MAX),
        );
        let h = write(&sh, 5, serial, 9_999, &[0, 0]);
        errno(
            d.drive(h),
            Errno::Einval,
            "write: 9999+2 is outside export 5 (10000 bytes)",
        );
        // A read-only export, and ids and serials that are not there.
        d.put_pages(0x1000, &[0x10000]);
        d.attach(6, 0, 1, 100, 0x1000, 1);
        let (s6, info) = sh.export(6).unwrap();
        assert!(!info.writable);
        let h = write(&sh, 6, s6, 0, &[9]);
        errno(
            d.drive(h),
            Errno::Eacces,
            "write: export 6 is read-only for the host",
        );
        errno(sh.read(77, 1, 0, 1), Errno::Enoent, "read: no export 77");
        errno(
            sh.read(5, serial + 1000, 0, 1),
            Errno::Enoent,
            "read: no export 5",
        );
    }

    #[test]
    fn a_bad_page_list_makes_a_broken_export() {
        let mut d = dev(Duration::from_secs(10));
        let sh = d.rig.sh.clone();
        // (id, size, list pointer, npages, the page list's contents)
        let cases: [(i32, i64, i64, i32, &[u32]); 6] = [
            (1, 4096, 0xffff_fff0, 1, &[]),
            (2, 4096, 0x1000, 1, &[0x10001]),
            (3, 4096, 0x1000, 1, &[0x20_0000]),
            (4, 9_000, 0x1000, 2, &[0x10000, 0x11000]),
            (5, 4096, 0x1000, i32::MIN, &[0x10000]),
            (6, 4096, 0x1000, 1, &[0xffff_f000]),
        ];
        for (id, size, at, npages, list) in cases {
            d.put_pages(0x1000, list);
            d.attach(id, FLAG_WRITABLE as i32, 1, size, at, npages);
            let (serial, info) = sh
                .export(id as u32)
                .unwrap_or_else(|| panic!("export {id}"));
            assert_eq!(
                (info.size, info.pages),
                (size as u64, npages as u32),
                "case {id}"
            );
            let want = format!("export {id} has a page list this host refused");
            let h = read(&sh, id as u32, serial, 0, 1);
            errno(d.drive(h), Errno::Eio, &format!("read: {want}"));
            let h = write(&sh, id as u32, serial, 0, &[1]);
            errno(d.drive(h), Errno::Eio, &format!("write: {want}"));
        }
        let lines = d.lines();
        assert_eq!(lines.len(), 6, "{lines:?}");
        for (i, l) in lines.iter().enumerate() {
            let head = format!("[host] shm: export {}: a bad page list (", i + 1);
            assert!(l.starts_with(&head) && l.ends_with(')'), "{l}");
        }
        // A refused page list changed no memory.
        assert!(d.mem[0x10000..0x12000].iter().all(|&b| b == 0));
    }

    #[test]
    fn a_read_queued_before_a_detach_fails_and_reads_nothing() {
        let mut d = dev(Duration::from_secs(10));
        three_pages(&mut d);
        let sh = d.rig.sh.clone();
        let (serial, _) = sh.export(5).unwrap();
        let h = read(&sh, 5, serial, 0, 100);
        let w = write(&sh, 5, serial, 0, &[0xaa; 8]);
        until("queued", || sh.queued() == 2);
        d.dev.detach(5);
        assert!(sh.export(5).is_none());
        let before = d.mem.clone();
        d.serve();
        errno(h.join().unwrap(), Errno::Enoent, "read: no export 5");
        errno(w.join().unwrap(), Errno::Enoent, "write: no export 5");
        assert_eq!(d.mem, before, "no page was read or written");
    }

    #[test]
    fn a_reattach_keeps_the_serial_and_a_new_export_gets_a_new_one() {
        let mut d = dev(Duration::from_secs(10));
        let sh = d.rig.sh.clone();
        d.put_pages(0x1000, &[0x10000]);
        d.attach(5, 1, 1, 100, 0x1000, 1);
        let (s1, i1) = sh.export(5).unwrap();
        d.attach(5, 1, 2, 100, 0x1000, 1);
        let (s2, i2) = sh.export(5).unwrap();
        assert_eq!((s2, i1.generation, i2.generation), (s1, 1, 2));
        d.dev.detach(5);
        d.attach(5, 1, 1, 100, 0x1000, 1);
        let (s3, _) = sh.export(5).unwrap();
        assert_ne!(s3, s1);
        errno(sh.read(5, s1, 0, 1), Errno::Enoent, "read: no export 5");
        let h = read(&sh, 5, s3, 0, 1);
        d.drive(h).unwrap();
    }

    #[test]
    fn the_export_cap_ignores_a_4097th_id() {
        let mut d = dev(Duration::from_secs(10));
        for id in 0..4_096 {
            d.attach(id, 1, 1, 0, 0, 0);
        }
        assert_eq!(d.dev.export_count(), 4_096);
        d.attach(5_000, 1, 1, 0, 0, 0);
        d.attach(5_001, 1, 1, 0, 0, 0);
        assert_eq!(d.dev.export_count(), 4_096);
        assert!(d.rig.sh.export(5_000).is_none());
        assert_eq!(d.lines().len(), 1, "{:?}", d.lines());
        // A live id still re-attaches, and a freed one makes room.
        d.attach(7, 1, 2, 0, 0, 0);
        assert_eq!(d.rig.sh.export(7).unwrap().1.generation, 2);
        d.dev.detach(7);
        d.attach(5_000, 1, 1, 0, 0, 0);
        assert!(d.rig.sh.export(5_000).is_some());
    }

    #[test]
    fn a_request_buffer_outside_memory_drops_the_request_and_logs_once() {
        let mut d = dev(MS * 200);
        let sh = d.rig.sh.clone();
        for _ in 0..2 {
            let h = open(&sh, "x");
            until("queued", || sh.queued() == 1);
            assert_eq!(d.request(MEM as u64 - 100, 280), 0);
            assert_eq!(sh.queued(), 0, "the request is gone");
            errno(
                h.join().unwrap(),
                Errno::Etimedout,
                "open \"x\": no answer from the kernel within 200 ms",
            );
        }
        assert_eq!(d.lines().len(), 1, "{:?}", d.lines());
    }

    #[test]
    fn requests_time_out_and_are_removed() {
        let r = rig(MS * 50);
        let fake = FakeKwshm::start(r.sh.clone());
        fake.put("x", b"abc");
        fake.mute(true);
        let t = Instant::now();
        let e = r.sh.request(
            ShmOp::Open {
                name: b"x".to_vec(),
            },
            "open \"x\"",
        );
        errno(
            e,
            Errno::Etimedout,
            "open \"x\": no answer from the kernel within 50 ms",
        );
        assert!(t.elapsed() >= MS * 50);
        assert_eq!(r.sh.queued(), 0);
        fake.mute(false);
        thread::sleep(MS * 60);
        assert_eq!(
            fake.seen(),
            Vec::<(u32, u32)>::new(),
            "the removed request never reaches the kernel"
        );
    }

    #[test]
    fn a_late_answer_to_a_timed_out_open_closes_the_export() {
        let r = rig(MS * 50);
        let fake = FakeKwshm::start(r.sh.clone());
        fake.put("x", b"abc");
        fake.delay(MS * 80);
        let e = r.sh.request(
            ShmOp::Open {
                name: b"x".to_vec(),
            },
            "open \"x\"",
        );
        assert_eq!(e.unwrap_err().code, ShmCode::Errno(Errno::Etimedout));
        until("the CLOSE", || fake.seen().len() == 2);
        assert_eq!(fake.seen(), vec![(1, 0), (5, 1)]);
        until("detached", || r.sh.export(1).is_none());
        // A late answer to a request that is no OPEN or CREATE asks for nothing.
        let e = r.sh.request(ShmOp::Check { id: 99 }, "check");
        assert_eq!(e.unwrap_err().code, ShmCode::Errno(Errno::Etimedout));
        thread::sleep(MS * 300);
        assert_eq!(fake.seen().len(), 3);
    }

    #[test]
    fn the_queue_cap_delays_and_never_drops() {
        let r = rig_with(&cfg(2, Duration::from_secs(10)), true);
        let fake = FakeKwshm::start(r.sh.clone());
        for n in ["a", "b", "c"] {
            fake.put(n, n.as_bytes());
        }
        fake.mute(true);
        let hs: Vec<_> = ["a", "b", "c"].iter().map(|n| open(&r.sh, n)).collect();
        until("two queued", || r.sh.queued() == 2);
        thread::sleep(MS * 50);
        assert_eq!(r.sh.queued(), 2, "a third waits for room");
        assert!(hs.iter().all(|h| !h.is_finished()));
        fake.mute(false);
        let mut ids: Vec<i32> = hs.into_iter().map(|h| h.join().unwrap().unwrap()).collect();
        ids.sort();
        assert_eq!(ids, vec![1, 2, 3]);
        assert_eq!(fake.seen().len(), 3);

        // With no room for the whole timeout a caller gets ETIMEDOUT, and the queue holds.
        let r = rig_with(&cfg(1, MS * 50), true);
        let fake = FakeKwshm::start(r.sh.clone());
        fake.mute(true);
        let first = open(&r.sh, "a");
        until("queued", || r.sh.queued() == 1);
        let e = r.sh.request(
            ShmOp::Open {
                name: b"b".to_vec(),
            },
            "open \"b\"",
        );
        errno(
            e,
            Errno::Etimedout,
            "open \"b\": no answer from the kernel within 50 ms",
        );
        assert_eq!(
            first.join().unwrap().unwrap_err().code,
            ShmCode::Errno(Errno::Etimedout)
        );
    }

    #[test]
    fn a_job_waits_for_the_cpu_thread_within_its_timeout() {
        let mut d = dev(MS * 50);
        three_pages(&mut d);
        let sh = d.rig.sh.clone();
        let (serial, _) = sh.export(5).unwrap();
        errno(
            sh.read(5, serial, 0, 4),
            Errno::Etimedout,
            "read: no answer from the kernel within 50 ms",
        );
        assert_eq!(sh.queued(), 0, "the timed out job was removed");
        d.serve();
        assert_eq!(d.mem[0x10000], 0, "and the CPU thread has nothing to run");
    }

    #[test]
    fn close_fails_what_is_pending_with_econnaborted() {
        let r = rig(Duration::from_secs(10));
        let fake = FakeKwshm::start(r.sh.clone());
        fake.put("x", b"abc");
        let id =
            r.sh.request(
                ShmOp::Open {
                    name: b"x".to_vec(),
                },
                "open \"x\"",
            )
            .unwrap() as u32;
        let (serial, _) = r.sh.export(id).unwrap();
        fake.mute(true);
        let h = open(&r.sh, "x");
        until("queued", || r.sh.queued() == 1);
        r.sh.close();
        assert!(r.sh.is_closed());
        errno(
            h.join().unwrap(),
            Errno::Econnaborted,
            "open \"x\": the kernel exited",
        );
        errno(
            r.sh.request(
                ShmOp::Open {
                    name: b"x".to_vec(),
                },
                "open \"x\"",
            ),
            Errno::Econnaborted,
            "the kernel exited",
        );
        assert!(r.sh.export(id).is_none(), "every export is forgotten");
        errno(
            r.sh.read(id, serial, 0, 1),
            Errno::Econnaborted,
            "the kernel exited",
        );
        r.sh.close();
    }

    #[test]
    fn close_fails_a_queued_job_and_a_request_waiting_for_room() {
        let mut d = dev(Duration::from_secs(10));
        three_pages(&mut d);
        let sh = d.rig.sh.clone();
        let (serial, _) = sh.export(5).unwrap();
        let h = read(&sh, 5, serial, 0, 4);
        until("queued", || sh.queued() == 1);
        sh.close();
        errno(
            h.join().unwrap(),
            Errno::Econnaborted,
            "read: the kernel exited",
        );

        let r = rig_with(&cfg(1, Duration::from_secs(10)), true);
        let first = open(&r.sh, "a");
        until("queued", || r.sh.queued() == 1);
        let waiting = open(&r.sh, "b");
        thread::sleep(MS * 30);
        r.sh.close();
        errno(
            first.join().unwrap(),
            Errno::Econnaborted,
            "open \"a\": the kernel exited",
        );
        errno(
            waiting.join().unwrap(),
            Errno::Econnaborted,
            "open \"b\": the kernel exited",
        );
    }

    #[test]
    fn without_the_driver_a_request_fails_with_enodev_at_once() {
        let r = rig_with(&Shm::closed(), false);
        assert!(!r.sh.driver());
        let t = Instant::now();
        let e = r.sh.request(
            ShmOp::Open {
                name: b"x".to_vec(),
            },
            "open \"x\"",
        );
        errno(e, Errno::Enodev, "open \"x\": the kernel has no kwshm");
        assert!(t.elapsed() < MS * 10, "{:?}", t.elapsed());
        assert_eq!(r.sh.queued(), 0);
    }

    #[test]
    fn the_calls_run_against_a_kernel_end_to_end() {
        let r = rig(Duration::from_secs(10));
        let sh = &r.sh;
        let fake = FakeKwshm::start(sh.clone());
        let call = |op: ShmOp, what: &str| sh.request(op, what);
        let named = |name: &str| name.as_bytes().to_vec();
        let content: Vec<u8> = (0..10_000u32).map(|i| (i % 251) as u8).collect();
        fake.put("f", &content);
        let id = call(ShmOp::Open { name: named("f") }, "open").unwrap() as u32;
        let (serial, info) = sh.export(id).unwrap();
        assert_eq!((info.size, info.pages, info.generation), (10_000, 3, 1));
        assert!(info.writable && !info.guest);
        assert_eq!(sh.read(id, serial, 0, 10_000).unwrap(), content);
        sh.write(id, serial, 5_000, b"hello".to_vec()).unwrap();
        assert_eq!(&fake.content("f")[5_000..5_005], b"hello");

        let c = call(
            ShmOp::Create {
                name: named("n"),
                size: 5_000,
                mode: 0o644,
            },
            "create",
        )
        .unwrap() as u32;
        let (cs, ci) = sh.export(c).unwrap();
        assert_eq!(ci.size, 5_000);
        assert_eq!(sh.read(c, cs, 0, 5_000).unwrap(), vec![0; 5_000]);
        let create = |name: &str| {
            call(
                ShmOp::Create {
                    name: named(name),
                    size: 1,
                    mode: 0o600,
                },
                "create",
            )
        };
        errno(create("n"), Errno::Eexist, "create: EEXIST");
        errno(create("a/b"), Errno::Einval, "create: EINVAL");
        errno(create("a..b"), Errno::Einval, "create: EINVAL");
        errno(create(""), Errno::Einval, "create: EINVAL");
        errno(create("dir"), Errno::Eisdir, "create: EISDIR");
        errno(
            call(ShmOp::Open { name: named("zzz") }, "open"),
            Errno::Enoent,
            "open: ENOENT",
        );

        assert_eq!(call(ShmOp::Check { id }, "check").unwrap(), 0);
        fake.truncate("f", 4_000);
        assert_eq!(call(ShmOp::Check { id }, "check").unwrap(), 1);
        assert_eq!(
            call(ShmOp::Refresh { id, force: false }, "refresh").unwrap(),
            0
        );
        let (s2, i2) = sh.export(id).unwrap();
        assert_eq!(
            (s2, i2.generation, i2.size, i2.pages),
            (serial, 2, 4_000, 1)
        );
        assert_eq!(sh.read(id, serial, 0, 4_000).unwrap(), content[..4_000]);
        assert_eq!(
            sh.read(id, serial, 0, 4_001).unwrap_err().code,
            ShmCode::Errno(Errno::Einval)
        );
        assert_eq!(call(ShmOp::Check { id }, "check").unwrap(), 0);
        assert_eq!(call(ShmOp::Close { id }, "close").unwrap(), 0);
        assert!(sh.export(id).is_none());
        errno(
            sh.read(id, serial, 0, 1),
            Errno::Enoent,
            &format!("read: no export {id}"),
        );

        let g = fake.guest_export(b"guest data", false);
        let (gs, gi) = sh.export(g).unwrap();
        assert!(gi.guest && !gi.writable);
        assert_eq!(sh.read(g, gs, 6, 4).unwrap(), b"data");
        errno(
            sh.write(g, gs, 0, vec![1]),
            Errno::Eacces,
            &format!("write: export {g} is read-only for the host"),
        );
        fake.guest_release(g);
        assert!(sh.export(g).is_none());
        errno(
            sh.read(g, gs, 0, 1),
            Errno::Enoent,
            &format!("read: no export {g}"),
        );
    }

    #[test]
    fn a_submit_wakes_the_cpu_thread_and_the_hook_follows_the_queue() {
        let mut d = dev(Duration::from_secs(10));
        let sh = d.rig.sh.clone();
        assert!(!d.dev.hook_pending());
        let h = open(&sh, "x");
        assert_eq!(d.rig.ctl.wait_idle(Some(Duration::from_secs(5))), Wake::Shm);
        assert!(d.dev.hook_pending());
        assert!(d.serve(), "bit 7 is owed for the request");
        assert!(!d.dev.hook_pending());
        assert!(!d.serve(), "and once");
        assert_eq!(d.request(BUF, 280), 280);
        d.dev.reply(1, 3);
        assert_eq!(h.join().unwrap().unwrap(), 3);
        // A job alone makes the hook pending but owes no bit.
        three_pages(&mut d);
        let (serial, _) = sh.export(5).unwrap();
        let r = read(&sh, 5, serial, 0, 1);
        until("the hook", || d.dev.hook_pending());
        assert!(!d.serve());
        r.join().unwrap().unwrap();
        // The hook off: never pending.
        let off = ShmDevice::new(Some(sh.clone()), false);
        let h = open(&sh, "y");
        until("queued", || sh.queued() == 1);
        assert!(!off.hook_pending());
        assert!(!ShmDevice::new(None, true).hook_pending());
        sh.close();
        h.join().unwrap().unwrap_err();
    }

    #[test]
    fn a_device_without_a_shared_part_answers_not_present() {
        let mut mem = vec![0u8; 4096];
        let mut d = ShmDevice::new(None, true);
        let m = GuestMem::new(&mut mem);
        d.attach(&m, 1, 1, 1, 1, 0, 0);
        d.detach(1);
        d.reply(1, 0);
        assert_eq!(d.request(&mut GuestMem::new(&mut mem), 0, 280), 0);
        assert!(!d.serve(&mut GuestMem::new(&mut mem)));
    }

    #[test]
    fn random_page_lists_and_requests_never_panic() {
        let r = rig_with(&cfg(64, MS * 20), true);
        let sh = r.sh.clone();
        let mut dev = ShmDevice::new(Some(sh.clone()), true);
        let mut mem = vec![0u8; MEM];
        let mut rng = Rng::new(0x5f3);
        // The low part holds page addresses, half of them good.
        for i in 0..4096 {
            let p = if rng.below(2) == 0 {
                (rng.below(240) as u32 + 16) * 4096
            } else {
                rng.next() as u32
            };
            mem[4 * i..4 * i + 4].copy_from_slice(&p.to_le_bytes());
        }
        let mut threads: Vec<JoinHandle<()>> = Vec::new();
        for round in 0..10_000u32 {
            let mut m = GuestMem::new(&mut mem);
            match rng.below(6) {
                0 | 1 => {
                    let id = rng.below(6_000) as i32;
                    let size =
                        [rng.below(1 << 20) as i64, rng.next() as i64, 0][rng.below(3) as usize];
                    let at = [
                        rng.below(0x4000) as i64 & !3,
                        rng.below(1 << 21) as i64,
                        rng.next() as i64,
                    ][rng.below(3) as usize];
                    let n = [rng.below(300) as i32, rng.next() as i32, 0][rng.below(3) as usize];
                    dev.attach(&m, id, rng.next() as i32, rng.next() as i32, size, at, n);
                }
                2 => dev.detach(rng.below(6_000) as i32),
                3 => dev.reply(rng.below(70) as i32, rng.next() as i32),
                4 => {
                    let buf = [rng.below(1 << 21), rng.next(), 0x100][rng.below(3) as usize];
                    dev.request(&mut m, buf, rng.next() as i32);
                }
                _ => {
                    dev.serve(&mut m);
                }
            }
            if round % 97 == 0 {
                let s = sh.clone();
                threads.push(thread::spawn(move || {
                    drop(s.request(
                        ShmOp::Open {
                            name: b"x".to_vec(),
                        },
                        "open",
                    ));
                }));
            }
            if round % 89 == 0 {
                let id = rng.below(6_000) as u32;
                let serial = sh.export(id).map_or(1, |(s, _)| s);
                let (off, len) = (rng.below(1 << 14), rng.below(1 << 14));
                let s = sh.clone();
                if rng.below(2) == 0 {
                    threads.push(thread::spawn(move || drop(s.read(id, serial, off, len))));
                } else {
                    threads.push(thread::spawn(move || {
                        drop(s.write(id, serial, off, vec![7; len as usize]))
                    }));
                }
            }
            assert!(dev.export_count() <= 4_096);
        }
        let t = Instant::now();
        while !threads.iter().all(|h| h.is_finished()) {
            dev.serve(&mut GuestMem::new(&mut mem));
            assert!(
                t.elapsed() < Duration::from_secs(10),
                "a caller never ended"
            );
            thread::sleep(MS);
        }
        for h in threads {
            h.join().unwrap();
        }
        sh.close();
    }

    #[test]
    fn shm_state_has_nodes_shape_and_round_trips() {
        let mut d = dev(Duration::from_secs(10));
        let sh = d.rig.sh.clone();
        // Two exports: pages 0x10000 and 0x11000 are consecutive, 0x20000 is apart.
        d.put_pages(0x1000, &[0x10000, 0x11000, 0x20000]);
        d.attach(5, 1, 1, 3 * 4096 - 7, 0x1000, 3);
        d.put_pages(0x1100, &[0x30000]);
        d.attach(9, 2, 4, 100, 0x1100, 1);
        d.mem[0x10000..0x10000 + 5].copy_from_slice(b"hello");
        d.mem[0x30000..0x30000 + 5].copy_from_slice(b"guest");
        let v = sh.save_state().unwrap();
        assert_eq!(v["nextTag"], 1);
        let mut ex: Vec<_> = v["exports"].as_array().unwrap().clone();
        ex.sort_by_key(|e| e["info"]["id"].as_u64());
        assert_eq!(
            ex[0],
            serde_json::json!({"info": {"id": 5, "size": 3 * 4096 - 7, "pages": 3,
                "writable": true, "guest": false, "generation": 1},
                "runOff": [0, 8192], "runAddr": [0x10000, 0x20000], "runLen": [8192, 4096]})
        );
        assert_eq!(
            ex[1],
            serde_json::json!({"info": {"id": 9, "size": 100, "pages": 1,
                "writable": false, "guest": true, "generation": 4},
                "runOff": [0], "runAddr": [0x30000], "runLen": [4096]})
        );
        // A new host (no kernel announcements) takes the exports from the state.
        let r2 = rig(Duration::from_secs(10));
        r2.sh.restore_state(&v).unwrap();
        assert_eq!(r2.sh.stats(), sh.stats());
        for id in [5, 9] {
            let (_, a) = sh.export(id).unwrap();
            let (_, b) = r2.sh.export(id).unwrap();
            assert_eq!(a, b);
            ShmFile::attach(&r2.sh, id, "open", None).unwrap();
        }
        assert_eq!(
            r2.sh.save_state().unwrap()["exports"]
                .as_array()
                .unwrap()
                .len(),
            2
        );
        // Its device, on the same memory, reads the restored export's pages.
        let mut dev2 = ShmDevice::new(Some(r2.sh.clone()), true);
        let (serial, _) = r2.sh.export(5).unwrap();
        let h = read(&r2.sh, 5, serial, 0, 5);
        let t = Instant::now();
        while !h.is_finished() {
            dev2.serve(&mut GuestMem::new(&mut d.mem));
            assert!(
                t.elapsed() < Duration::from_secs(10),
                "the read never ended"
            );
            thread::sleep(MS);
        }
        assert_eq!(h.join().unwrap().unwrap(), b"hello");
    }

    /// The CPU thread at an interrupt point between a caller's two stores still raises bit 7.
    #[test]
    fn a_serve_between_the_stores_of_a_request_loses_no_raise() {
        let d = Arc::new(Mutex::new(dev(MS * 200)));
        let sh = d.lock().unwrap().rig.sh.clone();
        let early = Arc::new(AtomicBool::new(false));
        let (dd, e) = (d.clone(), early.clone());
        let hook: Box<dyn FnOnce() + Send> = Box::new(move || {
            e.store(dd.lock().unwrap().serve(), Relaxed);
        });
        *sh.lock_hook() = Some(hook);
        let h = open(&sh, "x");
        // The kernel's work item takes requests only once bit 7 was raised.
        let mut raised = false;
        while !h.is_finished() {
            let mut g = d.lock().unwrap();
            raised |= g.serve() | early.swap(false, Relaxed);
            if raised && g.request(BUF, 280) == 280 {
                g.dev.reply(1, 3);
            }
            drop(g);
            thread::sleep(MS);
        }
        assert_eq!(h.join().unwrap().map_err(|e| e.message), Ok(3));
    }

    /// The kernel answers a REFRESH of a restored export by attaching it again.
    #[test]
    fn a_restored_export_refreshes_and_reads_on() {
        let mut d = dev(Duration::from_secs(10));
        three_pages(&mut d);
        let v = d.rig.sh.save_state().unwrap();
        let mut d2 = dev(Duration::from_secs(10));
        d2.mem = d.mem.clone();
        d2.dev.restore(&v).unwrap();
        let sh = d2.rig.sh.clone();
        let f = Arc::new(ShmFile::attach(&sh, 5, "open", None).unwrap());
        let g = f.clone();
        let h = thread::spawn(move || g.refresh(true));
        until("queued", || sh.queued() == 1);
        assert_eq!(d2.request(BUF, 280), 280);
        d2.attach(5, FLAG_WRITABLE as i32, 2, 10_000, 0x1000, 3);
        d2.dev.reply(u32_le(&d2.mem, BUF as usize + 4) as i32, 0);
        assert_eq!(h.join().unwrap().map_err(|e| e.message), Ok(true));
        assert_eq!(f.info().generation, 2);
        let g = f.clone();
        let r = d2.drive(thread::spawn(move || g.read(0, 4)));
        assert_eq!(
            r.map_err(|e| e.message),
            Ok(d.mem[0x10000..0x10004].to_vec())
        );
    }

    #[test]
    fn a_snapshot_with_a_refused_export_restores_and_the_export_reads_eio() {
        let mut d = dev(Duration::from_secs(10));
        d.put_pages(0x1000, &[0x10001]);
        d.attach(2, FLAG_WRITABLE as i32, 1, 4096, 0x1000, 1);
        let v = d.rig.sh.save_state().unwrap();
        let mut d2 = dev(Duration::from_secs(10));
        d2.dev
            .restore(&v)
            .expect("a snapshot this host made restores");
        let sh = d2.rig.sh.clone();
        let (serial, _) = sh.export(2).expect("the export is restored");
        let want = "export 2 has a page list this host refused";
        let h = read(&sh, 2, serial, 0, 1);
        errno(d2.drive(h), Errno::Eio, &format!("read: {want}"));
    }

    /// Serves until `h` ends; each request it takes gets `answer`.
    fn answered<T>(d: &mut Dev, h: JoinHandle<T>, answer: i32) -> T {
        let t = Instant::now();
        while !h.is_finished() {
            if d.request(BUF, 280) == 280 {
                d.dev.reply(u32_le(&d.mem, BUF as usize + 4) as i32, answer);
            }
            assert!(t.elapsed() < Duration::from_secs(10), "no answer");
            thread::sleep(MS);
        }
        h.join().unwrap()
    }

    #[test]
    fn a_handles_request_texts_name_its_export_as_nodes() {
        let mut d = dev(Duration::from_secs(10));
        three_pages(&mut d);
        let f = Arc::new(ShmFile::attach(&d.rig.sh, 5, "open", None).unwrap());
        let g = f.clone();
        let r = answered(&mut d, thread::spawn(move || g.refresh(false)), -5);
        errno(r, Errno::Eio, "refresh 5: EIO");
        let g = f.clone();
        let r = answered(&mut d, thread::spawn(move || g.is_stale()), -5);
        errno(r, Errno::Eio, "isStale 5: EIO");
        let g = f.clone();
        let r = answered(&mut d, thread::spawn(move || g.close()), -5);
        errno(r, Errno::Eio, "close 5: EIO");
    }

    #[test]
    fn a_restored_state_with_bad_runs_is_refused_and_changes_nothing() {
        let mut d = dev(Duration::from_secs(10));
        three_pages(&mut d);
        let good = d.rig.sh.save_state().unwrap();
        use serde_json::json;
        let bad = |f: &dyn Fn(&mut serde_json::Value)| {
            let mut s = good.clone();
            f(&mut s["exports"][0]);
            s
        };
        let cases = [
            bad(&|e| e["runAddr"] = json!([u64::MAX - 4095, 0x20000])),
            bad(&|e| e["runAddr"] = json!([0x10001, 0x20000])),
            bad(&|e| e["runOff"] = json!([0, 4096])),
            bad(&|e| e["runLen"] = json!([8192, 0])),
            bad(&|e| e["info"]["size"] = json!(3 * 4096 + 1)),
            bad(&|e| e["info"]["pages"] = json!(4)),
            bad(&|e| e["info"]["size"] = json!(1u64 << 40)),
        ];
        let r2 = rig(Duration::from_secs(10));
        for (i, v) in cases.iter().enumerate() {
            assert!(r2.sh.restore_state(v).is_err(), "case {i}");
            assert!(r2.sh.export(5).is_none(), "case {i}: nothing restored");
        }
        r2.sh.restore_state(&good).unwrap();
        assert!(r2.sh.export(5).is_some());
    }

    #[test]
    fn shm_save_refuses_while_a_request_is_pending() {
        let d = dev(Duration::from_secs(10));
        let sh = d.rig.sh.clone();
        assert!(!sh.busy());
        let h = open(&sh, "x");
        until("queued", || sh.busy());
        assert!(sh.save_state().is_err());
        sh.close();
        drop(h.join());
    }
}
