// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! One sandbox: its phase, the op that holds it, its job table, its last use and console ring; an
//! owner's ended names.

use std::collections::{HashMap, VecDeque};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};

use wasmkernel::Machine;

use crate::error::{Error, Limit};
use crate::running::Job;

/// The console bytes kept per live sandbox.
const OUT_RING_BYTES: usize = 64 << 10;
/// A log line longer than this is written in parts.
const LOG_LINE_BYTES: usize = 16 << 10;
/// The ended names an owner keeps; the oldest goes first.
pub(crate) const ENDED_MAX: usize = 64;

pub(crate) fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Where a sandbox is in its life (§6.6).
pub(crate) enum Phase {
    /// Its machine starts; calls that need it wait.
    Starting,
    Running(Machine),
    /// Saved and stopped while idle: no machine, no slot; a call restores it first.
    Suspended,
    /// Ended by itself; the name is in its owner's ended table.
    Ended(String),
    /// Closed, or its start failed: no longer in its owner's table, the name is free.
    Closed,
}

/// The one op a running sandbox has at a time; commands and other ops wait for it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Op {
    Save,
    Fork,
    Snapshot,
    Suspend,
    Close,
}

pub(crate) struct SlotState {
    pub(crate) phase: Phase,
    pub(crate) op: Option<Op>,
}

/// One sandbox of an owner, from its open to its end or close.
pub(crate) struct Slot {
    owner: Arc<str>,
    name: String,
    prefix: Arc<str>,
    state: Mutex<SlotState>,
    changed: Condvar,
    ring: Arc<Ring>,
    jobs: Mutex<Jobs>,
    /// The last call or command end; the idle sweep counts from it.
    last_use: Mutex<Instant>,
    /// Open `SandboxStream`s; the idle sweep passes over the sandbox while there is one.
    streams: AtomicUsize,
    /// The parent of a sandbox a fork made, for its sidecar.
    forked_from: OnceLock<String>,
    /// The data disk the machine runs on; every use reads it here, never rebuilds it. A restart
    /// of the slot (a wake) records its own.
    disk: Mutex<Option<PathBuf>>,
}

/// The commands running in a sandbox, from admission to their end (SB5).
#[derive(Default)]
struct Jobs {
    next: u64,
    running: HashMap<u64, Arc<Job>>,
}

impl Slot {
    /// A new sandbox, `Starting`.
    pub(crate) fn new(owner: &str, name: &str, prefix: &str) -> Arc<Slot> {
        Arc::new(Slot {
            owner: owner.into(),
            name: name.into(),
            prefix: prefix.into(),
            state: Mutex::new(SlotState {
                phase: Phase::Starting,
                op: None,
            }),
            changed: Condvar::new(),
            ring: Arc::new(Ring::default()),
            jobs: Mutex::new(Jobs::default()),
            last_use: Mutex::new(Instant::now()),
            streams: AtomicUsize::new(0),
            forked_from: OnceLock::new(),
            disk: Mutex::new(None),
        })
    }

    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    pub(crate) fn forked_from(&self) -> Option<&str> {
        self.forked_from.get().map(String::as_str)
    }

    /// The data disk the machine runs on, once the start made it.
    pub(crate) fn disk(&self) -> Option<PathBuf> {
        lock(&self.disk).clone()
    }

    /// Records the disk of this start; it replaces the one of an earlier start.
    pub(crate) fn set_disk(&self, file: &Path) {
        *lock(&self.disk) = Some(file.to_path_buf());
    }

    /// Takes the recorded disk away: the one to remove once its machine has ended.
    pub(crate) fn take_disk(&self) -> Option<PathBuf> {
        lock(&self.disk).take()
    }

    /// Records the parent once; a later call keeps the first.
    pub(crate) fn set_forked_from(&self, parent: &str) {
        let _ = self.forked_from.set(parent.to_string());
    }

    pub(crate) fn lock(&self) -> MutexGuard<'_, SlotState> {
        lock(&self.state)
    }

    /// The state once no start and no op holds it.
    pub(crate) fn ready(&self) -> MutexGuard<'_, SlotState> {
        let mut state = self.lock();
        while matches!(state.phase, Phase::Starting) || state.op.is_some() {
            state = self
                .changed
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
        state
    }

    /// The state once no op holds it; a start may still run.
    pub(crate) fn after_op(&self) -> MutexGuard<'_, SlotState> {
        let mut state = self.lock();
        while state.op.is_some() {
            state = self
                .changed
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
        state
    }

    /// Wakes the calls that wait for the phase or the op.
    pub(crate) fn notify(&self) {
        self.changed.notify_all();
    }

    /// The machine's `out` (into the console ring) and `log` (into `tracing`).
    pub(crate) fn writers(&self) -> (Box<dyn Write + Send>, Box<dyn Write + Send>) {
        (
            Box::new(RingWriter(self.ring.clone())),
            Box::new(LogLines::new(&self.owner, &self.name)),
        )
    }

    /// The console's last line.
    pub(crate) fn console_end(&self) -> String {
        last_line(&self.ring.text()).to_string()
    }

    /// A new command of the running machine in the table, unless `max` run already; under the
    /// state lock, as an op begins. None while an op holds it or it does not run: look it up again.
    pub(crate) fn admit(self: &Arc<Self>, max: usize) -> Result<Option<Arc<Job>>, Error> {
        let state = self.lock();
        let Phase::Running(machine) = &state.phase else {
            return Ok(None);
        };
        if state.op.is_some() {
            return Ok(None);
        }
        let mut jobs = lock(&self.jobs);
        if jobs.running.len() >= max {
            return Err(Error::LimitReached(Limit::RunningPerSandbox));
        }
        jobs.next = jobs.next.wrapping_add(1);
        let slot = Arc::downgrade(self);
        let job = Job::new(jobs.next, machine.clone(), slot, self.prefix.clone());
        let job = Arc::new(job);
        jobs.running.insert(job.id(), job.clone());
        Ok(Some(job))
    }

    /// Out of the table; the command's end is a use.
    pub(crate) fn dismiss(&self, id: u64) {
        let gone = lock(&self.jobs).running.remove(&id);
        if gone.is_some() {
            self.touch();
        }
    }

    /// The commands in the table now.
    pub(crate) fn jobs(&self) -> Vec<Arc<Job>> {
        lock(&self.jobs).running.values().cloned().collect()
    }

    /// A call used the sandbox now.
    pub(crate) fn touch(&self) {
        *lock(&self.last_use) = Instant::now();
    }

    /// A new stream of the running machine, counted under the state lock as `admit` counts a
    /// command. None while an op holds it or it does not run: look it up again.
    pub(crate) fn open_stream(&self) -> Option<Machine> {
        let state = self.lock();
        let Phase::Running(machine) = &state.phase else {
            return None;
        };
        if state.op.is_some() {
            return None;
        }
        self.streams.fetch_add(1, Ordering::SeqCst);
        Some(machine.clone())
    }

    /// A stream's end is a use.
    pub(crate) fn close_stream(&self) {
        self.streams.fetch_sub(1, Ordering::SeqCst);
        self.touch();
    }

    /// Unused for `idle` or longer at `now`, with no command in its table and no open stream.
    pub(crate) fn idle_at(&self, now: Instant, idle: Duration) -> bool {
        let last = *lock(&self.last_use);
        now.saturating_duration_since(last) >= idle
            && lock(&self.jobs).running.is_empty()
            && self.streams.load(Ordering::SeqCst) == 0
    }
}

/// An owner's ended sandboxes: the reason of each, at most `ENDED_MAX`, the oldest forgotten first.
#[derive(Default)]
pub(crate) struct EndedTable {
    order: VecDeque<String>,
    reasons: HashMap<String, String>,
}

impl EndedTable {
    pub(crate) fn insert(&mut self, name: String, reason: String) {
        if self.reasons.insert(name.clone(), reason).is_none() {
            self.order.push_back(name);
        }
        while self.order.len() > ENDED_MAX {
            if let Some(oldest) = self.order.pop_front() {
                self.reasons.remove(&oldest);
            }
        }
    }

    pub(crate) fn get(&self, name: &str) -> Option<&str> {
        self.reasons.get(name).map(String::as_str)
    }

    pub(crate) fn remove(&mut self, name: &str) -> Option<String> {
        let reason = self.reasons.remove(name)?;
        self.order.retain(|n| n != name);
        Some(reason)
    }

    pub(crate) fn names(&self) -> impl Iterator<Item = &str> {
        self.order.iter().map(String::as_str)
    }
}

/// The last `OUT_RING_BYTES` of a machine's console.
#[derive(Default)]
pub(crate) struct Ring(Mutex<VecDeque<u8>>);

impl Ring {
    fn push(&self, bytes: &[u8]) {
        let mut ring = lock(&self.0);
        let keep = bytes.len().min(OUT_RING_BYTES);
        ring.extend(bytes.iter().skip(bytes.len() - keep));
        let over = ring.len().saturating_sub(OUT_RING_BYTES);
        ring.drain(..over);
    }

    pub(crate) fn text(&self) -> String {
        let ring = lock(&self.0);
        let (a, b) = ring.as_slices();
        String::from_utf8_lossy(&[a, b].concat()).into_owned()
    }
}

pub(crate) struct RingWriter(pub(crate) Arc<Ring>);

impl Write for RingWriter {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.push(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// The machine's log, a `tracing` event per line with the owner and sandbox fields.
pub(crate) struct LogLines {
    owner: Arc<str>,
    sandbox: Arc<str>,
    partial: Vec<u8>,
}

impl LogLines {
    pub(crate) fn new(owner: &str, sandbox: &str) -> LogLines {
        LogLines {
            owner: owner.into(),
            sandbox: sandbox.into(),
            partial: Vec::new(),
        }
    }

    fn emit(&self, line: &[u8]) {
        let line = String::from_utf8_lossy(line);
        tracing::info!(owner = %self.owner, sandbox = %self.sandbox, "{line}");
    }
}

impl Write for LogLines {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let mut partial = std::mem::take(&mut self.partial);
        split_lines(&mut partial, bytes, |line| self.emit(line));
        self.partial = partial;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Drop for LogLines {
    fn drop(&mut self) {
        if !self.partial.is_empty() {
            self.emit(&self.partial);
        }
    }
}

/// Appends `bytes` to `partial` and hands every whole line (and an over-long rest, in parts) to `emit`.
pub(crate) fn split_lines(partial: &mut Vec<u8>, bytes: &[u8], mut emit: impl FnMut(&[u8])) {
    partial.extend_from_slice(bytes);
    while let Some(at) = partial.iter().position(|&b| b == b'\n') {
        let line: Vec<u8> = partial.drain(..=at).collect();
        emit(line.strip_suffix(b"\n").unwrap_or(&line));
    }
    if partial.len() > LOG_LINE_BYTES {
        emit(&std::mem::take(partial));
    }
}

pub(crate) fn last_line(text: &str) -> &str {
    text.trim_end().lines().next_back().unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_oldest_ended_name_is_forgotten_first() {
        let mut ended = EndedTable::default();
        for n in 0..65 {
            ended.insert(format!("s{n}"), format!("exit {n}: off"));
        }
        assert_eq!(ended.get("s0"), None);
        assert_eq!(ended.get("s1"), Some("exit 1: off"));
        assert_eq!(ended.get("s64"), Some("exit 64: off"));
        assert_eq!(ended.names().count(), ENDED_MAX);
        assert_eq!(ended.remove("s1").as_deref(), Some("exit 1: off"));
        assert_eq!(ended.names().count(), ENDED_MAX - 1);
    }

    #[test]
    fn the_ring_keeps_the_last_64_kib() {
        let ring = Ring::default();
        ring.push(b"gone");
        ring.push(&vec![b'x'; OUT_RING_BYTES - 1]);
        ring.push(b"end");
        let text = ring.text();
        assert_eq!(text.len(), OUT_RING_BYTES);
        assert!(text.starts_with('x') && text.ends_with("xxend"));
        ring.push(&vec![b'y'; 2 * OUT_RING_BYTES]);
        assert_eq!(ring.text(), "y".repeat(OUT_RING_BYTES));
    }
}
