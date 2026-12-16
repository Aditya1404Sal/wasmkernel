// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The keeper: one thread per `Sandboxes` that holds the timers (time limits, a poller's wake),
//! settles machines that ended by themselves, hands idle sandboxes to a suspend, and closes owners
//! dropped without `close`. It only wakes wakers and starts job threads (SB3).

use std::any::Any;
use std::collections::BTreeMap;
use std::io;
use std::panic::{self, AssertUnwindSafe};
use std::sync::{Arc, Condvar, Mutex, PoisonError, Weak};
use std::task::Waker;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use wasmkernel::Machine;

use crate::registry::{Inner, OwnerState};
use crate::running::{self, Job, Stop};
use crate::slot::{Slot, lock};

/// How often the keeper looks for machines that ended by themselves (Ruling 12).
const ENDED_SWEEP: Duration = Duration::from_secs(1);

/// How often the keeper looks for idle sandboxes: a quarter of the timeout, 250 ms to 30 s.
pub(crate) fn sweep_interval(idle: Duration) -> Duration {
    (idle / 4).clamp(Duration::from_millis(250), Duration::from_secs(30))
}

/// The keeper of one `Sandboxes`. Its thread holds no strong handle of it, so dropping every
/// handle stops it; so does `shutdown`.
pub(crate) struct Keeper {
    shared: Arc<Shared>,
    thread: Mutex<Option<JoinHandle<()>>>,
}

struct Shared {
    state: Mutex<State>,
    changed: Condvar,
}

#[derive(Default)]
struct State {
    stopped: bool,
    next: u64,
    timers: BTreeMap<(Instant, u64), Due>,
    /// Owners whose last handle went without `close`.
    dropped: Vec<Arc<OwnerState>>,
}

enum Due {
    /// A command's time limit.
    Deadline(Weak<Job>),
    /// A poller to wake.
    Wake(Waker),
}

/// A timer that can be cancelled.
#[derive(Debug, Clone, Copy)]
pub(crate) struct TimerKey(Instant, u64);

impl Keeper {
    pub(crate) fn new() -> Keeper {
        Keeper {
            shared: Arc::new(Shared {
                state: Mutex::new(State::default()),
                changed: Condvar::new(),
            }),
            thread: Mutex::new(None),
        }
    }

    /// Starts the thread `wks-keeper` for the `Sandboxes` behind `inner`; with `idle`, it also
    /// looks for idle sandboxes. `prefix` starts its log lines.
    pub(crate) fn start(
        &self,
        inner: Weak<Inner>,
        idle: Option<Duration>,
        prefix: String,
    ) -> io::Result<()> {
        let shared = self.shared.clone();
        let handle = thread::Builder::new()
            .name("wks-keeper".into())
            .spawn(move || run(&inner, &shared, idle, &prefix))?;
        *lock(&self.thread) = Some(handle);
        Ok(())
    }

    /// Adds a timer; Err gives `due` back once the keeper has stopped.
    fn add(&self, at: Instant, due: Due) -> Result<TimerKey, Due> {
        let mut state = lock(&self.shared.state);
        if state.stopped {
            return Err(due);
        }
        state.next = state.next.wrapping_add(1);
        let key = (at, state.next);
        let first = state.timers.keys().next().is_none_or(|k| *k > key);
        state.timers.insert(key, due);
        drop(state);
        if first {
            self.shared.changed.notify_all();
        }
        Ok(TimerKey(key.0, key.1))
    }

    /// At `at` the keeper stops `job` as `TimedOut` (§6.7).
    pub(crate) fn deadline(&self, at: Instant, job: &Arc<Job>) -> Option<TimerKey> {
        self.add(at, Due::Deadline(Arc::downgrade(job))).ok()
    }

    /// Wakes `waker` at `at`; at once when the keeper has stopped.
    pub(crate) fn wake_at(&self, at: Instant, waker: Waker) {
        if let Err(Due::Wake(waker)) = self.add(at, Due::Wake(waker)) {
            waker.wake();
        }
    }

    pub(crate) fn cancel(&self, key: TimerKey) {
        let gone = lock(&self.shared.state).timers.remove(&(key.0, key.1));
        drop(gone);
    }

    /// The handle every `Owner` of `owner` shares: the last one's drop has the keeper close it.
    pub(crate) fn alive(&self, owner: Arc<OwnerState>) -> Arc<OwnerAlive> {
        Arc::new(OwnerAlive {
            shared: self.shared.clone(),
            owner,
        })
    }

    /// Stops the thread and waits for it, unless this is it; wakes the pollers it held.
    pub(crate) fn stop(&self) {
        let (timers, dropped) = {
            let mut state = lock(&self.shared.state);
            state.stopped = true;
            (
                std::mem::take(&mut state.timers),
                std::mem::take(&mut state.dropped),
            )
        };
        self.shared.changed.notify_all();
        for due in timers.into_values() {
            if let Due::Wake(waker) = due {
                waker.wake();
            }
        }
        drop(dropped);
        let handle = lock(&self.thread).take();
        if let Some(handle) = handle
            && handle.thread().id() != thread::current().id()
        {
            let _ = handle.join();
        }
    }
}

/// Shared by the handles of an owner made with `Sandboxes::owner`.
pub(crate) struct OwnerAlive {
    shared: Arc<Shared>,
    owner: Arc<OwnerState>,
}

impl Drop for OwnerAlive {
    fn drop(&mut self) {
        {
            let mut state = lock(&self.shared.state);
            if state.stopped {
                return;
            }
            state.dropped.push(self.owner.clone());
        }
        self.shared.changed.notify_all();
    }
}

/// The work that came: due timers, dropped owners, and whether the sweep is due.
struct Work {
    due: Vec<Due>,
    dropped: Vec<Arc<OwnerState>>,
    sweep: bool,
}

/// Waits for the next work; None once the keeper has stopped.
fn next(shared: &Shared, sweep_at: Instant) -> Option<Work> {
    let mut state = lock(&shared.state);
    loop {
        if state.stopped {
            return None;
        }
        let now = Instant::now();
        let first = state.timers.keys().next().map(|k| k.0);
        if first.is_some_and(|at| at <= now) || !state.dropped.is_empty() || now >= sweep_at {
            let later = state.timers.split_off(&(now, u64::MAX));
            let due = std::mem::replace(&mut state.timers, later);
            return Some(Work {
                due: due.into_values().collect(),
                dropped: std::mem::take(&mut state.dropped),
                sweep: now >= sweep_at,
            });
        }
        let until = first.map_or(sweep_at, |at| at.min(sweep_at));
        state = shared
            .changed
            .wait_timeout(state, until - now)
            .unwrap_or_else(PoisonError::into_inner)
            .0;
    }
}

/// A panic's text.
fn panic_text(p: &(dyn Any + Send)) -> &str {
    match (p.downcast_ref::<&str>(), p.downcast_ref::<String>()) {
        (Some(s), _) => s,
        (_, Some(s)) => s,
        _ => "a panic without text",
    }
}

/// Runs `f`, which calls embedder code (a waker, the `tracing` subscriber): a panic in it is
/// logged, and the keeper goes on.
fn caught(prefix: &str, f: impl FnOnce()) {
    if let Err(p) = panic::catch_unwind(AssertUnwindSafe(f)) {
        let text = panic_text(&*p);
        let log = || tracing::warn!("{prefix}: the keeper caught a panic: {text}");
        let _ = panic::catch_unwind(log);
    }
}

/// The keeper's loop. It never calls a blocking machine method (SB3).
fn run(inner: &Weak<Inner>, shared: &Shared, idle: Option<Duration>, prefix: &str) {
    let start = Instant::now();
    let mut ended_at = start + ENDED_SWEEP;
    let mut idle_at = idle.map(|d| start + sweep_interval(d));
    loop {
        let sweep_at = idle_at.map_or(ended_at, |at| at.min(ended_at));
        let Some(work) = next(shared, sweep_at) else {
            return;
        };
        for due in work.due {
            caught(prefix, || match due {
                Due::Deadline(job) => {
                    if let Some(job) = job.upgrade() {
                        running::stop(&job, Stop::TimedOut);
                    }
                }
                Due::Wake(waker) => waker.wake(),
            });
        }
        if work.dropped.is_empty() && !work.sweep {
            continue;
        }
        let Some(inner) = inner.upgrade() else {
            return;
        };
        for owner in work.dropped {
            caught(prefix, || close_later(&inner, owner));
        }
        if work.sweep {
            let now = Instant::now();
            if now >= ended_at {
                ended_at = now + ENDED_SWEEP;
            }
            let due = idle.filter(|_| idle_at.is_some_and(|at| now >= at));
            if let Some(d) = due {
                idle_at = Some(now + sweep_interval(d));
            }
            caught(prefix, || sweep(&inner, now, due));
        }
    }
}

/// Closes an owner whose last handle went without `close`, on a `wks-job` thread.
fn close_later(inner: &Arc<Inner>, owner: Arc<OwnerState>) {
    let prefix = inner.config.log_prefix.clone();
    let closing = inner.clone();
    let spawned = thread::Builder::new()
        .name("wks-job".into())
        .spawn(move || closing.close_owner(&owner));
    match spawned {
        Ok(handle) => {
            let mut threads = lock(&inner.closing);
            threads.retain(|t| !t.is_finished());
            threads.push(handle);
        }
        Err(e) => tracing::warn!("{prefix}: no thread to close a dropped owner: {e}"),
    }
}

/// The keeper's periodic pass: a machine that ended by itself gives its slot back (Ruling 12);
/// with `idle`, each sandbox unused that long is claimed with op `Suspend` for a job thread.
pub(crate) fn sweep(inner: &Arc<Inner>, now: Instant, idle: Option<Duration>) {
    inner.settle_ended();
    let Some(idle) = idle else {
        return;
    };
    for (owner, slot, machine) in inner.claim_idle(now, idle) {
        suspend_later(inner, owner, slot, machine);
    }
}

/// The claimed suspend on a `wks-job` thread; without one the op is given back.
fn suspend_later(inner: &Arc<Inner>, owner: Arc<OwnerState>, slot: Arc<Slot>, machine: Machine) {
    let job = inner.clone();
    let claimed = slot.clone();
    let spawned = thread::Builder::new()
        .name("wks-job".into())
        .spawn(move || job.suspend(&owner, &claimed, machine));
    if let Err(e) = spawned {
        inner.unclaim(&slot);
        tracing::warn!(
            "{}: no thread to suspend {}: {e}",
            inner.config.log_prefix,
            slot.name()
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::task::Wake;

    struct Count(AtomicUsize);

    impl Wake for Count {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::SeqCst);
        }
    }

    fn woken(count: &Arc<Count>) -> usize {
        count.0.load(Ordering::SeqCst)
    }

    #[test]
    fn wakes_come_at_their_time_and_stop_wakes_the_rest() {
        let keeper = Keeper::new();
        keeper.start(Weak::new(), None, "test".into()).unwrap();
        let (soon, late) = (
            Arc::new(Count(AtomicUsize::new(0))),
            Arc::new(Count(AtomicUsize::new(0))),
        );
        let now = Instant::now();
        keeper.wake_at(now + Duration::from_secs(60), Waker::from(late.clone()));
        keeper.wake_at(now + Duration::from_millis(50), Waker::from(soon.clone()));
        thread::sleep(Duration::from_millis(20));
        assert_eq!((woken(&soon), woken(&late)), (0, 0));
        let end = Instant::now() + Duration::from_secs(5);
        while woken(&soon) == 0 && Instant::now() < end {
            thread::sleep(Duration::from_millis(5));
        }
        assert!(now.elapsed() >= Duration::from_millis(50));
        assert_eq!((woken(&soon), woken(&late)), (1, 0));
        keeper.stop();
        assert_eq!(woken(&late), 1, "stop wakes the pollers it held");
        keeper.wake_at(now + Duration::from_secs(60), Waker::from(late.clone()));
        assert_eq!(woken(&late), 2, "a stopped keeper wakes at once");
    }

    struct Panics;

    impl Wake for Panics {
        fn wake(self: Arc<Self>) {
            panic!("an embedder's waker");
        }
    }

    #[test]
    fn a_panic_in_a_waker_does_not_end_the_keeper() {
        let keeper = Keeper::new();
        keeper.start(Weak::new(), None, "test".into()).unwrap();
        let later = Arc::new(Count(AtomicUsize::new(0)));
        let now = Instant::now();
        keeper.wake_at(now, Waker::from(Arc::new(Panics)));
        keeper.wake_at(now + Duration::from_millis(50), Waker::from(later.clone()));
        let end = now + Duration::from_secs(5);
        while woken(&later) == 0 && Instant::now() < end {
            thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(woken(&later), 1, "the keeper ended at the panic");
        keeper.stop();
    }

    #[test]
    fn the_sweep_interval_is_clamped() {
        let secs = Duration::from_secs;
        assert_eq!(sweep_interval(secs(2)), Duration::from_millis(500));
        assert_eq!(sweep_interval(secs(1)), Duration::from_millis(250));
        assert_eq!(
            sweep_interval(Duration::from_millis(10)),
            Duration::from_millis(250)
        );
        assert_eq!(sweep_interval(secs(60)), secs(15));
        assert_eq!(sweep_interval(secs(1800)), secs(30));
    }

    #[test]
    fn a_cancelled_timer_never_fires() {
        let keeper = Keeper::new();
        let Ok(key) = keeper.add(Instant::now(), Due::Deadline(Weak::new())) else {
            panic!("the keeper has not stopped");
        };
        keeper.cancel(key);
        assert!(lock(&keeper.shared.state).timers.is_empty());
    }
}
