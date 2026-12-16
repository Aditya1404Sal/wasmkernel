// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A running command: its job (the stops, the end, the group kill on a job thread), its
//! kill-on-drop guard, and the handles that hold it (§6.4, §6.7).

use std::fmt;
use std::io::{self, Read};
use std::mem;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError, Weak};
use std::task::{Context, Poll, Wake, Waker, ready};
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel::{End, Machine, Process, SessionError, StreamReader};

use crate::Owner;
use crate::command::{
    Drive, Exit, Keep, LostWait, Output, Started, Stream, block_on, exit_here, kill_now, poll_exit,
};
use crate::error::Error;
use crate::keeper::TimerKey;
use crate::slot::Slot;

/// How long a killed command has for its end before its session is hung up.
const END_WAIT: Duration = Duration::from_secs(2);
/// How long a hung-up session gets to end before its job thread lets it go.
const HANGUP_WAIT: Duration = Duration::from_secs(2);

/// Why a command was stopped before its own end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stop {
    TimedOut,
    Interrupted,
}

/// What a stop found.
enum Reached {
    /// It had ended, or every handle had gone.
    Gone,
    /// It runs; the pid whose group to kill, unless it is still spawning or its kill has started,
    /// and the driver's waker to wake once the kill has started.
    Live(Option<u32>, Option<Waker>),
}

/// A command in its sandbox's job table, from admission to its end (SB5).
pub(crate) struct Job {
    id: u64,
    pub(crate) machine: Machine,
    slot: Weak<Slot>,
    pub(crate) prefix: Arc<str>,
    progress: Mutex<Progress>,
    /// Tells a thread that waits for the session's end that it came.
    ended: Condvar,
    /// The spawned program, shared with the thread that kills it.
    process: OnceLock<Process>,
}

#[derive(Default)]
struct Progress {
    /// Known once the spawn returned.
    pid: Option<u32>,
    /// The session's end, once it came.
    end: Option<Result<End, SessionError>>,
    /// Every handle that could see it went away.
    abandoned: bool,
    /// The first stop wins.
    stop: Option<Stop>,
    /// Its group kill has been started.
    killing: bool,
    /// The driver's, woken by the end and by a stop.
    waker: Option<Waker>,
}

impl Progress {
    /// The pid to kill now, once: unless the command ended, is still spawning, or is being killed.
    fn claim(&mut self) -> Option<u32> {
        if self.end.is_some() || self.killing {
            return None;
        }
        let pid = self.pid?;
        self.killing = true;
        Some(pid)
    }
}

impl Job {
    pub(crate) fn new(id: u64, machine: Machine, slot: Weak<Slot>, prefix: Arc<str>) -> Job {
        Job {
            id,
            machine,
            slot,
            prefix,
            progress: Mutex::new(Progress::default()),
            ended: Condvar::new(),
            process: OnceLock::new(),
        }
    }

    pub(crate) fn id(&self) -> u64 {
        self.id
    }

    fn progress(&self) -> MutexGuard<'_, Progress> {
        self.progress.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Takes the spawned program and watches its end from now on. The pid to kill now, when a
    /// stop or an abandon came during the spawn (part 1's `Begin::Kill`).
    pub(crate) fn begin(self: &Arc<Self>, mut process: Process) -> Option<u32> {
        let pid = process.pid();
        let watch = Waker::from(Arc::new(EndWatch(Arc::downgrade(self))));
        let polled = process.poll_wait(&mut Context::from_waker(&watch));
        let _ = self.process.set(process);
        match polled {
            Poll::Ready(end) => self.set_end(end),
            // The end may have come before the program was in the cell.
            Poll::Pending => self.look(),
        }
        let mut p = self.progress();
        p.pid = Some(pid);
        if p.stop.is_some() || p.abandoned {
            p.claim()
        } else {
            None
        }
    }

    /// Records the session's end if it came.
    fn look(&self) {
        if let Some(end) = self.process.get().and_then(Process::try_wait) {
            self.set_end(end);
        }
    }

    fn set_end(&self, end: Result<End, SessionError>) {
        let waker = {
            let mut p = self.progress();
            if p.end.is_some() {
                return;
            }
            p.end = Some(end);
            p.waker.take()
        };
        self.ended.notify_all();
        self.dismiss();
        if let Some(waker) = waker {
            waker.wake();
        }
    }

    /// Out of its sandbox's job table.
    pub(crate) fn dismiss(&self) {
        if let Some(slot) = self.slot.upgrade() {
            slot.dismiss(self.id);
        }
    }

    /// The session's end once it came; until then the driver is woken by the end or a stop.
    pub(crate) fn poll_end(&self, cx: &Context<'_>) -> Poll<Result<End, SessionError>> {
        let mut p = self.progress();
        if let Some(end) = &p.end {
            return Poll::Ready(end.clone());
        }
        if !p.waker.as_ref().is_some_and(|w| w.will_wake(cx.waker())) {
            p.waker = Some(cx.waker().clone());
        }
        Poll::Pending
    }

    /// Marks the first stop; the caller wakes the driver.
    fn stop(&self, why: Stop) -> Reached {
        let mut p = self.progress();
        if p.end.is_some() || p.abandoned {
            return Reached::Gone;
        }
        p.stop.get_or_insert(why);
        let kill = p.claim();
        Reached::Live(kill, p.waker.take())
    }

    pub(crate) fn stopped(&self) -> Option<Stop> {
        self.progress().stop
    }

    /// Every handle went: the pid to kill, if the command runs.
    fn abandon(&self) -> Option<u32> {
        let mut p = self.progress();
        p.abandoned = true;
        p.claim()
    }

    /// The pid to kill now, unless its kill has started or it ended.
    pub(crate) fn claim_kill(&self) -> Option<u32> {
        self.progress().claim()
    }

    /// Waits up to `d` for the session's end; true once it came.
    fn wait_end(&self, d: Duration) -> bool {
        let deadline = Instant::now() + d;
        let mut p = self.progress();
        while p.end.is_none() {
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return false;
            }
            p = self
                .ended
                .wait_timeout(p, left)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
        true
    }

    /// The spawn gave it a process, whose session's end takes it out of the table.
    fn spawned(&self) -> bool {
        self.process.get().is_some()
    }

    /// Hangs the session up: it ends `End::Closed`.
    pub(crate) fn hang_up(&self) {
        if let Some(process) = self.process.get() {
            process.close();
        }
    }
}

/// Records a job's end when its session's end comes; the one hook on that end.
struct EndWatch(Weak<Job>);

impl Wake for EndWatch {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        if let Some(job) = self.0.upgrade() {
            job.look();
        }
    }
}

/// Kills the group of `pid`, then waits for the end; none within `END_WAIT` hangs the session up.
fn end_group(job: &Job, pid: u32) {
    kill_now(&job.machine, pid, &job.prefix);
    if !job.wait_end(END_WAIT) {
        job.hang_up();
        job.wait_end(HANGUP_WAIT);
    }
}

/// `end_group` on a `wks-job` thread; never waits. With no thread the session is hung up, so
/// it still ends and leaves the job table.
pub(crate) fn end_later(job: Arc<Job>, pid: u32) {
    let killed = job.clone();
    if let Err(e) = spawn_kill(move || end_group(&killed, pid)) {
        tracing::warn!(
            pid,
            "{}: no thread for a group kill: {e}; hung up",
            job.prefix
        );
        job.hang_up();
    }
}

fn spawn_kill(kill: impl FnOnce() + Send + 'static) -> io::Result<()> {
    #[cfg(test)]
    if crate::testing::NO_KILL_THREAD.load(std::sync::atomic::Ordering::SeqCst) {
        return Err(io::Error::other("refused by a test"));
    }
    thread::Builder::new()
        .name("wks-job".into())
        .spawn(kill)
        .map(drop)
}

/// Stops `job` as `why` and starts its group kill (§6.7), then wakes the driver, whose waker
/// may panic; false once it had ended.
pub(crate) fn stop(job: &Arc<Job>, why: Stop) -> bool {
    let Reached::Live(kill, waker) = job.stop(why) else {
        return false;
    };
    if let Some(pid) = kill {
        end_later(job.clone(), pid);
    }
    if let Some(waker) = waker {
        waker.wake();
    }
    true
}

/// Held by every handle that can see a command (SB5). The last one's drop kills its group unless
/// it has ended; it also keeps the owner and the keeper alive.
pub(crate) struct EndGuard {
    owner: Owner,
    job: Arc<Job>,
    timer: Option<TimerKey>,
}

impl EndGuard {
    pub(crate) fn new(owner: Owner, job: Arc<Job>, timer: Option<TimerKey>) -> EndGuard {
        EndGuard { owner, job, timer }
    }
}

impl Drop for EndGuard {
    fn drop(&mut self) {
        if let Some(key) = self.timer {
            self.owner.inner.keeper.cancel(key);
        }
        if let Some(pid) = self.job.abandon() {
            end_later(self.job.clone(), pid);
        }
        // A command leaves the table at its end (the kill's or the hang-up's); a failed spawn now.
        if !self.job.spawned() {
            self.job.dismiss();
        }
    }
}

/// One command; dropping every handle that can see it kills its process group. Until its end,
/// also after that drop, it holds a running place and keeps `save` and `fork` `Busy`.
pub struct Running {
    owner: Owner,
    job: Arc<Job>,
    pid: u32,
    /// Ours until `take_guard`.
    guard: Option<Arc<EndGuard>>,
    /// Hands the guard to a stream after `take_guard`, while someone holds it.
    weak: Weak<EndGuard>,
    io: Drive,
    keep: Keep,
    lost: Option<LostWait>,
    exit: Option<Result<Exit, Error>>,
}

impl fmt::Debug for Running {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Running")
            .field("pid", &self.pid)
            .field("exit", &self.exit)
            .finish_non_exhaustive()
    }
}

impl Running {
    pub(crate) fn new(owner: Owner, started: Started, cap: usize) -> Running {
        let Started {
            job,
            guard,
            pid,
            io,
        } = started;
        let guard = Arc::new(guard);
        Running {
            owner,
            job,
            pid,
            weak: Arc::downgrade(&guard),
            guard: Some(guard),
            io,
            keep: Keep::new((cap, cap)),
            lost: None,
            exit: None,
        }
    }

    /// The command's pid in the guest; its process group's id too.
    pub fn pid(&self) -> u32 {
        self.pid
    }

    fn guard(&self) -> Option<Arc<EndGuard>> {
        self.guard.clone().or_else(|| self.weak.upgrade())
    }

    /// The command's stdout, once. Dropped, the rest of the stream is discarded.
    pub fn take_stdout(&mut self) -> Option<OutputStream> {
        let reader = self.io.out.take()?;
        Some(OutputStream {
            reader,
            _guard: self.guard(),
        })
    }

    /// The command's stderr, once. Dropped, the rest of the stream is discarded.
    pub fn take_stderr(&mut self) -> Option<OutputStream> {
        let reader = self.io.err.take()?;
        Some(OutputStream {
            reader,
            _guard: self.guard(),
        })
    }

    /// Blocks: writes stdin, reads the untaken streams into `on_output`, waits for the end.
    pub fn drive(&mut self, mut on_output: impl FnMut(Stream, &[u8])) -> Result<Exit, Error> {
        if let Some(exit) = &self.exit {
            return exit.clone();
        }
        let end = block_on(|cx| self.io.poll_end(cx, &self.job, &mut on_output));
        let exit = exit_here(&self.job, &end);
        self.exit = Some(exit.clone());
        exit
    }

    /// Blocks: as `drive`, with the untaken streams discarded.
    pub fn wait(mut self) -> Result<Exit, Error> {
        self.io.discard();
        self.drive(|_, _| {})
    }

    /// For async embedders: writes stdin and waits for the end without a thread. The untaken
    /// streams are discarded, as `wait`.
    pub fn poll_wait(&mut self, cx: &mut Context<'_>) -> Poll<Result<Exit, Error>> {
        if let Some(exit) = &self.exit {
            return Poll::Ready(exit.clone());
        }
        self.io.discard();
        let end = ready!(self.io.poll_end(cx, &self.job, &mut |_, _| {}));
        self.poll_settle(cx, &end)
    }

    /// The same, collecting the untaken streams under the output cap; their bytes come once.
    pub fn poll_output(&mut self, cx: &mut Context<'_>) -> Poll<Result<Output, Error>> {
        let exit = match &self.exit {
            Some(exit) => exit.clone(),
            None => {
                let keep = &mut self.keep;
                let end = ready!(self.io.poll_end(cx, &self.job, &mut |which, bytes| {
                    keep.take(which, bytes)
                }));
                ready!(self.poll_settle(cx, &end))
            }
        };
        Poll::Ready(exit.map(|exit| Output {
            exit,
            truncated: self.keep.truncated,
            stdout: mem::take(&mut self.keep.out),
            stderr: mem::take(&mut self.keep.err),
        }))
    }

    fn poll_settle(
        &mut self,
        cx: &mut Context<'_>,
        end: &Result<End, SessionError>,
    ) -> Poll<Result<Exit, Error>> {
        let keeper = &self.owner.inner.keeper;
        let exit = ready!(poll_exit(&self.job, end, &mut self.lost, cx, keeper));
        self.exit = Some(exit.clone());
        Poll::Ready(exit)
    }

    /// Kills the group now; the end answers `Interrupted`. Does not block.
    pub fn kill(&self) {
        stop(&self.job, Stop::Interrupted);
    }

    /// Hands the kill-on-drop guard to the caller, so a background driver does not keep the
    /// command alive. Streams taken later hold it too.
    pub fn take_guard(&mut self) -> Guard {
        Guard {
            _inner: self.guard.take().or_else(|| self.weak.upgrade()),
        }
    }
}

/// One output stream of a running command. Dropped, the rest of the stream is discarded.
pub struct OutputStream {
    reader: StreamReader,
    _guard: Option<Arc<EndGuard>>,
}

impl fmt::Debug for OutputStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OutputStream").finish_non_exhaustive()
    }
}

impl Read for OutputStream {
    /// Blocks until bytes or the end come; `Ok(0)` at the end.
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.reader.read(buf)
    }
}

impl OutputStream {
    /// `read` without a thread: `cx` is woken when bytes or the end come. One poller.
    pub fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<io::Result<usize>> {
        self.reader.poll_read(cx, buf)
    }
}

/// A command's kill-on-drop guard (`Running::take_guard`): while it or a stream lives, the
/// command runs on.
pub struct Guard {
    _inner: Option<Arc<EndGuard>>,
}

impl fmt::Debug for Guard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Guard").finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::task::{Context, Wake, Waker};
    use std::thread;
    use std::time::{Duration, Instant};

    use crate::testing::{self, NO_KILL_THREAD};
    use crate::{Cmd, Error, Limits, Sandboxes};

    /// Upper bounds: `d` in release, 3 x `d` in debug.
    fn slack(d: Duration) -> Duration {
        if cfg!(debug_assertions) { d * 3 } else { d }
    }

    /// A dropped command whose kill finds no thread is hung up, so it leaves the job table.
    #[test]
    fn a_dropped_command_with_no_kill_thread_still_ends() {
        let Some(mut cfg) = testing::config() else {
            return;
        };
        let _serial = testing::serial();
        let dir = std::env::temp_dir().join(format!("wks-nokill-{}", std::process::id()));
        cfg.save_dir = Some(dir.clone());
        let sbs = Sandboxes::new(cfg).unwrap();
        let a = sbs.open("a").unwrap();
        let running = a.spawn("sleep 30", Limits::default()).unwrap();
        NO_KILL_THREAD.store(true, Ordering::SeqCst);
        drop(running);
        NO_KILL_THREAD.store(false, Ordering::SeqCst);
        let end = Instant::now() + slack(Duration::from_secs(5));
        let saved = loop {
            match a.save() {
                Err(Error::Busy(_)) if Instant::now() < end => {
                    thread::sleep(Duration::from_millis(50));
                }
                saved => break saved,
            }
        };
        sbs.shutdown();
        let _ = std::fs::remove_dir_all(&dir);
        assert!(saved.is_ok(), "{saved:?}");
    }

    /// Panics on its first wake on the keeper's thread.
    struct PanicsOnce(AtomicBool);

    impl Wake for PanicsOnce {
        fn wake(self: Arc<Self>) {
            self.wake_by_ref();
        }

        fn wake_by_ref(self: &Arc<Self>) {
            let keeper = thread::current().name() == Some("wks-keeper");
            if keeper && !self.0.swap(true, Ordering::SeqCst) {
                panic!("a waker that panics");
            }
        }
    }

    /// A deadline stop whose driver's waker panics still kills the command's group.
    #[test]
    fn a_deadline_stop_kills_the_group_when_the_waker_panics() {
        let Some(cfg) = testing::config() else { return };
        let _serial = testing::serial();
        let sbs = Sandboxes::new(cfg).unwrap();
        let a = sbs.open("a").unwrap();
        let limit = Limits::time(Duration::from_millis(200));
        let mut running = a.spawn("sleep 30", limit).unwrap();
        let once = Arc::new(PanicsOnce(AtomicBool::new(false)));
        let waker = Waker::from(once.clone());
        assert!(
            running
                .poll_wait(&mut Context::from_waker(&waker))
                .is_pending()
        );
        thread::sleep(Duration::from_secs(3));
        let ps = a.run(Cmd::new("ps -o args").root(), Limits::default());
        let ps = String::from_utf8_lossy(&ps.unwrap().stdout).into_owned();
        drop(running);
        sbs.shutdown();
        assert!(once.0.load(Ordering::SeqCst), "the waker never panicked");
        assert!(
            !ps.contains("sleep 30"),
            "the command runs past its limit:\n{ps}"
        );
    }
}
