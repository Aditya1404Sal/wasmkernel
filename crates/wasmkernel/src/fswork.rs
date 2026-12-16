// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The threads behind the 9p server: a mount's workers (`Pool`), the sink that brings their
//! results back to the channel loop (`Results`) and the thread that lets go of files and backends
//! (`Closer`).

use std::collections::VecDeque;
use std::mem;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use crate::cpu::panic_text;
use crate::disk::Log;
use crate::netloop::lock;
use crate::p9::{Done, Job, Release};
use crate::stream::WakeFn;

/// Workers of one mount (Node's host folder work runs four at a time too).
const MAX_WORKERS: usize = 4;

/// The workers' results for the channel loop; it holds at most the jobs handed out.
pub(crate) struct Results {
    state: Mutex<ResultsState>,
    wake: WakeFn,
}

struct ResultsState {
    done: VecDeque<Done>,
    closed: bool,
}

impl Results {
    pub(crate) fn new(wake: WakeFn) -> Arc<Results> {
        Arc::new(Results {
            state: Mutex::new(ResultsState {
                done: VecDeque::new(),
                closed: false,
            }),
            wake,
        })
    }

    /// Queues `d`; the first of a batch wakes the loop. After `close`, `d` is dropped here.
    pub(crate) fn push(&self, d: Done) {
        let mut s = lock(&self.state);
        if s.closed {
            drop(s);
            drop(d);
            return;
        }
        s.done.push_back(d);
        let first = s.done.len() == 1;
        drop(s);
        if first {
            (self.wake)();
        }
    }

    pub(crate) fn take(&self) -> Vec<Done> {
        lock(&self.state).done.drain(..).collect()
    }

    /// Later pushes are dropped on their worker; what is queued stays for `take`.
    pub(crate) fn close(&self) {
        lock(&self.state).closed = true;
    }
}

/// A mount's workers: at most four, started when a job finds none idle, alive until `close`. Its
/// queue holds at most what the mount's sessions hand out.
pub(crate) struct Pool {
    name: String,
    shared: Arc<PoolShared>,
    /// Every worker fails to start.
    #[cfg(test)]
    no_threads: bool,
}

struct PoolShared {
    state: Mutex<PoolState>,
    cv: Condvar,
    busy: Arc<AtomicUsize>,
    results: Arc<Results>,
}

struct PoolState {
    jobs: VecDeque<Job>,
    idle: usize,
    workers: usize,
    closed: bool,
}

impl Pool {
    pub(crate) fn new(name: &str, results: Arc<Results>) -> Pool {
        Pool {
            name: name.to_string(),
            shared: Arc::new(PoolShared {
                state: Mutex::new(PoolState {
                    jobs: VecDeque::new(),
                    idle: 0,
                    workers: 0,
                    closed: false,
                }),
                cv: Condvar::new(),
                busy: Arc::new(AtomicUsize::new(0)),
                results,
            }),
            #[cfg(test)]
            no_threads: false,
        }
    }

    /// Queues `job`; a worker starts when none is idle for it and fewer than four run.
    pub(crate) fn push(&self, job: Job) {
        let spawn = {
            let mut s = lock(&self.shared.state);
            s.jobs.push_back(job);
            let spawn = s.jobs.len() > s.idle && s.workers < MAX_WORKERS;
            if spawn {
                s.workers += 1;
            }
            spawn
        };
        self.shared.cv.notify_one();
        // The job stays queued; the next push tries again.
        if spawn && self.start_worker().is_err() {
            lock(&self.shared.state).workers -= 1;
        }
    }

    fn start_worker(&self) -> std::io::Result<()> {
        #[cfg(test)]
        if self.no_threads {
            return Err(std::io::Error::other("no threads"));
        }
        let shared = self.shared.clone();
        let b = thread::Builder::new().name(self.name.clone());
        b.spawn(move || work(&shared)).map(drop)
    }

    /// Workers alive.
    #[cfg(test)]
    pub(crate) fn workers(&self) -> usize {
        lock(&self.shared.state).workers
    }

    /// Workers inside a job now.
    pub(crate) fn busy(&self) -> Arc<AtomicUsize> {
        self.shared.busy.clone()
    }

    /// Workers drop the queued jobs without running them, then end after their current call.
    /// With no worker alive the queue is returned, for the caller to drop off its thread.
    pub(crate) fn close(self) -> VecDeque<Job> {
        let mut s = lock(&self.shared.state);
        s.closed = true;
        if s.workers == 0 {
            mem::take(&mut s.jobs)
        } else {
            VecDeque::new()
        }
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        lock(&self.shared.state).closed = true;
        self.shared.cv.notify_all();
    }
}

/// A worker: jobs until the pool closes, then the queued ones are dropped here, unrun.
fn work(shared: &PoolShared) {
    loop {
        let job = {
            let mut s = lock(&shared.state);
            loop {
                if s.closed {
                    break None;
                }
                if let Some(j) = s.jobs.pop_front() {
                    break Some(j);
                }
                s.idle += 1;
                s = shared.cv.wait(s).unwrap_or_else(PoisonError::into_inner);
                s.idle -= 1;
            }
        };
        let Some(job) = job else {
            break;
        };
        shared.busy.fetch_add(1, SeqCst);
        let d = job.run();
        shared.busy.fetch_sub(1, SeqCst);
        shared.results.push(d);
    }
    let left = {
        let mut s = lock(&shared.state);
        s.workers -= 1;
        mem::take(&mut s.jobs)
    };
    drop(left);
}

/// The thread "fs-close": drops what the channel thread lets go and runs a backend's `close`; its
/// queue is bounded by the open files and exports, plus one watch per removed export.
pub(crate) struct Closer {
    shared: Arc<CloserShared>,
}

struct CloserShared {
    state: Mutex<CloserState>,
    cv: Condvar,
    drained: Condvar,
    log: Log,
}

#[derive(Default)]
struct CloserState {
    releases: VecDeque<Release>,
    /// Values the loop let go that are not files or backends (host command handlers).
    junk: VecDeque<Box<dyn Send>>,
    watches: Vec<Watch>,
    sent: u64,
    done: u64,
    stop: bool,
}

struct Watch {
    name: String,
    busy: Arc<AtomicUsize>,
    at: Instant,
}

impl Closer {
    pub(crate) fn new(log: Log) -> Closer {
        let shared = Arc::new(CloserShared {
            state: Mutex::new(CloserState::default()),
            cv: Condvar::new(),
            drained: Condvar::new(),
            log: log.clone(),
        });
        let s = shared.clone();
        let started = thread::Builder::new()
            .name("fs-close".into())
            .spawn(move || close_loop(&s));
        if let Err(e) = started {
            log(&format!("[9p] cannot start the thread fs-close: {e}"));
        }
        Closer { shared }
    }

    /// Drops the files, runs `fs.close()` when `r.close`, then drops the Fs, on "fs-close".
    pub(crate) fn send(&self, r: Release) {
        {
            let mut s = lock(&self.shared.state);
            s.releases.push_back(r);
            s.sent += 1;
        }
        self.shared.cv.notify_one();
    }

    /// Drops `v` on "fs-close"; a panic in its drop is logged.
    pub(crate) fn send_any(&self, v: Box<dyn Send>) {
        {
            let mut s = lock(&self.shared.state);
            s.junk.push_back(v);
            s.sent += 1;
        }
        self.shared.cv.notify_one();
    }

    /// One log line if `busy` is still above 0 after `after`.
    pub(crate) fn watch(&self, name: String, busy: Arc<AtomicUsize>, after: Duration) {
        let Some(at) = Instant::now().checked_add(after) else {
            return;
        };
        lock(&self.shared.state)
            .watches
            .push(Watch { name, busy, at });
        self.shared.cv.notify_one();
    }

    /// Waits until every Release sent so far is done; false after `within`.
    pub(crate) fn drain(&self, within: Duration) -> bool {
        let end = Instant::now().checked_add(within);
        let mut s = lock(&self.shared.state);
        let target = s.sent;
        while s.done < target {
            let left = end.map(|e| e.saturating_duration_since(Instant::now()));
            s = match left {
                Some(left) if left.is_zero() => return false,
                Some(left) => {
                    let (s, _) = self
                        .shared
                        .drained
                        .wait_timeout(s, left)
                        .unwrap_or_else(PoisonError::into_inner);
                    s
                }
                None => self
                    .shared
                    .drained
                    .wait(s)
                    .unwrap_or_else(PoisonError::into_inner),
            };
        }
        true
    }
}

impl Drop for Closer {
    /// The thread ends once what was sent is done and its watches are due.
    fn drop(&mut self) {
        lock(&self.shared.state).stop = true;
        self.shared.cv.notify_all();
    }
}

fn close_loop(shared: &CloserShared) {
    let mut s = lock(&shared.state);
    loop {
        let now = Instant::now();
        let (due, waiting): (Vec<Watch>, Vec<Watch>) = mem::take(&mut s.watches)
            .into_iter()
            .partition(|w| w.at <= now);
        s.watches = waiting;
        let releases = mem::take(&mut s.releases);
        let junk = mem::take(&mut s.junk);
        if due.is_empty() && releases.is_empty() && junk.is_empty() {
            if s.stop && s.watches.is_empty() {
                return;
            }
            s = match s.watches.iter().map(|w| w.at).min() {
                Some(at) => {
                    let wait = at.saturating_duration_since(now);
                    let (s, _) = shared
                        .cv
                        .wait_timeout(s, wait)
                        .unwrap_or_else(PoisonError::into_inner);
                    s
                }
                None => shared.cv.wait(s).unwrap_or_else(PoisonError::into_inner),
            };
            continue;
        }
        drop(s);
        for w in due {
            if w.busy.load(SeqCst) > 0 {
                (shared.log)(&format!(
                    "[9p] {}: a backend call has not returned 2 s after its export ended; left running",
                    w.name
                ));
            }
        }
        let n = (releases.len() + junk.len()) as u64;
        for r in releases {
            let_go(r, &shared.log);
        }
        for v in junk {
            if let Err(p) = catch_unwind(AssertUnwindSafe(move || drop(v))) {
                (shared.log)(&format!("[9p] close: a drop panicked: {}", panic_text(&*p)));
            }
        }
        s = lock(&shared.state);
        s.done += n;
        shared.drained.notify_all();
    }
}

/// One Release: the files, then `close` when asked, then the Fs; a panic in any is logged.
fn let_go(r: Release, log: &Log) {
    let Release { files, fs, close } = r;
    for f in files {
        if let Err(p) = catch_unwind(AssertUnwindSafe(move || drop(f))) {
            log(&format!(
                "[9p] close: a file's drop panicked: {}",
                panic_text(&*p)
            ));
        }
    }
    let Some(fs) = fs else {
        return;
    };
    if close && let Err(p) = catch_unwind(AssertUnwindSafe(|| fs.close())) {
        log(&format!("[9p] close: {}", panic_text(&*p)));
    }
    if let Err(p) = catch_unwind(AssertUnwindSafe(move || drop(fs))) {
        log(&format!(
            "[9p] close: a file system's drop panicked: {}",
            panic_text(&*p)
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::{FileKind, Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags};
    use crate::p9::{Job, Release};
    use crate::vsocktest::kept_log;
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    use std::sync::{Arc, Condvar, Mutex, mpsc};
    use std::thread;
    use std::time::{Duration, Instant};

    /// A gate the test opens; jobs wait at it.
    #[derive(Default)]
    struct Gate {
        open: Mutex<bool>,
        cv: Condvar,
    }

    impl Gate {
        fn wait(&self) {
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

    /// Records the thread its drop runs on.
    struct Dropped(Arc<Mutex<Vec<String>>>, &'static str);

    impl Drop for Dropped {
        fn drop(&mut self) {
            let name = thread::current().name().unwrap_or("").to_string();
            self.0.lock().unwrap().push(format!("{} on {name}", self.1));
        }
    }

    fn until(what: &str, mut done: impl FnMut() -> bool) {
        let end = Instant::now() + Duration::from_secs(5);
        while !done() {
            assert!(Instant::now() < end, "not within 5 s: {what}");
            thread::sleep(Duration::from_millis(1));
        }
    }

    #[test]
    fn a_pool_runs_at_most_four_jobs_at_once_and_starts_workers_when_needed() {
        let wakes = Arc::new(AtomicUsize::new(0));
        let (tx, rx) = mpsc::channel::<()>();
        let tx = Mutex::new(tx);
        let w = wakes.clone();
        let results = Results::new(Arc::new(move || {
            w.fetch_add(1, SeqCst);
            let _ = tx.lock().unwrap().send(());
        }));
        let pool = Pool::new("fs1", results.clone());
        let mut batches = 0;
        let mut taken = 0;
        let mut take = |want: usize| {
            while taken < want {
                rx.recv_timeout(Duration::from_secs(5)).expect("a wake");
                let batch = results.take();
                assert!(!batch.is_empty(), "a wake comes with a batch");
                batches += 1;
                taken += batch.len();
            }
        };
        pool.push(Job::call(|| {}));
        take(1);
        assert_eq!(pool.workers(), 1);
        let gate = Arc::new(Gate::default());
        let running = Arc::new(AtomicUsize::new(0));
        let most = Arc::new(AtomicUsize::new(0));
        for _ in 0..10 {
            let (gate, running, most) = (gate.clone(), running.clone(), most.clone());
            pool.push(Job::call(move || {
                let now = running.fetch_add(1, SeqCst) + 1;
                most.fetch_max(now, SeqCst);
                gate.wait();
                running.fetch_sub(1, SeqCst);
            }));
        }
        let busy = pool.busy();
        until("four busy workers", || busy.load(SeqCst) == 4);
        thread::sleep(Duration::from_millis(30));
        assert_eq!((running.load(SeqCst), pool.workers()), (4, 4));
        gate.open();
        take(11);
        assert_eq!(taken, 11, "every Done reaches Results");
        assert_eq!(most.load(SeqCst), 4, "at most four at once");
        assert_eq!(wakes.load(SeqCst), batches, "one wake per batch taken");
        pool.close();
    }

    #[test]
    fn a_closed_pool_drops_queued_jobs_and_logs_a_stuck_worker() {
        let (log, lines) = kept_log();
        let closer = Closer::new(log);
        let results = Results::new(Arc::new(|| {}));
        let pool = Pool::new("fs1", results.clone());
        let gate = Arc::new(Gate::default());
        for _ in 0..4 {
            let gate = gate.clone();
            pool.push(Job::call(move || gate.wait()));
        }
        let busy = pool.busy();
        until("four busy workers", || busy.load(SeqCst) == 4);
        let dropped = Arc::new(Mutex::new(Vec::new()));
        let ran = Arc::new(AtomicUsize::new(0));
        for _ in 0..3 {
            let (guard, ran) = (Dropped(dropped.clone(), "queued"), ran.clone());
            pool.push(Job::call(move || {
                let _guard = guard;
                ran.fetch_add(1, SeqCst);
            }));
        }
        pool.close();
        closer.watch("fs1".to_string(), busy.clone(), Duration::from_millis(50));
        let line =
            "[9p] fs1: a backend call has not returned 2 s after its export ended; left running";
        until("the stuck line", || !lines.lock().unwrap().is_empty());
        gate.open();
        until("the queued jobs dropped", || {
            dropped.lock().unwrap().len() == 3
        });
        until("the workers idle", || busy.load(SeqCst) == 0);
        thread::sleep(Duration::from_millis(80));
        assert_eq!(ran.load(SeqCst), 0, "queued jobs never run after close");
        assert_eq!(
            *dropped.lock().unwrap(),
            ["queued on fs1"; 3],
            "dropped on a worker"
        );
        assert_eq!(*lines.lock().unwrap(), [line]);
        assert!(results.take().len() <= 4);
    }

    struct NamedFile {
        _drop: Dropped,
    }

    impl FsFile for NamedFile {
        fn read(&self, _: u64, _: u32) -> Result<Vec<u8>, FsError> {
            Ok(Vec::new())
        }
    }

    struct NamedFs {
        on: Arc<Mutex<Vec<String>>>,
        _drop: Dropped,
    }

    impl Fs for NamedFs {
        fn getattr(&self, _: &str) -> Result<FsAttr, FsError> {
            Ok(FsAttr {
                kind: FileKind::Dir,
                ..FsAttr::default()
            })
        }

        fn readdir(&self, _: &str) -> Result<Vec<FsDirEntry>, FsError> {
            Ok(Vec::new())
        }

        fn open(&self, _: &str, _: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
            Ok(Box::new(NamedFile {
                _drop: Dropped(self.on.clone(), "file"),
            }))
        }

        fn close(&self) {
            let name = thread::current().name().unwrap_or("").to_string();
            self.on.lock().unwrap().push(format!("close on {name}"));
        }
    }

    #[test]
    fn a_pool_whose_workers_never_started_lets_its_queue_go_off_the_callers_thread() {
        let closer = Closer::new(kept_log().0);
        let mut pool = Pool::new("fs1", Results::new(Arc::new(|| {})));
        pool.no_threads = true;
        let dropped = Arc::new(Mutex::new(Vec::new()));
        let guard = Dropped(dropped.clone(), "queued");
        pool.push(Job::call(move || drop(guard)));
        assert_eq!(pool.workers(), 0, "no worker started");
        let left = pool.close();
        closer.send_any(Box::new(left));
        assert!(closer.drain(Duration::from_secs(1)));
        assert_eq!(*dropped.lock().unwrap(), ["queued on fs-close"]);
    }

    #[test]
    fn the_closer_drops_off_the_callers_thread_and_closes_once() {
        let (log, lines) = kept_log();
        let closer = Closer::new(log);
        let on = Arc::new(Mutex::new(Vec::new()));
        let files: Vec<Arc<dyn FsFile>> = vec![
            Arc::new(NamedFile {
                _drop: Dropped(on.clone(), "file"),
            }),
            Arc::new(NamedFile {
                _drop: Dropped(on.clone(), "file"),
            }),
        ];
        let fs: Arc<dyn Fs> = Arc::new(NamedFs {
            on: on.clone(),
            _drop: Dropped(on.clone(), "fs"),
        });
        closer.send(Release {
            files,
            fs: Some(fs),
            close: true,
        });
        assert!(closer.drain(Duration::from_secs(1)));
        assert_eq!(
            *on.lock().unwrap(),
            [
                "file on fs-close",
                "file on fs-close",
                "close on fs-close",
                "fs on fs-close"
            ]
        );
        assert!(lines.lock().unwrap().is_empty());
    }
}
