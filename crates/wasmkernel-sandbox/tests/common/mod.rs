// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Helpers the real-kernel tests share.
#![allow(dead_code)]

use std::fs;
use std::future::Future;
use std::os::unix::fs::DirBuilderExt;
use std::path::PathBuf;
use std::pin::pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};
use std::time::{Duration, Instant};

use wasmkernel_sandbox::{Cmd, Config, Exit, KernelSet, Kernels, Limits, Sandbox, Sandboxes};

pub struct TestSet {
    pub dir: PathBuf,
    pub cpus: u32,
    pub cache: PathBuf,
}

/// The set named by `WASMKERNEL_TEST_SET`, or None after printing the skip line CHECK looks for.
pub fn test_set() -> Option<TestSet> {
    let Some(dir) = std::env::var_os("WASMKERNEL_TEST_SET") else {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return None;
    };
    let cpus = std::env::var("WASMKERNEL_TEST_CPUS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2);
    let cache = match std::env::var_os("WASMKERNEL_TEST_CACHE") {
        Some(c) => PathBuf::from(c),
        None => {
            let t = TempDir::new();
            let p = t.0.clone();
            std::mem::forget(t);
            p
        }
    };
    Some(TestSet {
        dir: PathBuf::from(dir),
        cpus,
        cache,
    })
}

pub fn config(set: &TestSet) -> Config {
    Config {
        kernels: Kernels::Set(KernelSet::from_dir(&set.dir).unwrap()),
        cpus: set.cpus,
        cache_dir: Some(set.cache.clone()),
        ..Config::default()
    }
}

/// A fresh folder (mode 0700), removed on drop.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new() -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-test-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::DirBuilder::new().mode(0o700).create(&d).unwrap();
        TempDir(d)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// An upper bound: `d` in release, 3 x `d` in debug.
pub fn slack(d: Duration) -> Duration {
    if cfg!(debug_assertions) { d * 3 } else { d }
}

/// The guest's processes (`ps -o args` as root), one per line.
pub fn ps(sb: &Sandbox) -> String {
    stdout(sb, Cmd::new("ps -o args").root())
}

/// The stdout of `cmd`, which must end with status 0.
pub fn stdout(sb: &Sandbox, cmd: impl Into<Cmd>) -> String {
    let out = sb.run(cmd, Limits::default()).unwrap();
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// True once `done` holds, checked every 20 ms; false once `limit` has passed.
pub fn eventually(limit: Duration, mut done: impl FnMut() -> bool) -> bool {
    let end = Instant::now() + limit;
    loop {
        if done() {
            return true;
        }
        if Instant::now() >= end {
            return false;
        }
        thread::sleep(Duration::from_millis(20));
    }
}

/// Waits up to `slack(5 s)` for `stats().live` to be `want`: after a stop or a suspend it can
/// trail what `list` and `state` show.
#[track_caller]
pub fn live_drops_to(sbs: &Sandboxes, want: usize) {
    let limit = slack(Duration::from_secs(5));
    let mut last = sbs.stats().live;
    let dropped = eventually(limit, || {
        last = sbs.stats().live;
        last == want
    });
    assert!(dropped, "live is {last}, not {want}, after {limit:?}");
}

struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

/// Polls `f` on this thread until it is ready, parked in between; its waker unparks the thread.
pub fn block_on<F: Future>(f: F) -> F::Output {
    let waker = Waker::from(Arc::new(Unpark(thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut f = pin!(f);
    loop {
        if let Poll::Ready(v) = f.as_mut().poll(&mut cx) {
            return v;
        }
        thread::park();
    }
}
