// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Test-only helpers: pause points that hold a thread at a window a test must hit, and the real
//! kernel set named by `WASMKERNEL_TEST_SET`.

use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use wasmkernel::KernelSet;

use crate::config::{Config, Kernels};
use crate::registry::Inner;
use crate::slot::lock;

/// A command after its lookup, before its admission (`command::start`).
pub(crate) static BEFORE_ADMIT: Point = Point::new();
/// A fork that holds its op, before its snapshot.
pub(crate) static FORK_HELD: Point = Point::new();
/// A save that has listed its owner's saved states.
pub(crate) static LISTED: Point = Point::new();
/// A start that has its snapshot and a permit, before its boot (`start_machine`).
pub(crate) static BEFORE_BOOT: Point = Point::new();
/// An owner's close that has taken its sandboxes out, before it closes them (`close_owner`).
pub(crate) static DRAINED: Point = Point::new();

/// Set: the next start panics after its boot point (`start_machine`), once.
pub(crate) static PANIC_BEFORE_BOOT: AtomicBool = AtomicBool::new(false);

/// Set: a group kill finds no thread for itself (`running::end_later`).
pub(crate) static NO_KILL_THREAD: AtomicBool = AtomicBool::new(false);

/// One test at a time that arms a point or starts a machine: any start may pass a point.
pub(crate) fn serial() -> MutexGuard<'static, ()> {
    static SERIAL: Mutex<()> = Mutex::new(());
    lock(&SERIAL)
}

/// The shared state of a `Sandboxes` with a save folder in `dir` and stand-in kernel files; it
/// starts no machine.
pub(crate) fn stand_in(dir: &Path, edit: impl FnOnce(&mut Config)) -> Inner {
    let (k, i) = (dir.join("k.wasm"), dir.join("i.erofs"));
    std::fs::write(&k, b"k").unwrap();
    std::fs::write(&i, b"i").unwrap();
    let set = KernelSet::new(&k, &"a".repeat(64), &i, &"b".repeat(64)).unwrap();
    let mut cfg = Config {
        kernels: Kernels::Set(set.clone()),
        save_dir: Some(dir.join("saves")),
        ..Config::default()
    };
    edit(&mut cfg);
    Inner::new(cfg, set)
}

/// A place in the code where the next thread waits while a test holds it.
pub(crate) struct Point(Mutex<Option<Arc<Gate>>>);

#[derive(Default)]
struct Gate {
    /// Reached, released.
    state: Mutex<(bool, bool)>,
    changed: Condvar,
}

/// A test's hold on an armed point; dropped, it lets the thread go.
pub(crate) struct Hold(Arc<Gate>);

impl Point {
    const fn new() -> Point {
        Point(Mutex::new(None))
    }

    pub(crate) fn arm(&self) -> Hold {
        let gate = Arc::new(Gate::default());
        *lock(&self.0) = Some(gate.clone());
        Hold(gate)
    }

    /// Waits here while a test holds the point; once per `arm`.
    pub(crate) fn pass(&self) {
        let Some(gate) = lock(&self.0).take() else {
            return;
        };
        let mut s = lock(&gate.state);
        s.0 = true;
        gate.changed.notify_all();
        while !s.1 {
            s = gate.changed.wait(s).unwrap_or_else(PoisonError::into_inner);
        }
    }
}

impl Hold {
    /// True once a thread waits at the point, within `d`.
    pub(crate) fn reached(&self, d: Duration) -> bool {
        let end = Instant::now() + d;
        let mut s = lock(&self.0.state);
        while !s.0 {
            let left = end.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return false;
            }
            s = self
                .0
                .changed
                .wait_timeout(s, left)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
        true
    }

    pub(crate) fn release(&self) {
        lock(&self.0.state).1 = true;
        self.0.changed.notify_all();
    }
}

impl Drop for Hold {
    fn drop(&mut self) {
        self.release();
    }
}

/// The config of the set in `WASMKERNEL_TEST_SET` at `WASMKERNEL_TEST_CPUS` (2), or None after
/// the skip line CHECK looks for.
pub(crate) fn config() -> Option<Config> {
    let Some(dir) = std::env::var_os("WASMKERNEL_TEST_SET") else {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return None;
    };
    let cpus = std::env::var("WASMKERNEL_TEST_CPUS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2);
    let cache = std::env::var_os("WASMKERNEL_TEST_CACHE").map_or_else(
        || std::env::temp_dir().join(format!("wks-unit-cache-{}", std::process::id())),
        PathBuf::from,
    );
    Some(Config {
        kernels: Kernels::Set(KernelSet::from_dir(&dir).expect("the test set")),
        cpus,
        cache_dir: Some(cache),
        ..Config::default()
    })
}
