// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Two `Sandboxes` of one process share one map counter (L12). The only test of its binary: the
//! `vm.max_map_count` override is process-wide, and the thread count is this test's.

mod common;

use std::fmt;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use common::{TempDir, config, eventually, stdout, test_set};
use tracing::field::{Field, Visit};
use tracing::span::{Attributes, Id, Record};
use tracing::{Event, Level, Metadata, Subscriber};
use wasmkernel_sandbox::{Config, Error, Limit, Sandboxes, maps};

/// The library's WARN lines.
static WARNS: Mutex<Vec<String>> = Mutex::new(Vec::new());

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

struct Recorder;

#[derive(Default)]
struct Message(String);

impl Visit for Message {
    fn record_str(&mut self, field: &Field, value: &str) {
        if field.name() == "message" {
            self.0 = value.into();
        }
    }

    fn record_debug(&mut self, field: &Field, value: &dyn fmt::Debug) {
        if field.name() == "message" {
            self.0 = format!("{value:?}");
        }
    }
}

impl Subscriber for Recorder {
    fn enabled(&self, metadata: &Metadata<'_>) -> bool {
        *metadata.level() <= Level::WARN
    }

    fn new_span(&self, _: &Attributes<'_>) -> Id {
        Id::from_u64(1)
    }

    fn record(&self, _: &Id, _: &Record<'_>) {}

    fn record_follows_from(&self, _: &Id, _: &Id) {}

    fn event(&self, event: &Event<'_>) {
        if *event.metadata().level() == Level::WARN {
            let mut message = Message::default();
            event.record(&mut message);
            lock(&WARNS).push(message.0);
        }
    }

    fn enter(&self, _: &Id) {}

    fn exit(&self, _: &Id) {}
}

fn threads() -> u32 {
    wasmkernel::process_thread_count().expect("this process's thread count")
}

/// The thread count once it has held for 500 ms (5 s at most).
fn settled_threads() -> u32 {
    let end = Instant::now() + Duration::from_secs(5);
    let (mut n, mut since) = (threads(), Instant::now());
    while since.elapsed() < Duration::from_millis(500) && Instant::now() < end {
        thread::sleep(Duration::from_millis(10));
        let now = threads();
        if now != n {
            (n, since) = (now, Instant::now());
        }
    }
    n
}

#[test]
fn two_sandboxes_share_one_counter() {
    let Some(set) = test_set() else { return };
    tracing::subscriber::set_global_default(Recorder).unwrap();
    // One save dir: B reads the base A built.
    let save = TempDir::new();
    let cfg = || Config {
        save_dir: Some(save.0.clone()),
        ..config(&set)
    };
    let budget = maps::sandbox_budget(set.cpus, 2048, 512);

    maps::override_max_map_count(Some(5_000));
    match Sandboxes::new(cfg()) {
        Err(Error::Config(text)) => {
            for part in [
                "5000",
                &budget.to_string(),
                "sysctl vm.max_map_count=262144",
            ] {
                assert!(text.contains(part), "{part}: {text}");
            }
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(maps::reserved(), 0);

    // Less Auto's tenth, n holds three budgets and not four, at any CPU count.
    let n = 3 * budget * 10 / 9 + 64;
    maps::override_max_map_count(Some(n));
    let lowered =
        format!("wasmkernel-sandbox: max_sandboxes 16 lowered to 3 by vm.max_map_count {n}");
    let new = || {
        lock(&WARNS).clear();
        let sbs = Sandboxes::new(cfg()).unwrap();
        assert_eq!(*lock(&WARNS), [lowered.as_str()]);
        assert_eq!(sbs.stats().max_sandboxes, 3);
        sbs
    };
    let (a, b) = (new(), new());
    a.prepare().unwrap();
    b.prepare().unwrap();
    assert_eq!(maps::reserved(), 0, "the base build gives its budget back");

    let a1 = a.open("a1").unwrap();
    a.open("a2").unwrap();
    let b1 = b.open("b1").unwrap();
    assert_eq!(stdout(&b1, "echo b1"), "b1\n");
    assert_eq!(maps::reserved(), 3 * budget);

    let before = settled_threads();
    assert_eq!(
        b.open("b2").unwrap_err(),
        Error::LimitReached(Limit::MapCount)
    );
    assert_eq!(b.stats().live, 1);
    assert_eq!(maps::reserved(), 3 * budget);
    assert_eq!(settled_threads(), before, "no machine thread");

    a1.close().unwrap();
    assert_eq!(maps::reserved(), 2 * budget);
    let b2 = b.open("b2").unwrap();
    assert_eq!(stdout(&b2, "echo b2"), "b2\n");
    assert_eq!((a.stats().live, b.stats().live), (1, 2));

    a.shutdown();
    b.shutdown();
    assert_eq!(maps::reserved(), 0);

    // Dropping every handle without `shutdown` gives the budget back too (the keeper may hold
    // the last one for a moment).
    let c = new();
    let c1 = c.open("c1").unwrap();
    assert_eq!(maps::reserved(), budget);
    drop((c1, c));
    let back = eventually(Duration::from_secs(2), || maps::reserved() == 0);
    assert!(back, "after the drop: {}", maps::reserved());
    maps::override_max_map_count(None);
}
