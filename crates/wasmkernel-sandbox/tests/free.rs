// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Closing, shutdown and dropping every handle give the threads back (L9): the only test of its
//! binary, so the process's thread count is this test's (Ruling 27).

mod common;

use std::thread;
use std::time::{Duration, Instant};

use common::{config, eventually, stdout, test_set};
use wasmkernel_sandbox::{OwnerSpec, Sandboxes};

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
fn closing_and_shutdown_bring_threads_back() {
    let Some(set) = test_set() else { return };
    {
        let warm = Sandboxes::new(config(&set)).unwrap();
        let w = warm.open("w").unwrap();
        assert_eq!(stdout(&w, "echo w"), "w\n");
        w.close().unwrap();
        warm.shutdown();
    }
    let b0 = settled_threads();

    let sbs = Sandboxes::new(config(&set)).unwrap();
    let b1 = settled_threads();
    assert_eq!(b1, b0 + 1, "the keeper");

    let x = sbs
        .owner(OwnerSpec {
            save_key: "x".into(),
            labels: Vec::new(),
        })
        .unwrap();
    x.open("a").unwrap();
    x.open("b").unwrap();
    assert_eq!(sbs.stats().live, 2);
    x.close();
    assert_eq!(sbs.stats().live, 0);
    let back = eventually(Duration::from_secs(3), || threads() == b1);
    assert!(
        back,
        "after the owner's close: {} threads, b1 {b1}",
        threads()
    );

    let c = sbs.open("c").unwrap();
    assert_eq!(stdout(&c, "echo c"), "c\n");
    sbs.shutdown();
    let back = eventually(Duration::from_secs(3), || threads() == b0);
    assert!(back, "after shutdown: {} threads, b0 {b0}", threads());
    drop((x, c, sbs));

    let sbs = Sandboxes::new(config(&set)).unwrap();
    let d = sbs.open("d").unwrap();
    assert_eq!(stdout(&d, "echo d"), "d\n");
    drop((d, sbs));
    let back = eventually(Duration::from_secs(5), || threads() == b0);
    assert!(
        back,
        "after every handle's drop: {} threads, b0 {b0}",
        threads()
    );
}
