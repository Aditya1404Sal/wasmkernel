// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Twenty guest panics in one process leave no thread and no guest memory behind: the only test
//! of its binary, so the process's thread count is this test's.

mod common;

use unkernel_wasmtime::{Options, process_rss_bytes};

#[test]
fn twenty_guest_panics_leak_no_thread_or_memory() {
    let Some(set) = common::Set::from_env() else {
        return;
    };
    set.warm_up(4);
    let baseline = common::settled_threads();
    let rss = || process_rss_bytes().expect("this process's resident bytes");
    let (mut first, mut ends) = (0, Vec::new());
    for round in 1..=20 {
        ends.push(set.panic_round(&format!("round {round} at 4 CPUs"), 4, baseline));
        if round == 1 {
            first = rss();
        }
    }
    let last = rss();
    // The rounds' machines have the default guest memory.
    let mem = Options::default().mem_mib << 20;
    let mib = |b: u64| b >> 20;
    assert!(
        last <= first + mem,
        "RSS {} MiB after round 20, {} MiB after round 1",
        mib(last),
        mib(first)
    );
    let ms: Vec<u128> = ends.iter().map(|d| d.as_millis()).collect();
    println!(
        "D7 end: {}-{} ms over 20 panics at 4 CPUs; RSS {} MiB after round 1, {} MiB after round 20",
        ms.iter().min().unwrap(),
        ms.iter().max().unwrap(),
        mib(first),
        mib(last)
    );
}
