// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Calls that wait in the library hold no thread of tokio's blocking pool, and one owner's waits
//! leave another owner's calls free.

mod common;

use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use common::{Flavour, Host, eventually, host, test_set};
use wasmkernel_sandbox::Config;

/// A host whose base build takes 10 s, with room for 8 sandboxes of one owner.
fn slow_base(
    set: &common::TestSet,
    binding: impl FnOnce(&mut wasmkernel_wit::Binding<common::Ctx>),
) -> Arc<Host> {
    let edit = |c: &mut Config| {
        c.prepare = "sleep 10".into();
        c.limits.max_sandboxes = 9;
        c.limits.max_sandboxes_per_owner = 8;
    };
    Arc::new(host(set, Flavour::Wasmkernel, edit, binding))
}

/// A runtime whose blocking pool has 4 threads.
fn small_pool() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .max_blocking_threads(4)
        .enable_all()
        .build()
        .unwrap()
}

/// Owner `a` opens 8 names while the base builds; then owner `b` lists. How long the list took
/// and how long a plain `spawn_blocking` took meanwhile.
fn list_during_eight_opens(host: &Arc<Host>) -> (Result<Vec<u8>, String>, Duration, Duration) {
    let rt = small_pool();
    let (a, b) = (host.owner("a"), host.owner("b"));
    assert_ne!(a.id(), b.id());
    let opens: Vec<_> = (0..8)
        .map(|i| {
            let (host, a) = (host.clone(), a.clone());
            rt.spawn(async move {
                let name = format!("s{i}");
                host.call(&a, "open", &[&name], b"").await
            })
        })
        .collect();
    let built = eventually(Duration::from_secs(10), || {
        host.sandboxes.stats().bases_built == 1
    });
    assert!(built, "the base build never started");
    // The other opens reach their waits.
    thread::sleep(Duration::from_millis(300));

    let began = Instant::now();
    rt.block_on(rt.spawn_blocking(|| ())).unwrap();
    let pool_took = began.elapsed();
    let began = Instant::now();
    let listed = rt.block_on(host.call(&b, "list", &[], b""));
    let list_took = began.elapsed();

    host.sandboxes.shutdown();
    for open in opens {
        let _ = rt.block_on(open);
    }
    (listed, list_took, pool_took)
}

#[test]
fn calls_waiting_for_the_base_hold_no_blocking_thread() {
    let Some(set) = test_set() else { return };
    let host = slow_base(&set, |_| {});
    let (listed, list_took, pool_took) = list_during_eight_opens(&host);
    assert_eq!(listed, Ok(Vec::new()));
    assert!(
        list_took < Duration::from_secs(1) && pool_took < Duration::from_secs(1),
        "owner b's list took {list_took:?}, a spawn_blocking {pool_took:?}"
    );
}

#[test]
fn one_owners_calls_wait_at_its_gate_and_another_owner_passes() {
    let Some(set) = test_set() else { return };
    // One of owner a's opens holds a thread; the rest wait as tasks.
    let host = slow_base(&set, |b| *b = b.clone().with_call_threads(2, 1));
    let (listed, list_took, pool_took) = list_during_eight_opens(&host);
    assert_eq!(listed, Ok(Vec::new()));
    assert!(
        list_took < Duration::from_secs(1) && pool_took < Duration::from_secs(1),
        "owner b's list took {list_took:?}, a spawn_blocking {pool_took:?}"
    );
}
