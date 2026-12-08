// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A guest panic ends every CPU (D7): the only test of its binary, so the process's thread count
//! is this test's.

mod common;

#[test]
fn a_guest_panic_ends_every_cpu() {
    let Some(set) = common::Set::from_env() else {
        return;
    };
    set.warm_up(2);
    for cpus in [2, 4] {
        let baseline = common::settled_threads();
        let took = set.panic_round(&format!("{cpus} CPUs"), cpus, baseline);
        println!("D7 end: {} ms at {cpus} CPUs", took.as_millis());
    }
}
