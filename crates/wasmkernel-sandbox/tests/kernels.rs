// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Kernel sets against the real set.

mod common;

use wasmkernel_sandbox::{Sandboxes, Stats};

#[test]
fn from_dir_on_the_test_set_makes_a_sandboxes() {
    let Some(set) = common::test_set() else {
        return;
    };
    let sandboxes = Sandboxes::new(common::config(&set)).unwrap();
    assert_eq!(
        sandboxes.stats(),
        Stats {
            live: 0,
            bases_built: 0,
            max_sandboxes: 16
        }
    );
}
