// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A map cap of one sandbox: the first open's own budget covers the base machine it builds. The
//! only test of its binary: the `vm.max_map_count` override is process-wide.

mod common;

use common::{config, stdout, test_set};
use wasmkernel_sandbox::{Opened, Sandboxes, maps};

#[test]
fn a_cap_of_one_opens_its_first_sandbox() {
    let Some(set) = test_set() else { return };
    // Auto keeps 1,200 of 12,000: 10,800 holds one budget (8,192 to 8,576), not two.
    maps::override_max_map_count(Some(12_000));
    let sbs = Sandboxes::new(config(&set)).unwrap();
    assert_eq!(sbs.stats().max_sandboxes, 1);
    let a = sbs.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Fresh));
    assert_eq!(stdout(&a, "echo a"), "a\n");
    let budget = maps::sandbox_budget(set.cpus, 2048, 512);
    assert_eq!(maps::reserved(), budget, "the base's budget was given back");
    sbs.shutdown();
    assert_eq!(maps::reserved(), 0);
    maps::override_max_map_count(None);
}
