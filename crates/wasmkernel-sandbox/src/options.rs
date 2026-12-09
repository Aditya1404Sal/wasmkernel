// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The machine options of a sandbox and of its base.

use std::sync::Arc;

use wasmkernel::{Distro, KernelSet, Net, Options, Snapshot, Vsock, default_cache_dir};

use crate::config::Config;

/// The machine every sandbox of `cfg` runs; `restore` is the state it starts from.
pub(crate) fn options(
    cfg: &Config,
    set: &KernelSet,
    net: Net,
    restore: Option<Arc<Snapshot>>,
) -> Options {
    Options {
        kernel: Some(set.kernel().to_path_buf()),
        distro: Distro::File {
            path: set.image().to_path_buf(),
            sha256: Some(set.image_sha256().to_string()),
        },
        cpus: cfg.cpus,
        mem_mib: cfg.memory_mib,
        jit: true,
        jit_budget: Some(cfg.limits.jit_budget),
        jit_reset: true,
        max_tasks: Some(cfg.limits.max_tasks),
        aslr: false,
        vsock: Some(Vsock::closed()),
        shm: None,
        net: Some(net),
        cache_dir: cfg.cache_dir.clone().or_else(default_cache_dir),
        disks: Vec::new(),
        data: None,
        restore,
        ..Options::default()
    }
}
