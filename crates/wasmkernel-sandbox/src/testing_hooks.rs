// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Hooks for the crate's integration tests: they look at the files a sandbox leaves, not at the
//! sandbox. Not part of the API.

use std::io;
use std::path::{Path, PathBuf};

use crate::{disk, store};

pub use crate::disk::{FAIL_DISK_CLONE, FailHook};
pub use crate::store::{FAIL_AFTER_COMMIT, FAIL_BEFORE_COMMIT};

/// What the file takes on the host: its allocated blocks, not its length.
pub fn allocated_bytes(path: &Path) -> io::Result<u64> {
    disk::allocated_bytes(path)
}

/// The folder of the saved states of the owner `save_key` under `save_dir`.
pub fn owner_dir(save_dir: &Path, save_key: &str) -> PathBuf {
    store::Paths::new(save_dir).owner_dir(&store::okey(save_key))
}

/// The data disk that the saved state of the sandbox `name` of the owner `save_key` under
/// `save_dir` restores with, found as a restore finds it; None without one.
pub fn saved_disk(save_dir: &Path, save_key: &str, name: &str) -> Option<PathBuf> {
    let paths = store::Paths::new(save_dir);
    let okey = store::okey(save_key);
    let snap = store::read_saved(&paths.snapshot(&okey, name)).ok()?;
    store::saved_disk(&paths, &okey, name, &snap).ok()
}
