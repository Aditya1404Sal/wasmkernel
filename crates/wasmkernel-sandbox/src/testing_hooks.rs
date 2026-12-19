// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Hooks for the crate's integration tests: they look at the files a sandbox leaves, not at the
//! sandbox. Not part of the API.

use std::io;
use std::path::{Path, PathBuf};

use crate::{disk, store};

/// What the file takes on the host: its allocated blocks, not its length.
pub fn allocated_bytes(path: &Path) -> io::Result<u64> {
    disk::allocated_bytes(path)
}

/// Where a save of the sandbox `name` of the owner `save_key` puts its data disk under `save_dir`.
pub fn saved_disk(save_dir: &Path, save_key: &str, name: &str) -> PathBuf {
    store::Paths::new(save_dir).saved_disk(&store::okey(save_key), name)
}
