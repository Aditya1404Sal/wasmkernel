// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Hooks for the crate's integration tests, as the sandbox library's `testing`. Not part of the
//! API.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard};

/// Folders where the next step it guards fails, each once. Unarmed, a check is one atomic load.
pub struct FailHook {
    armed: AtomicUsize,
    dirs: Mutex<Vec<PathBuf>>,
}

/// Makes the next base install into a folder fail as a full volume does.
pub static FAIL_BASE_INSTALL: FailHook = FailHook::new();

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

impl FailHook {
    const fn new() -> FailHook {
        FailHook {
            armed: AtomicUsize::new(0),
            dirs: Mutex::new(Vec::new()),
        }
    }

    /// The next guarded step on a path under `dir` fails, once.
    pub fn arm(&self, dir: &Path) {
        lock(&self.dirs).push(dir.to_path_buf());
        self.armed.fetch_add(1, Ordering::Release);
    }

    /// True while an arm for `dir` waits for its step.
    pub fn armed(&self, dir: &Path) -> bool {
        lock(&self.dirs).iter().any(|d| d == dir)
    }

    /// True, once per arm, for a step on `at` under an armed folder.
    pub(crate) fn fires(&self, at: &Path) -> bool {
        if self.armed.load(Ordering::Acquire) == 0 {
            return false;
        }
        let mut dirs = lock(&self.dirs);
        let Some(i) = dirs.iter().position(|dir| at.starts_with(dir)) else {
            return false;
        };
        dirs.swap_remove(i);
        self.armed.fetch_sub(1, Ordering::Release);
        true
    }
}
