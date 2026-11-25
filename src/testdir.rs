// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A fresh directory for one test, removed on drop.

use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

/// A fresh directory (mode 0700) with a `cache` directory inside; removed on drop.
pub(crate) struct TempDir(pub PathBuf);

impl TempDir {
    pub(crate) fn new() -> Self {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("unk-test-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        let mut b = fs::DirBuilder::new();
        b.mode(0o700).create(&d).unwrap();
        b.create(d.join("cache")).unwrap();
        TempDir(d)
    }

    pub(crate) fn cache(&self) -> PathBuf {
        self.0.join("cache")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
