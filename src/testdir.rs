// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A fresh directory for one test, removed on drop.

use std::fs::{self, File};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Appended to an SMP test's command line: bring every CPU up in `smp_init`, as before 7bd38d8
/// (older kernels ignore it).
pub(crate) const SMP_BOOT: &str = " kw.smp=boot";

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

/// Sets a directory to mode 0500 (no new files) until dropped, then back to 0700.
pub(crate) struct NoWrites(PathBuf);

impl NoWrites {
    /// None for root, whom the mode does not stop; the test then prints that it skips.
    pub(crate) fn new(dir: &Path) -> Option<Self> {
        if crate::engine::euid() == 0 {
            eprintln!("skipped: a folder of mode 0500 does not stop root");
            return None;
        }
        fs::set_permissions(dir, fs::Permissions::from_mode(0o500)).unwrap();
        Some(NoWrites(dir.to_path_buf()))
    }
}

impl Drop for NoWrites {
    fn drop(&mut self) {
        let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
    }
}

/// The pid of a child that has ended and was waited for: no process has it now.
pub(crate) fn dead_pid() -> u32 {
    let mut child = std::process::Command::new("true").spawn().unwrap();
    let id = child.id();
    child.wait().unwrap();
    id
}

/// `p` opened and locked (`flock`), as a process that is still writing it holds it.
pub(crate) fn locked(p: &Path) -> File {
    let f = File::open(p).unwrap();
    // SAFETY: flock on a descriptor that `f` owns.
    assert_eq!(unsafe { libc::flock(f.as_raw_fd(), libc::LOCK_EX) }, 0);
    f
}
