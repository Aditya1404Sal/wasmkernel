// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A file made under a temporary name before it gets its own: a name per attempt
//! (`FILE<tag><pid>-<nonce>`), locked with `flock` while it is written, so that a leftover is
//! removed only when no process holds it.

use std::collections::hash_map::RandomState;
use std::fs::{self, File, OpenOptions};
use std::hash::{BuildHasher, Hasher};
use std::io;
use std::os::fd::AsRawFd;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::engine::euid;

/// A temporary file of ours, locked; its name is removed on drop unless it was renamed.
pub(crate) struct Temp {
    path: PathBuf,
    /// Closed after the name is removed: the lock covers the removal too.
    file: File,
    renamed: bool,
}

impl Temp {
    /// A new temporary file of `mode` for `target`, after the removal of the leftovers of
    /// `target` with this `tag` that no process holds.
    pub(crate) fn new(target: &Path, tag: &str, mode: u32) -> io::Result<Temp> {
        remove_leftovers(target, tag);
        let pid = std::process::id();
        for attempt in 1.. {
            let path = suffixed(target, &format!("{tag}{pid}-{:016x}", nonce()));
            let open = OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(mode)
                .open(&path);
            let file = match open {
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists && attempt < 8 => continue,
                r => r?,
            };
            let t = Temp {
                path,
                file,
                renamed: false,
            };
            flock(&t.file, libc::LOCK_EX);
            // A cleaner may have taken the lock between the open and ours, and removed the name.
            if attempt >= 8 || same(&t.path, &t.file) {
                return Ok(t);
            }
        }
        unreachable!("the attempts end at 8")
    }

    pub(crate) fn file(&mut self) -> &mut File {
        &mut self.file
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    /// Renames it to `target`, replacing what is there.
    pub(crate) fn rename(mut self, target: &Path) -> io::Result<()> {
        fs::rename(&self.path, target)?;
        self.renamed = true;
        Ok(())
    }

    /// Links it as `target`, which must not exist; its own name is removed after.
    pub(crate) fn link(self, target: &Path) -> io::Result<()> {
        fs::hard_link(&self.path, target)
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        if !self.renamed {
            let _ = fs::remove_file(&self.path);
        }
    }
}

/// `p` with `s` appended to its name.
pub(crate) fn suffixed(p: &Path, s: &str) -> PathBuf {
    let mut name = p.as_os_str().to_owned();
    name.push(s);
    name.into()
}

/// Different in every call, also in another process with the same pid.
fn nonce() -> u64 {
    static CALLS: AtomicU64 = AtomicU64::new(0);
    // RandomState's keys come from the system's random numbers.
    let mut h = RandomState::new().build_hasher();
    h.write_u64(CALLS.fetch_add(1, Ordering::Relaxed));
    let now = SystemTime::now().duration_since(UNIX_EPOCH);
    h.write_u128(now.map_or(0, |d| d.as_nanos()));
    h.finish()
}

/// `flock(op)`; false when the lock is held elsewhere (`LOCK_NB`) or the file system has none.
fn flock(f: &File, op: libc::c_int) -> bool {
    loop {
        // SAFETY: flock on a descriptor that `f` owns.
        if unsafe { libc::flock(f.as_raw_fd(), op) } == 0 {
            return true;
        }
        if io::Error::last_os_error().kind() != io::ErrorKind::Interrupted {
            return false;
        }
    }
}

/// The name `p` is still the file `f`.
fn same(p: &Path, f: &File) -> bool {
    match (fs::symlink_metadata(p), f.metadata()) {
        (Ok(a), Ok(b)) => (a.dev(), a.ino()) == (b.dev(), b.ino()),
        _ => false,
    }
}

/// What follows the tag in a temporary name: a pid, then a nonce (or nothing, as older
/// hosts named their files).
fn is_temp_suffix(rest: &str) -> bool {
    let (pid, nonce) = rest.split_once('-').unwrap_or((rest, "0"));
    let digits = |s: &str, hex: bool| {
        !s.is_empty()
            && s.bytes().all(|b| {
                if hex {
                    b.is_ascii_hexdigit()
                } else {
                    b.is_ascii_digit()
                }
            })
    };
    digits(pid, false) && digits(nonce, true)
}

/// Removes `target`'s temporary files with this tag that are ours and that nobody holds.
pub(crate) fn remove_leftovers(target: &Path, tag: &str) {
    let (Some(dir), Some(name)) = (target.parent(), target.file_name().and_then(|n| n.to_str()))
    else {
        return;
    };
    let dir = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    let prefix = format!("{name}{tag}");
    let Ok(list) = fs::read_dir(dir) else {
        return;
    };
    for entry in list.flatten() {
        let n = entry.file_name();
        let ours = n.to_str().and_then(|n| n.strip_prefix(&prefix));
        if !ours.is_some_and(is_temp_suffix) {
            continue;
        }
        let path = entry.path();
        // Neither a symlink nor a FIFO under such a name is opened.
        let open = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(&path);
        let Ok(f) = open else {
            continue;
        };
        let mine = f.metadata().is_ok_and(|m| m.is_file() && m.uid() == euid());
        if mine && flock(&f, libc::LOCK_EX | libc::LOCK_NB) && same(&path, &f) {
            let _ = fs::remove_file(&path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::{TempDir, locked};
    use std::io::Write;

    fn names(dir: &Path) -> Vec<String> {
        let mut v: Vec<String> = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        v.sort();
        v
    }

    #[test]
    fn a_temporary_file_is_renamed_or_removed() {
        let dir = TempDir::new();
        let f = dir.0.join("page.json");
        let mut t = Temp::new(&f, ".tmp-", 0o600).unwrap();
        let name = t.path().file_name().unwrap().to_str().unwrap().to_string();
        let pid = std::process::id();
        let rest = name.strip_prefix(&format!("page.json.tmp-{pid}-")).unwrap();
        assert!(
            rest.len() == 16 && is_temp_suffix(&format!("{pid}-{rest}")),
            "{name}"
        );
        assert_eq!(fs::metadata(t.path()).unwrap().mode() & 0o777, 0o600);
        t.file().write_all(b"x").unwrap();
        // Another open of it cannot take the lock while it is written.
        let other = File::open(t.path()).unwrap();
        assert!(!flock(&other, libc::LOCK_EX | libc::LOCK_NB));
        t.rename(&f).unwrap();
        assert_eq!(names(&dir.0), ["cache", "page.json"]);
        assert_eq!(fs::read(&f).unwrap(), b"x");
        drop(Temp::new(&f, ".tmp-", 0o600).unwrap());
        assert_eq!(names(&dir.0), ["cache", "page.json"]);
        // Each attempt has a name of its own.
        let (a, b) = (
            Temp::new(&f, ".tmp-", 0o600).unwrap(),
            Temp::new(&f, ".tmp-", 0o600).unwrap(),
        );
        assert_ne!(a.path(), b.path());
        assert_eq!(names(&dir.0).len(), 4);
    }

    #[test]
    fn only_leftovers_that_nobody_holds_are_removed() {
        let dir = TempDir::new();
        let f = dir.0.join("d.img");
        let at = |n: &str| dir.0.join(n);
        let gone = [
            "d.img.tmp-1",
            "d.img.tmp-1-0123456789abcdef",
            "d.img.tmp-77-ab",
        ];
        // Held by a host that writes it; another tag; not a temporary name; a symlink.
        let kept = [
            "d.img.tmp-2",
            "d.img.part-1",
            "d.img.tmp-x",
            "d.img.tmp-1-xyz",
            "d.img.tmp-3",
        ];
        for n in gone.iter().chain(&kept[..4]) {
            fs::write(at(n), "old").unwrap();
        }
        std::os::unix::fs::symlink(at("d.img.tmp-1"), at("d.img.tmp-3")).unwrap();
        let lock = locked(&at("d.img.tmp-2"));
        remove_leftovers(&f, ".tmp-");
        let mut want: Vec<String> = kept.iter().map(|n| n.to_string()).collect();
        want.push("cache".into());
        want.sort();
        assert_eq!(names(&dir.0), want);
        drop(lock);
        remove_leftovers(&f, ".tmp-");
        assert!(!at("d.img.tmp-2").exists());
    }
}
