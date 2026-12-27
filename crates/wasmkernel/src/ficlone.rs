// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A copy-on-write clone of a whole file on Linux (`ioctl(FICLONE)`), for XFS and Btrfs.

use std::fs::File;
use std::io;
use std::os::fd::AsRawFd;

/// Makes `to` a copy-on-write clone of `from`: true when cloned, false when the file system
/// cannot (`EOPNOTSUPP`, `EXDEV`, `EINVAL`, `ENOTTY`); any other failure is an error. `to` must
/// be open for writing.
pub fn ficlone(from: &File, to: &File) -> io::Result<bool> {
    // SAFETY: both descriptors are open for the call; FICLONE takes the source's as its argument.
    let done = unsafe { libc::ioctl(to.as_raw_fd(), libc::FICLONE, from.as_raw_fd()) };
    if done == 0 {
        return Ok(true);
    }
    let e = io::Error::last_os_error();
    match e.raw_os_error() {
        Some(libc::EOPNOTSUPP | libc::EXDEV | libc::EINVAL | libc::ENOTTY) => Ok(false),
        _ => Err(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};

    use crate::testdir::TempDir;

    #[test]
    fn a_clone_or_a_refusal_never_changes_the_source() {
        let t = TempDir::new();
        let (src, dst) = (t.0.join("src"), t.0.join("dst"));
        File::create(&src)
            .unwrap()
            .write_all(&[7u8; 64 << 10])
            .unwrap();
        let from = File::open(&src).unwrap();
        let to = File::create(&dst).unwrap();
        let cloned = ficlone(&from, &to).unwrap();
        let mut got = Vec::new();
        File::open(&dst).unwrap().read_to_end(&mut got).unwrap();
        // A file system without clones leaves `to` as it was: empty.
        let want: &[u8] = if cloned { &[7u8; 64 << 10] } else { &[] };
        assert_eq!(got, want, "cloned {cloned}");
        assert_eq!(std::fs::read(&src).unwrap(), [7u8; 64 << 10]);
    }

    #[test]
    fn a_source_that_is_not_open_for_reading_is_an_error() {
        let t = TempDir::new();
        let (src, dst) = (t.0.join("src"), t.0.join("dst"));
        std::fs::write(&src, b"x").unwrap();
        let from = std::fs::OpenOptions::new().write(true).open(&src).unwrap();
        let to = File::create(&dst).unwrap();
        // EBADF on a clone-capable file system; elsewhere the refusal comes first.
        match ficlone(&from, &to) {
            Ok(cloned) => assert!(!cloned),
            Err(e) => assert_eq!(e.raw_os_error(), Some(libc::EBADF), "{e}"),
        }
    }
}
