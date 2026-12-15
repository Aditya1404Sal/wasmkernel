// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The host's random bytes: one `getentropy` call per 256 bytes.

use std::io;

/// Fills `b` with random bytes from the system.
pub(crate) fn fill(b: &mut [u8]) -> io::Result<()> {
    for chunk in b.chunks_mut(256) {
        // SAFETY: `chunk` is valid for writes of its length, at most getentropy's 256.
        if unsafe { libc::getentropy(chunk.as_mut_ptr().cast(), chunk.len()) } != 0 {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn fill_covers_buffers_past_one_call() {
        let mut b = vec![0u8; 1_000];
        super::fill(&mut b).unwrap();
        // Each 256-byte call filled its part: no chunk is left all zero.
        assert!(b.chunks(256).all(|c| c.iter().any(|&x| x != 0)));
        super::fill(&mut []).unwrap();
    }
}
