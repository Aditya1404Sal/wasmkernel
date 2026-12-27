// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Sandbox names: the ones the service makes up, and the library's rule for every name.

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use sha2::{Digest, Sha256};

use crate::service::ServiceError;

/// `sb-` and 8 random lowercase hex digits.
pub fn generate() -> String {
    format!("sb-{}", random_hex(4))
}

/// `n` (at most 32) random bytes as lowercase hex.
pub fn random_hex(n: usize) -> String {
    let mut bytes = vec![0u8; n];
    if getrandom::fill(&mut bytes).is_err() {
        // No random source: a counter and the time still give names that seldom clash, and a
        // clash is retried by the caller.
        static N: AtomicU64 = AtomicU64::new(0);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let seed = format!(
            "{nanos} {} {}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        );
        let digest = Sha256::digest(seed.as_bytes());
        for (b, d) in bytes.iter_mut().zip(digest.iter()) {
            *b = *d;
        }
    }
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The library's rule: 1 to 63 of `a-z 0-9 . _ -`, the first a letter or a digit.
pub fn check(name: &str) -> Result<(), ServiceError> {
    wasmkernel_sandbox::check_name(name).map_err(|_| {
        ServiceError::BadName(format!(
            "bad sandbox name {name:?}: use 1 to 63 of a-z 0-9 . _ -, the first a letter or a digit"
        ))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_generated_name_is_sb_and_8_lowercase_hex_digits() {
        let a = generate();
        assert_eq!(a.len(), 11, "{a}");
        assert!(a.starts_with("sb-"), "{a}");
        assert!(
            a[3..]
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
            "{a}"
        );
        assert!(check(&a).is_ok());
        assert_ne!(generate(), generate());
    }

    #[test]
    fn check_follows_the_librarys_rule() {
        for ok in ["a", "build", "0_x-y.z", &"a".repeat(63)] {
            assert!(check(ok).is_ok(), "{ok}");
        }
        for bad in ["", "-a", ".a", "A", "a/b", "a b", &"a".repeat(64)] {
            let e = check(bad).unwrap_err();
            assert!(matches!(&e, ServiceError::BadName(t) if t.contains("bad sandbox name")));
        }
    }
}
