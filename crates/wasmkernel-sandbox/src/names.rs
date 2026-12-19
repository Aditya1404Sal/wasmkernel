// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Sandbox names.

use crate::error::Error;

/// 1 to 63 of `a-z 0-9 . _ -`, the first a letter or a digit; else `InvalidName`. An embedder
/// checks a name with it before it reserves the name.
pub fn check_name(name: &str) -> Result<(), Error> {
    let ok = (1..=63).contains(&name.len())
        && name.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'_' | b'-')
        })
        && name
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_lowercase() || b.is_ascii_digit());
    if ok {
        Ok(())
    } else {
        Err(Error::InvalidName(name.to_string()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sandbox_names_follow_the_rule() {
        for ok in ["a".repeat(63), "a..b".into(), "0_x-y.z".into()] {
            assert!(check_name(&ok).is_ok(), "{ok}");
        }
        for bad in [
            "a".repeat(64),
            "".into(),
            "-a".into(),
            ".a".into(),
            "_a".into(),
            "A".into(),
            "a/b".into(),
        ] {
            assert!(
                matches!(check_name(&bad), Err(Error::InvalidName(_))),
                "{bad}"
            );
        }
    }
}
