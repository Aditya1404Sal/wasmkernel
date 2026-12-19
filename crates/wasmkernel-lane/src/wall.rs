// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Replays the vector files the Lean model of the wall writes (`proofs/wall/vectors/`, format in its README).

const SELFTEST: &str = include_str!("../../../proofs/wall/vectors/selftest.txt");

/// The case lines of a vector file, split on spaces, with their 1-based line numbers; `#` lines are skipped.
fn vector_lines(text: &'static str) -> impl Iterator<Item = (usize, Vec<&'static str>)> {
    text.lines()
        .enumerate()
        .filter(|(_, line)| !line.starts_with('#'))
        .map(|(i, line)| (i + 1, line.split(' ').collect()))
}

/// A word written as `0x` and hex digits.
fn hex(s: &str) -> u64 {
    let digits = s
        .strip_prefix("0x")
        .unwrap_or_else(|| panic!("{s:?} has no 0x prefix"));
    u64::from_str_radix(digits, 16).unwrap_or_else(|e| panic!("{s:?}: {e}"))
}

/// FNV-1a 64 over each word's 8 bytes in little-endian order, first word first.
fn fnv1a64(words: impl IntoIterator<Item = u64>) -> u64 {
    words
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .fold(0xcbf2_9ce4_8422_2325, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
        })
}

#[test]
fn wall_selftest_fnv() {
    assert!(
        SELFTEST.starts_with("# format 1 kind selftest "),
        "selftest.txt: unknown header"
    );
    let mut cases = 0;
    for (line, fields) in vector_lines(SELFTEST) {
        let ["fnv", n, rest @ ..] = fields.as_slice() else {
            panic!("selftest.txt:{line}: not an fnv case: {fields:?}");
        };
        let n: usize = n
            .parse()
            .unwrap_or_else(|e| panic!("selftest.txt:{line}: {e}"));
        assert_eq!(rest.len(), n + 1, "selftest.txt:{line}: field count");
        let (words, hash) = rest.split_at(n);
        assert_eq!(
            fnv1a64(words.iter().map(|w| hex(w))),
            hex(hash[0]),
            "selftest.txt:{line}"
        );
        cases += 1;
    }
    // The empty list, [0], [2^64 - 1] and 16 seeded random lists.
    assert_eq!(cases, 19, "selftest.txt: case count");
}
