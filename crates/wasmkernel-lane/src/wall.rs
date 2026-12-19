// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Replays the vector files the Lean model of the wall writes (`proofs/wall/vectors/`, format in its README).

use std::collections::BTreeSet;

use crate::contract::AccessKind;
use crate::guestmem::GuestView;
use crate::layout::{HostLayout, MAX_VCPUS, Rights};
use crate::shadow::{Walk, judge, kernel_leaf, leaf_attr, leaf_entry, walk};

const SELFTEST: &str = include_str!("../../../proofs/wall/vectors/selftest.txt");
const LEAF: &str = include_str!("../../../proofs/wall/vectors/leaf.txt");
const WALK: &str = include_str!("../../../proofs/wall/vectors/walk.txt");
pub(crate) const FENCE: &str = include_str!("../../../proofs/wall/vectors/fence.txt");

/// The case lines of a vector file, split on spaces, with their 1-based line numbers; `#` lines are skipped.
pub(crate) fn vector_lines(text: &'static str) -> impl Iterator<Item = (usize, Vec<&'static str>)> {
    text.lines()
        .enumerate()
        .filter(|(_, line)| !line.starts_with('#'))
        .map(|(i, line)| (i + 1, line.split(' ').collect()))
}

/// A word written as `0x` and hex digits.
pub(crate) fn hex(s: &str) -> u64 {
    let digits = s
        .strip_prefix("0x")
        .unwrap_or_else(|| panic!("{s:?} has no 0x prefix"));
    u64::from_str_radix(digits, 16).unwrap_or_else(|e| panic!("{s:?}: {e}"))
}

/// FNV-1a 64 over each word's 8 bytes in little-endian order, first word first.
pub(crate) fn fnv1a64(words: impl IntoIterator<Item = u64>) -> u64 {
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

/// A `0` or `1` field.
pub(crate) fn flag(s: &str) -> bool {
    match s {
        "0" => false,
        "1" => true,
        _ => panic!("{s:?} is not 0 or 1"),
    }
}

fn access(s: &str) -> AccessKind {
    match s {
        "read" => AccessKind::Read,
        "write" => AccessKind::Write,
        "exec" => AccessKind::Exec,
        _ => panic!("{s:?} is not an access"),
    }
}

/// A walk field: `fault`, or `<pa>/<rwxd>` with `-` for a missing right.
fn parse_walk(s: &str) -> Walk {
    if s == "fault" {
        return Walk::Fault;
    }
    let (pa, bits) = s
        .split_once('/')
        .unwrap_or_else(|| panic!("{s:?} is not a walk"));
    let [r, w, x, d] = bits.as_bytes() else {
        panic!("{s:?}: four flags")
    };
    Walk::Leaf {
        pa: hex(pa),
        r: *r == b'r',
        w: *w == b'w',
        x: *x == b'x',
        d: *d == b'd',
    }
}

// The descriptor bits the judge probe turns on, written out here rather than taken from `shadow`.
const AP: u64 = 0b11 << 6;
const AP_EL0_RW: u64 = 0b01 << 6;
const UXN: u64 = 1 << 54;

/// The output-address and high-bit classes of the enumerated `leaf.txt` cases.
const OA_CLASSES: [&str; 6] = ["zero", "last", "end", "top32", "oa48", "ppn-ones"];
const HIGH_CLASSES: [&str; 5] = ["none", "b8-9", "b63", "b54-62", "b54-63"];

#[test]
fn wall_leaf_vectors() {
    assert!(
        LEAF.starts_with("# format 1 kind leaf "),
        "leaf.txt: unknown header"
    );
    let mut classes = BTreeSet::new();
    let mut cases = 0;
    for (line, fields) in vector_lines(LEAF) {
        let ["leaf", class, len, e, a, kernel, attr, arm, allows, judged] = fields.as_slice()
        else {
            panic!("leaf.txt:{line}: not a leaf case: {fields:?}");
        };
        let (len, e, a) = (hex(len), hex(e), access(a));
        let w = kernel_leaf(len, e);
        assert_eq!(w, parse_walk(kernel), "leaf.txt:{line}: kernel_leaf");
        let d = leaf_attr(&w);
        let want = (*attr != "none").then(|| hex(attr));
        assert_eq!(d, want, "leaf.txt:{line}: leaf_attr");
        assert_eq!(w.allows(a), flag(allows), "leaf.txt:{line}: Walk::allows");
        // The leaf with every EL0 right turned on, or `e` read as a descriptor when there is none.
        let probe = d.map_or(e, |d| d & !(AP | UXN) | AP_EL0_RW);
        assert_eq!(judge(probe, &w), flag(judged), "leaf.txt:{line}: judge");
        if let Some(d) = d {
            assert!(judge(d, &w), "leaf.txt:{line}: judge refuses its own leaf");
        }
        // The CPU's EL0 rights from the model: one for this access exactly when fill would map it.
        let [r, wr, x] = arm.as_bytes() else {
            panic!("leaf.txt:{line}: arm rights {arm:?}")
        };
        let right = match a {
            AccessKind::Read => *r == b'r',
            AccessKind::Write => *wr == b'w',
            AccessKind::Exec => *x == b'x',
        };
        assert_eq!(
            right,
            d.is_some() && w.allows(a),
            "leaf.txt:{line}: arm rights"
        );
        classes.insert(*class);
        cases += 1;
    }
    // 256 low-bit values x 6 address classes x 5 high-bit classes x 3 accesses, and 2,000 random
    // pairs x 3 accesses.
    assert_eq!(cases, 256 * 6 * 5 * 3 + 2_000 * 3, "leaf.txt: case count");
    for oa in OA_CLASSES {
        for high in HIGH_CLASSES {
            let class = format!("{oa}+{high}");
            assert!(
                classes.contains(class.as_str()),
                "leaf.txt: no {class} case"
            );
        }
    }
    for class in ["random", "random-inside"] {
        assert!(classes.contains(class), "leaf.txt: no {class} case");
    }
}

/// Guest memory in a `Vec<u8>`: a 4 KiB-aligned window of `len` bytes.
struct Mem {
    _buf: Vec<u8>,
    base: *mut u8,
    len: u64,
}

impl Mem {
    fn new(len: u64) -> Mem {
        let mut buf = vec![0u8; len as usize + 4096];
        let p = buf.as_mut_ptr();
        let base = p.wrapping_add(p.align_offset(4096));
        Mem {
            _buf: buf,
            base,
            len,
        }
    }

    fn set(&mut self, pa: u64, v: u64) {
        assert!(pa.is_multiple_of(8) && pa + 8 <= self.len);
        // SAFETY: an aligned word inside the window.
        unsafe { self.base.add(pa as usize).cast::<u64>().write(v.to_le()) }
    }

    fn view(&self) -> GuestView {
        // SAFETY: the window lives in `_buf` for as long as the test keeps `self`.
        unsafe { GuestView::new(self.base, self.len) }
    }
}

/// The cases with a name: one per way `leaf_entry` refuses, a leaf it finds, and the address
/// boundaries at 2^47 and 2^48.
const WALK_NAMED: [&str; 11] = [
    "va-high",
    "root-wraps",
    "root-unaligned",
    "table-outside",
    "invalid-above",
    "leaf-above",
    "leaf-table-outside",
    "found",
    "va-bit47",
    "va-max",
    "va-2p48",
];

#[test]
fn wall_walk_vectors() {
    assert!(
        WALK.starts_with("# format 1 kind walk "),
        "walk.txt: unknown header"
    );
    let (mut named, mut random) = (BTreeSet::new(), 0);
    for (line, fields) in vector_lines(WALK) {
        let ["walk", case, len, pgd, va, n, rest @ ..] = fields.as_slice() else {
            panic!("walk.txt:{line}: not a walk case: {fields:?}");
        };
        let n: usize = n.parse().unwrap_or_else(|e| panic!("walk.txt:{line}: {e}"));
        assert_eq!(rest.len(), 2 * n + 3, "walk.txt:{line}: field count");
        let (words, [entry, walked, kwemu]) = rest.split_at(2 * n) else {
            unreachable!()
        };
        let (len, pgd, va) = (hex(len), hex(pgd), hex(va));
        let mut mem = Mem::new(len);
        for pair in words.chunks(2) {
            mem.set(hex(pair[0]), hex(pair[1]));
        }
        let m = mem.view();
        let found = leaf_entry(&m, pgd, va);
        let want = (*entry != "none").then(|| {
            let (t, e) = entry
                .split_once('/')
                .unwrap_or_else(|| panic!("walk.txt:{line}: entry {entry:?}"));
            (hex(t), hex(e))
        });
        assert_eq!(found, want, "walk.txt:{line}: leaf_entry");
        assert_eq!(
            walk(&m, pgd, va),
            parse_walk(walked),
            "walk.txt:{line}: walk"
        );
        // The lane never finds more than kwemu: an entry it finds is where kwemu's walk ends.
        if let Some((_, e)) = found {
            assert!(
                *kwemu != "trap" && (*kwemu == "fault" || hex(kwemu) == e),
                "walk.txt:{line}: the lane found 0x{e:x}, kwemu {kwemu}"
            );
        }
        if *case == "random" {
            random += 1;
        } else {
            assert!(WALK_NAMED.contains(case), "walk.txt:{line}: case {case}");
            named.insert(*case);
        }
    }
    assert_eq!(random, 2_000, "walk.txt: random case count");
    assert_eq!(named.len(), WALK_NAMED.len(), "walk.txt: named cases");
}

/// A slot's rights as stage 2 maps them (`stage2` in vm.rs), as `fence.txt` hashes them: read 1,
/// write 2, exec 4.
fn rights_word(r: Rights) -> u64 {
    match r {
        Rights::Rx => 1 | 4,
        Rights::Ro => 1,
        Rights::Rw => 1 | 2,
    }
}

fn rights_text(r: Rights) -> &'static str {
    match r {
        Rights::Rx => "r-x",
        Rights::Ro => "r--",
        Rights::Rw => "rw-",
    }
}

/// The layout of a `fence.txt` CPU-count field.
pub(crate) fn fence_layout(cpus: &str, line: usize) -> HostLayout {
    let n = cpus
        .parse()
        .unwrap_or_else(|e| panic!("fence.txt:{line}: {e}"));
    HostLayout::new(n).unwrap_or_else(|| panic!("fence.txt:{line}: no layout for {n} CPUs"))
}

/// `HostLayout::slots` against the stage-2 lists of `fence.txt` after their first map, the wasm
/// memory: the layout on every host, where the vm.rs tests replay the whole list on arm64 macOS.
#[test]
fn wall_slot_vectors() {
    assert!(
        FENCE.starts_with("# format 1 kind fence "),
        "fence.txt: unknown header"
    );
    let (mut lists, mut maps) = (0, 0);
    for (line, fields) in vector_lines(FENCE) {
        match fields.as_slice() {
            ["stage2", cpus, len, n, hash] => {
                let slots = fence_layout(cpus, line).slots();
                let n: usize = n
                    .parse()
                    .unwrap_or_else(|e| panic!("fence.txt:{line}: {e}"));
                assert_eq!(1 + slots.len(), n, "fence.txt:{line}: slot count");
                // The hash covers the memory (IPA 0, `len`, read, write and exec) first.
                let words = [0, hex(len), 1 | 2 | 4].into_iter().chain(
                    slots
                        .iter()
                        .flat_map(|s| [s.ipa, s.len, rights_word(s.rights)]),
                );
                assert_eq!(fnv1a64(words), hex(hash), "fence.txt:{line}: slots");
                lists += 1;
            }
            ["stage2-map", cpus, _, i, ipa, size, flags] if *i != "0" => {
                let i: usize = i
                    .parse()
                    .unwrap_or_else(|e| panic!("fence.txt:{line}: {e}"));
                let s = fence_layout(cpus, line).slots()[i - 1];
                assert_eq!(
                    (s.ipa, s.len, rights_text(s.rights)),
                    (hex(ipa), hex(size), *flags),
                    "fence.txt:{line}: slot"
                );
                maps += 1;
            }
            _ => {}
        }
    }
    assert_eq!(lists, 3 * MAX_VCPUS, "fence.txt: stage2 cases");
    // Every slot of the full lists for 1 and 64 CPUs.
    assert_eq!(maps, (2 + 2) + (2 + 2 * MAX_VCPUS), "fence.txt: slot lines");
}
