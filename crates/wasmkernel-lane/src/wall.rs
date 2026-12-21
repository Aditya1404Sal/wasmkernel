// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Replays the vector files the Lean model of the wall writes (`proofs/wall/vectors/`, format in its README).

use std::collections::{BTreeMap, BTreeSet};

use crate::contract::AccessKind;
use crate::guestmem::GuestView;
use crate::layout::{HostLayout, MAX_TLBI_PAGES, MAX_VCPUS, Rights, memory_len};
use crate::ring::{self, ANSWERED, Actor, IDLE, Move, POSTED, WITHDRAWN};
use crate::shadow::{
    Fill, Shadow, TlbOp, Walk, judge, kernel_leaf, leaf_attr, leaf_entry, left_op, merge,
    outside_memory, tlb_words, walk,
};

const SELFTEST: &str = include_str!("../../../proofs/wall/vectors/selftest.txt");
const LEAF: &str = include_str!("../../../proofs/wall/vectors/leaf.txt");
const WALK: &str = include_str!("../../../proofs/wall/vectors/walk.txt");
pub(crate) const FENCE: &str = include_str!("../../../proofs/wall/vectors/fence.txt");
const TLBOPS: &str = include_str!("../../../proofs/wall/vectors/tlbops.txt");
const TRACES: &str = include_str!("../../../proofs/wall/vectors/traces.txt");
const RING: &str = include_str!("../../../proofs/wall/vectors/ring.txt");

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

/// FNV-1a 64 over each word's 8 bytes in little-endian order, first word first. A zero word's
/// eight steps only multiply by the prime, so they are one multiply by its 8th power.
pub(crate) fn fnv1a64(words: impl IntoIterator<Item = u64>) -> u64 {
    const PRIME: u64 = 0x0000_0100_0000_01b3;
    words.into_iter().fold(0xcbf2_9ce4_8422_2325, |h, w| {
        if w == 0 {
            h.wrapping_mul(PRIME.wrapping_pow(8))
        } else {
            w.to_le_bytes()
                .into_iter()
                .fold(h, |h, b| (h ^ u64::from(b)).wrapping_mul(PRIME))
        }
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

/// `memory_len`, the length part of `check_memory` in vm.rs, against the memory lengths
/// `l2_stage2_disjoint` assumes (`memory` lines of `fence.txt`).
#[test]
fn wall_memory_vectors() {
    let (mut accepted, mut refused) = (0, 0);
    for (line, fields) in vector_lines(FENCE) {
        if let ["memory", len, ok] = fields.as_slice() {
            let found = memory_len(hex(len));
            assert_eq!(found.is_ok(), flag(ok), "fence.txt:{line}: {found:?}");
            if found.is_ok() {
                accepted += 1;
            } else {
                refused += 1;
            }
        }
    }
    // 16 KiB, 32 KiB, 512 MiB, 1 GiB, 4 GiB - 16 KiB and 4 GiB; the other lengths are refused.
    assert_eq!((accepted, refused), (6, 13), "fence.txt: memory lines");
}

/// The page lists of `tlbops.txt`: a left operand's page `i` is `TLB_LEFT + i * 4096`, a right
/// operand's `TLB_RIGHT + i * 4096`, so a merge that reorders or drops a page changes the hash.
const TLB_LEFT: u64 = 0x0000_7000_0000_0000;
const TLB_RIGHT: u64 = 0x1000;

/// A `tlbops.txt` operand: `none`, `asid`, `vm` or `pages/<n>`, its pages from `base`.
fn tlb_operand(s: &str, base: u64, line: usize) -> TlbOp {
    match s {
        "none" => TlbOp::None,
        "asid" => TlbOp::Asid,
        "vm" => TlbOp::Vm,
        _ => {
            let n: u64 = s
                .strip_prefix("pages/")
                .and_then(|n| n.parse().ok())
                .unwrap_or_else(|| panic!("tlbops.txt:{line}: operand {s:?}"));
            TlbOp::Pages((0..n).map(|i| base + i * 4096).collect())
        }
    }
}

/// A `tlbops.txt` result: `none`, `asid`, `vm`, or `pages/<n>/<hash>` with FNV-1a 64 over the pages.
fn tlb_result(op: &TlbOp) -> String {
    match op {
        TlbOp::None => "none".into(),
        TlbOp::Asid => "asid".into(),
        TlbOp::Vm => "vm".into(),
        TlbOp::Pages(p) => format!("pages/{}/0x{:016x}", p.len(), fnv1a64(p.iter().copied())),
    }
}

/// `merge` for every pair of small operations, the words `tlb_words` gives the stub for each and
/// what `left_op` reads back from them, and `left_op` for raw data-page words.
#[test]
fn wall_tlbop_vectors() {
    assert!(
        TLBOPS.starts_with("# format 2 kind tlbops "),
        "tlbops.txt: unknown header"
    );
    let slots: Vec<u64> = (0..MAX_TLBI_PAGES as u64)
        .map(|i| TLB_LEFT + i * 4096)
        .collect();
    let (mut merges, mut words, mut lefts) = (0, 0, 0);
    for (line, fields) in vector_lines(TLBOPS) {
        match fields.as_slice() {
            ["merge", a, b, want] => {
                let got = merge(
                    tlb_operand(a, TLB_LEFT, line),
                    tlb_operand(b, TLB_RIGHT, line),
                );
                assert_eq!(tlb_result(&got), *want, "tlbops.txt:{line}: merge");
                merges += 1;
            }
            ["words", op, vm, asid, count, pages, left] => {
                let w = tlb_words(tlb_operand(op, TLB_LEFT, line));
                assert_eq!(w.pages.len() as u64, w.tlbi_count, "tlbops.txt:{line}");
                let parse = |s: &str| -> u64 {
                    s.parse()
                        .unwrap_or_else(|e| panic!("tlbops.txt:{line}: {s:?}: {e}"))
                };
                assert_eq!(
                    (
                        w.vm_flush,
                        w.asid_flush,
                        w.tlbi_count,
                        fnv1a64(w.pages.iter().copied())
                    ),
                    (parse(vm), parse(asid), parse(count), hex(pages)),
                    "tlbops.txt:{line}: tlb_words"
                );
                let back = left_op(w.vm_flush, w.asid_flush, w.tlbi_count, &w.pages);
                assert_eq!(
                    tlb_result(&back),
                    *left,
                    "tlbops.txt:{line}: left_op of the words"
                );
                words += 1;
            }
            ["left", vm, asid, count, want] => {
                let count: u64 = count
                    .parse()
                    .unwrap_or_else(|e| panic!("tlbops.txt:{line}: {count:?}: {e}"));
                let got = left_op(hex(vm), hex(asid), count, &slots);
                assert_eq!(tlb_result(&got), *want, "tlbops.txt:{line}: left_op");
                lefts += 1;
            }
            _ => panic!("tlbops.txt:{line}: not a tlbops case: {fields:?}"),
        }
    }
    // None, Asid, Vm and page lists of 0 to 40 pages: every pair, and each alone.
    assert_eq!(merges, 44 * 44, "tlbops.txt: merge cases");
    assert_eq!(words, 44, "tlbops.txt: words cases");
    // Flag words 0, 1, 2 and 2^64 - 1 for each flag, counts 0 to 40.
    assert_eq!(lefts, 4 * 4 * 41, "tlbops.txt: left cases");
}

fn ring_actor(s: &str) -> Actor {
    match s {
        "vcpu" => Actor::Vcpu,
        "kernel" => Actor::Kernel,
        _ => panic!("{s:?} is not an actor"),
    }
}

fn ring_move(s: &str) -> Move {
    match s {
        "post" => Move::Post,
        "answer" => Move::Answer,
        "withdraw" => Move::Withdraw,
        "take" => Move::Take,
        "reclaim" => Move::Reclaim,
        "hand" => Move::Hand,
        _ => panic!("{s:?} is not a move"),
    }
}

/// `ring::step` and `ring::contended` against the model, for every move of each actor from the
/// four states and two unknown words.
#[test]
fn wall_ring_vectors() {
    assert!(
        RING.starts_with("# format 1 kind ring "),
        "ring.txt: unknown header"
    );
    let mut steps = Vec::new();
    let mut contended = Vec::new();
    for (line, fields) in vector_lines(RING) {
        match fields.as_slice() {
            ["step", w, a, m, want] => {
                let (w, a, m) = (hex(w), ring_actor(a), ring_move(m));
                let want = (*want != "none").then(|| hex(want));
                assert_eq!(ring::step(w, a, m), want, "ring.txt:{line}: step");
                steps.push((w, a, m));
            }
            ["contended", w, c] => {
                let w = hex(w);
                assert_eq!(ring::contended(w), flag(c), "ring.txt:{line}: contended");
                contended.push(w);
            }
            _ => panic!("ring.txt:{line}: not a ring case: {fields:?}"),
        }
    }
    let words = [IDLE, POSTED, ANSWERED, WITHDRAWN, 4, u64::MAX];
    let moves = [
        Move::Post,
        Move::Answer,
        Move::Withdraw,
        Move::Take,
        Move::Reclaim,
        Move::Hand,
    ];
    for w in words {
        for a in [Actor::Vcpu, Actor::Kernel] {
            for m in moves {
                assert!(
                    steps.contains(&(w, a, m)),
                    "ring.txt: no step {w} {a:?} {m:?}"
                );
            }
        }
        assert!(contended.contains(&w), "ring.txt: no contended {w}");
    }
    assert_eq!(steps.len(), 6 * 2 * 6, "ring.txt: step cases");
    assert_eq!(contended.len(), 6, "ring.txt: contended cases");
}

/// `Wall.SplitMix64.next`: the next state and the output.
fn splitmix64(s: u64) -> (u64, u64) {
    let s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let z = (s ^ (s >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (s, z ^ (z >> 31))
}

/// A trace's kernel tables: the first `4 * groups` pages of its memory, each word drawn from
/// `seed` and its address (`zoneWord` in `proofs/wall/WallVectors/Traces.lean`).
struct Zone {
    seed: u64,
    groups: u64,
    len_pages: u64,
    pool_ipa: u64,
    pool_pages: u64,
}

impl Zone {
    /// The word at 8-aligned `a`. Page `p` holds tables of level `p % 4`: above the last level
    /// mostly table entries to the level below, at it mostly leaves; and some of every kind of
    /// broken entry (outside the memory, into the pool's IPA range, invalid, raw bits).
    fn word(&self, a: u64) -> u64 {
        const V: u64 = 1;
        const R: u64 = 1 << 1;
        const W: u64 = 1 << 2;
        const X: u64 = 1 << 3;
        const G: u64 = 1 << 5;
        const UA: u64 = 1 << 4 | 1 << 6;
        const D: u64 = 1 << 7;
        let pte = |page: u64, flags: u64| page << 10 | flags;
        let z = splitmix64(self.seed ^ (a >> 3)).1;
        let (k, r) = (z & 15, z >> 4);
        let high = z >> 54 << 54;
        let level = (a >> 12) % 4;
        let pool_page = (self.pool_ipa >> 12) + r % self.pool_pages;
        if level > 0 {
            return match k {
                0..=8 => pte(4 * (r % self.groups) + level - 1, V | r & 0xf0 | high),
                9 => pte(r % (4 * self.groups), V),
                10 => pte(r % self.len_pages, V | R | UA | r & (W | X | D)),
                11 => pte(self.len_pages + r % 16, V),
                12 => pte(pool_page, V),
                13 => z & !V,
                14 => z,
                _ => 0,
            };
        }
        let rights = (r >> 20) & (R | W | X | G | D);
        let ua = if (r >> 30) % 8 != 0 {
            UA
        } else {
            (r >> 33) & UA
        };
        let high = if (r >> 36) % 16 == 0 { high } else { 0 };
        match k {
            0..=9 => pte(r % self.len_pages, V | rights | ua | high),
            10 => pte(self.len_pages - 1 + r % 3, V | rights | UA),
            11 => pte(pool_page, V | R | UA | (r >> 20) & (W | X | D)),
            12 => pte(r % (4 * self.groups), V),
            13 => z & !V,
            14 => z,
            _ => 0,
        }
    }
}

fn access_text(a: AccessKind) -> &'static str {
    match a {
        AccessKind::Read => "read",
        AccessKind::Write => "write",
        AccessKind::Exec => "exec",
    }
}

/// How `traces.txt` writes what `fill` returns.
fn fill_text(f: Fill) -> String {
    match f {
        Fill::Mapped { exec: true } => "mapped/x".into(),
        Fill::Mapped { exec: false } => "mapped/-".into(),
        Fill::Upgraded { va } => format!("upgraded/0x{va:016x}"),
        Fill::Fault(a) => format!("fault/{}", access_text(a)),
        Fill::Relevelled => "relevelled".into(),
    }
}

/// How `traces.txt` writes a TLB operation: `none`, `asid`, `vm`, or `pages/` and the pages.
fn tlb_text(op: &TlbOp) -> String {
    match op {
        TlbOp::None => "none".into(),
        TlbOp::Asid => "asid".into(),
        TlbOp::Vm => "vm".into(),
        TlbOp::Pages(p) => {
            let pages: Vec<String> = p.iter().map(|va| format!("0x{va:016x}")).collect();
            format!("pages/{}", pages.join(","))
        }
    }
}

// The shadow's descriptor forms, written out here rather than taken from `shadow`: a table
// descriptor is `TABLE` and a page address, a leaf `LEAF_FORM` with AP, UXN and a page address.
const TABLE: u64 = 0b11;
const OA: u64 = ((1 << 48) - 1) & !0xfff;
const LEAF_FORM: u64 = 0x0020_0000_0000_0f03;

/// One trace being replayed: its pool, the real `Shadow` over it, and its memory.
struct Run {
    id: usize,
    op: usize,
    pgd: u64,
    hash: u64,
    shadow: Shadow,
    pool: Mem,
    pool_ipa: u64,
    mem: Mem,
    /// Pool states whose reachable words were checked, and those of them with a leaf.
    states: usize,
    with_leaf: usize,
}

impl Run {
    /// Word `i` of pool page `page`.
    fn pool_word(&self, page: u64, i: u64) -> u64 {
        assert!(page < self.pool.len / 4096 && i < 512);
        // SAFETY: an aligned word inside the pool buffer; the Shadow is idle between operations.
        unsafe {
            self.pool
                .base
                .add((page * 4096 + i * 8) as usize)
                .cast::<u64>()
                .read()
        }
    }

    /// The pool invariant on the words reachable from the root (page 0, level 3): above level 0
    /// an entry is 0 or a table descriptor of a pool page past the root, no page reached twice;
    /// at level 0 an entry is 0 or a leaf of the lane's form whose page lies inside the memory.
    fn check_reachable(&mut self, line: usize) {
        let pages = self.pool.len / 4096;
        let mut reached = vec![false; pages as usize];
        reached[0] = true;
        let mut tables = vec![(0, 3)];
        let mut leaf = false;
        while let Some((page, level)) = tables.pop() {
            for i in 0..512 {
                let d = self.pool_word(page, i);
                if d == 0 {
                    continue;
                }
                let bad = if level == 0 {
                    leaf = true;
                    (d & !(OA | AP | UXN) != LEAF_FORM || (d & OA) + 4096 > self.mem.len)
                        .then_some("not a leaf of the memory")
                } else {
                    let child = (d & OA)
                        .checked_sub(self.pool_ipa)
                        .map(|off| off / 4096)
                        .filter(|c| (1..pages).contains(c));
                    match child {
                        Some(c) if d & !OA == TABLE && !reached[c as usize] => {
                            reached[c as usize] = true;
                            tables.push((c, level - 1));
                            None
                        }
                        Some(_) if d & !OA == TABLE => Some("a table reached twice"),
                        _ => Some("not a table descriptor of the pool"),
                    }
                };
                if let Some(why) = bad {
                    panic!(
                        "traces.txt:{line}: trace {} op {}: pool page {page} level {level} entry {i}: {d:#018x} is {why}",
                        self.id, self.op
                    );
                }
            }
        }
        self.states += 1;
        self.with_leaf += usize::from(leaf);
    }

    /// FNV-1a 64 over every word of the pool, page 0 first.
    fn pool_hash(&self) -> u64 {
        let words = self.pool.len / 8;
        let base = self.pool.base.cast::<u64>();
        // SAFETY: aligned words inside the pool buffer; the Shadow is idle between operations.
        fnv1a64((0..words as usize).map(|k| unsafe { base.add(k).read() }))
    }

    /// Checks the pool's reachable words, then its hash, after an operation: `-` means
    /// unchanged since the last check.
    fn check(&mut self, field: &str, line: usize) {
        self.check_reachable(line);
        let want = if field == "-" { self.hash } else { hex(field) };
        let got = self.pool_hash();
        assert_eq!(
            got, want,
            "traces.txt:{line}: trace {} op {}: the pool's hash",
            self.id, self.op
        );
        self.hash = got;
    }
}

/// The index of `va`'s entry in its table at `level` (kwemu's numbering, 3 the root).
fn entry_index(va: u64, level: u32) -> u64 {
    va >> (12 + 9 * level) & 511
}

/// Whether the walk for `va` loads its root entry: the root table lies inside the memory.
fn root_loads(m: &GuestView, pgd: u64, va: u64) -> bool {
    va >> 48 == 0
        && pgd
            .checked_add(entry_index(va, 3) * 8)
            .and_then(|a| m.load_u64(a))
            .is_some()
}

/// The tables the walk for `va` reaches through table entries, read from the memory as
/// `leaf_entry` reads it: the level-2 table first, the leaf table last.
fn tables_below_root(m: &GuestView, pgd: u64, va: u64) -> Vec<u64> {
    let mut tables = Vec::new();
    if va >> 48 != 0 {
        return tables;
    }
    let mut table = pgd;
    for level in (1..=3).rev() {
        let Some(e) = table
            .checked_add(entry_index(va, level) * 8)
            .and_then(|a| m.load_u64(a))
        else {
            break;
        };
        // V clear, or R, W or X set: not a table entry, so the walk stops.
        if e & 1 == 0 || e & 0b1110 != 0 {
            break;
        }
        table = (e >> 10 & ((1 << 44) - 1)) << 12;
        tables.push(table);
    }
    tables
}

/// The traces made by hand, one per path of the pool.
const TRACE_PATHS: [&str; 6] = [
    "drop",
    "relevel",
    "upgrade",
    "group-exec",
    "clear-tree",
    "clear-empty",
];

/// Replays `traces.txt` against a real `Shadow`: after each operation, what it returns, the pool
/// invariant on the words reachable from the root, and the hash of every pool word.
#[test]
fn wall_trace_vectors() {
    assert!(
        TRACES.starts_with("# format 2 kind traces "),
        "traces.txt: unknown header"
    );
    let mut run: Option<Run> = None;
    let mut names = BTreeSet::new();
    let mut tags: BTreeMap<String, usize> = BTreeMap::new();
    let (mut traces, mut writes, mut outside, mut in_pool) = (0, 0, 0, 0);
    let (mut pending_asid, mut pending_vm) = (0, 0);
    let (mut states, mut with_leaf, mut would) = (0, 0, 0);
    for (line, fields) in vector_lines(TRACES) {
        if let [
            "trace",
            id,
            name,
            pages,
            pool_ipa,
            len,
            pgd,
            groups,
            seed,
            memhash,
            hash,
        ] = fields.as_slice()
        {
            let num = |s: &str| -> u64 {
                s.parse()
                    .unwrap_or_else(|e| panic!("traces.txt:{line}: {s:?}: {e}"))
            };
            let (pages, pool_ipa, len) = (num(pages), hex(pool_ipa), hex(len));
            let mut mem = Mem::new(len);
            let zone = Zone {
                seed: hex(seed),
                groups: num(groups),
                len_pages: len / 4096,
                pool_ipa,
                pool_pages: pages,
            };
            let zone_words = 4 * zone.groups * 512;
            for k in 0..zone_words {
                mem.set(k * 8, zone.word(k * 8));
            }
            assert_eq!(
                fnv1a64((0..zone_words).map(|k| zone.word(k * 8))),
                hex(memhash),
                "traces.txt:{line}: trace {id}: the memory's tables"
            );
            let pool = Mem::new(pages * 4096);
            // SAFETY: the pool lives in `Run` beside the Shadow, and only this Shadow writes it.
            let shadow = unsafe { Shadow::new(pool.base, pool_ipa, pool.len as usize) };
            assert_eq!(
                shadow.root_ipa(),
                pool_ipa,
                "traces.txt:{line}: the shadow's root is the pool's first page"
            );
            let mut r = Run {
                id: num(id) as usize,
                op: 0,
                pgd: hex(pgd),
                hash: 0,
                shadow,
                pool,
                pool_ipa,
                mem,
                states: 0,
                with_leaf: 0,
            };
            r.check(hash, line);
            if let Some(done) = run.replace(r) {
                states += done.states;
                with_leaf += done.with_leaf;
            }
            names.insert(name.to_string());
            traces += 1;
            continue;
        }
        let r = run
            .as_mut()
            .unwrap_or_else(|| panic!("traces.txt:{line}: an operation before any trace"));
        r.op += 1;
        let (id, op) = (r.id, r.op);
        let at = format!("traces.txt:{line}: trace {id} op {op}");
        let m = r.mem.view();
        match fields.as_slice() {
            ["fill", tag, va, a, relevel, want, hash] => {
                let va = hex(va);
                let relevel = flag(relevel);
                assert_eq!(r.shadow.would_relevel(va), relevel, "{at}: would_relevel");
                would += usize::from(relevel);
                // Only fills whose root entry loads: a root past the memory's end would count
                // every fill of its trace.
                if root_loads(&m, r.pgd, va)
                    && leaf_entry(&m, r.pgd, va).is_none()
                    && outside_memory(&m, r.pgd, va)
                {
                    outside += 1;
                }
                let pool = r.pool_ipa..r.pool_ipa + r.pool.len;
                if tables_below_root(&m, r.pgd, va)
                    .iter()
                    .any(|t| pool.contains(t))
                {
                    in_pool += 1;
                }
                let got = r.shadow.fill(&m, r.pgd, va, access(a));
                assert_eq!(fill_text(got), *want, "{at}: fill");
                r.check(hash, line);
                *tags.entry(format!("fill/{tag}")).or_default() += 1;
            }
            ["write", tag, pa, w] => {
                r.mem.set(hex(pa), hex(w));
                writes += 1;
                *tags.entry(format!("write/{tag}")).or_default() += 1;
            }
            ["clear", tag, start, end, want, hash] => {
                let got = r.shadow.clear_range(hex(start), hex(end));
                assert_eq!(tlb_text(&got), *want, "{at}: clear_range");
                r.check(hash, line);
                *tags.entry(format!("clear/{tag}")).or_default() += 1;
            }
            ["clearall", _, want, hash] => {
                assert_eq!(tlb_text(&r.shadow.clear_all()), *want, "{at}: clear_all");
                r.check(hash, line);
            }
            ["pending", _, want, hash] => {
                let got = r.shadow.take_pending();
                assert_eq!(tlb_text(&got), *want, "{at}: take_pending");
                r.check(hash, line);
                pending_asid += usize::from(got == TlbOp::Asid);
                pending_vm += usize::from(got == TlbOp::Vm);
            }
            ["batched", _, want, hash] => {
                let n: u64 = want
                    .parse()
                    .unwrap_or_else(|e| panic!("{at}: {want:?}: {e}"));
                assert_eq!(r.shadow.take_batched(), n, "{at}: take_batched");
                r.check(hash, line);
            }
            _ => panic!("{at}: not a trace operation: {fields:?}"),
        }
    }
    if let Some(done) = &run {
        states += done.states;
        with_leaf += done.with_leaf;
    }
    println!(
        "traces.txt: {traces} traces, {states} pool states checked ({with_leaf} with a leaf), {writes} writes, {outside} fills with a table outside the memory, {in_pool} with a table in the pool's IPA range, pending asid {pending_asid}, vm {pending_vm}; tags {tags:?}"
    );
    for name in TRACE_PATHS {
        assert!(names.contains(name), "traces.txt: no {name} trace");
    }
    assert_eq!(traces, TRACE_PATHS.len() + 320, "traces.txt: trace count");
    // Drops and re-levels really happen (take_pending gives Asid only after a drop, Vm only
    // after a re-level), the kernel's tables change between operations, and fills meet tables
    // outside the memory and in the pool's IPA range, counted from the memory each fill read.
    assert!(
        pending_asid >= 50,
        "traces.txt: {pending_asid} Asid results from drops"
    );
    assert!(
        pending_vm >= 50,
        "traces.txt: {pending_vm} Vm results from re-levels"
    );
    for tag in ["fill/drop", "fill/relevel"] {
        let n = tags.get(tag).copied().unwrap_or(0);
        assert!(n >= 50, "traces.txt: {n} fills tagged {tag}");
    }
    assert!(writes >= 500, "traces.txt: {writes} write operations");
    assert!(would >= 50, "traces.txt: {would} fills that would re-level");
    assert!(
        outside >= 100,
        "traces.txt: {outside} fills whose walk met a table outside the memory"
    );
    assert!(
        in_pool >= 50,
        "traces.txt: {in_pool} fills whose walk met a table in the pool's IPA range"
    );
    // The pool invariant was checked at each trace's start and after each operation but a write,
    // many of those states with leaves and tables below the root.
    assert!(states >= 30_000, "traces.txt: {states} pool states checked");
    assert!(
        with_leaf >= 15_000,
        "traces.txt: {with_leaf} pool states checked with a leaf"
    );
}
