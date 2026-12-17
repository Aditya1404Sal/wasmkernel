// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Check mode (design 6.6): the shadow is checked as a TLB against the kernel's tables, so a
//! flush the kernel defers is not a mismatch.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

use crate::contract::AccessKind;
use crate::engine::Counters;
use crate::guestmem::GuestView;
use crate::shadow::{Mismatch, Shadow, Walk};

/// A suspect no flush covered for this long, over this many entries, is reported stale.
const STALE_AFTER: Duration = Duration::from_secs(1);
const STALE_ENTRIES: u32 = 2;
const PAGE_SHIFT: u32 = 12;

/// A mismatch by address and the shadow's descriptor: the same entry from one entry to the next.
type Key = (u64, u64);

fn key(m: &Mismatch) -> Key {
    (m.va, m.shadow)
}

/// A leaf allowing more than its PTE now, which a deferred flush may still be on its way to.
struct Suspect {
    since: Instant,
    entries: u32,
    stale: bool,
}

/// One CPU's check-mode state.
#[derive(Default)]
pub(crate) struct Check {
    /// Flushes this shadow applied since the last entry: page ranges, or all of it.
    flushed: Vec<(u64, u64)>,
    flushed_all: bool,
    suspects: HashMap<Key, Suspect>,
    /// Confirmed and still there: counted and logged already.
    confirmed: HashSet<Key>,
}

impl Check {
    /// This shadow cleared `start..end`, or everything when `end` is 0.
    pub(crate) fn flushed(&mut self, start: u64, end: u64) {
        if end == 0 {
            self.flushed_all = true;
        } else {
            self.flushed.push((start, end));
        }
    }

    /// (a): each leaf the last fill wrote, against the kernel's tables; confirmed at once.
    pub(crate) fn after_fill(
        &mut self,
        shadow: &mut Shadow,
        m: &GuestView,
        pgd: u64,
        c: &Counters,
    ) {
        for x in shadow.check_fills(m, pgd) {
            if let Some(line) = self.confirm(&x, c) {
                eprintln!("{line}");
            }
        }
    }

    /// (b), (c) at a run entry, after the kernel's flushes and before any fill.
    pub(crate) fn at_entry(&mut self, shadow: &Shadow, m: &GuestView, pgd: u64, c: &Counters) {
        for line in self.judge(shadow.compare(m, pgd), Instant::now(), c) {
            eprintln!("{line}");
        }
    }

    #[cfg(any(test, feature = "test-hooks"))]
    pub(crate) fn suspects(&self) -> usize {
        self.suspects.len()
    }

    /// A flush since the last entry covered `va`'s page.
    fn covered(&self, va: u64) -> bool {
        let page = va >> PAGE_SHIFT;
        self.flushed_all
            || self
                .flushed
                .iter()
                .any(|&(s, e)| e > s && (s >> PAGE_SHIFT..=(e - 1) >> PAGE_SHIFT).contains(&page))
    }

    /// Counts a confirmed mismatch once; the log line, if it is new.
    fn confirm(&mut self, x: &Mismatch, c: &Counters) -> Option<String> {
        if !self.confirmed.insert(key(x)) {
            return None;
        }
        c.check_mismatches.fetch_add(1, Ordering::Relaxed);
        Some(format!("[host] native lane: check: {}", detail(x)))
    }

    /// This entry's mismatches: confirmed if a flush covered them since the last entry, else
    /// suspects. Returns the lines to log.
    fn judge(&mut self, found: Vec<Mismatch>, now: Instant, c: &Counters) -> Vec<String> {
        let mut lines = Vec::new();
        // A mismatch gone since is forgotten: if it comes back, it counts again.
        let mut suspects = std::mem::take(&mut self.suspects);
        let confirmed = std::mem::take(&mut self.confirmed);
        for x in found {
            let k = key(&x);
            if confirmed.contains(&k) {
                self.confirmed.insert(k);
            } else if self.covered(x.va) {
                lines.extend(self.confirm(&x, c));
            } else {
                let mut s = suspects.remove(&k).unwrap_or(Suspect {
                    since: now,
                    entries: 0,
                    stale: false,
                });
                s.entries += 1;
                let due = s.entries >= STALE_ENTRIES
                    && now.saturating_duration_since(s.since) >= STALE_AFTER;
                if due && !s.stale {
                    s.stale = true;
                    c.check_stale.fetch_add(1, Ordering::Relaxed);
                    lines.push(format!("[host] native lane: check: stale {}", detail(&x)));
                }
                self.suspects.insert(k, s);
            }
        }
        self.flushed.clear();
        self.flushed_all = false;
        lines
    }
}

/// The log line's detail: the address, the shadow's leaf, and the EL0 rights and page the
/// kernel's tables allow.
fn detail(x: &Mismatch) -> String {
    let kernel = match x.kernel {
        w @ Walk::Leaf { pa, .. } => {
            let right = |a, c| if w.allows(a) { c } else { '-' };
            format!(
                "{}{}{} on 0x{pa:x}",
                right(AccessKind::Read, 'r'),
                right(AccessKind::Write, 'w'),
                right(AccessKind::Exec, 'x')
            )
        }
        Walk::Fault => "nothing".to_string(),
    };
    format!(
        "va 0x{:x}: the shadow maps 0x{:x}, the kernel's tables allow {kernel}",
        x.va, x.shadow
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mm(va: u64, shadow: u64) -> Mismatch {
        Mismatch {
            va,
            shadow,
            kernel: Walk::Fault,
        }
    }

    fn counts(c: &Counters) -> (u64, u64) {
        (
            c.check_mismatches.load(Ordering::Relaxed),
            c.check_stale.load(Ordering::Relaxed),
        )
    }

    #[test]
    fn a_deferred_flush_leaves_a_suspect_not_a_mismatch() {
        let (mut k, c, t) = (Check::default(), Counters::default(), Instant::now());
        let a = mm(0x80_0000, 0x4c3);
        for n in 1..=3 {
            assert!(k.judge(vec![a], t, &c).is_empty());
            assert_eq!(k.suspects(), 1, "entry {n}");
        }
        // The covering flush came and the leaf went with it.
        k.flushed(0x80_0000, 0x80_1000);
        assert!(k.judge(vec![], t, &c).is_empty());
        assert_eq!((counts(&c), k.suspects()), ((0, 0), 0));
    }

    #[test]
    fn a_leaf_still_there_after_a_covering_flush_is_confirmed_once() {
        let (mut k, c, t) = (Check::default(), Counters::default(), Instant::now());
        let (a, b) = (mm(0x80_0000, 0x4c3), mm(0x90_0000, 0x4c3));
        assert!(k.judge(vec![a, b], t, &c).is_empty());
        // A range that ends inside a's page, and one of other pages.
        k.flushed(0x7f_f000, 0x80_0001);
        k.flushed(0xa0_0000, 0xa1_0000);
        let lines = k.judge(vec![a, b], t, &c);
        assert_eq!(lines.len(), 1, "{lines:?}");
        assert!(lines[0].starts_with("[host] native lane: check: va 0x800000:"));
        assert_eq!(
            (counts(&c), k.suspects()),
            ((1, 0), 1),
            "b is still a suspect"
        );
        assert!(k.judge(vec![a, b], t, &c).is_empty(), "counted once");
        assert_eq!(counts(&c), (1, 0));
        // Gone, then back after another covering flush: counted again.
        assert!(k.judge(vec![b], t, &c).is_empty());
        k.flushed(0x80_0000, 0x80_1000);
        assert_eq!(k.judge(vec![a, b], t, &c).len(), 1);
        assert_eq!(counts(&c), (2, 0));
    }

    #[test]
    fn a_flush_of_everything_covers_every_leaf_for_one_entry() {
        let (mut k, c, t) = (Check::default(), Counters::default(), Instant::now());
        k.flushed(0, 0);
        let lines = k.judge(vec![mm(0x1000, 0x4c3), mm(0x7f_0000_0000, 0x4c3)], t, &c);
        assert_eq!((lines.len(), counts(&c)), (2, (2, 0)));
        assert!(k.judge(vec![mm(0x2000, 0x4c3)], t, &c).is_empty());
        assert_eq!(k.suspects(), 1);
    }

    #[test]
    fn a_fill_mismatch_is_counted_once_while_it_stays() {
        let (mut k, c, t) = (Check::default(), Counters::default(), Instant::now());
        let a = mm(0x80_0000, 0x4c3);
        assert!(k.confirm(&a, &c).is_some());
        assert!(k.confirm(&a, &c).is_none());
        assert!(
            k.judge(vec![a], t, &c).is_empty(),
            "the next entry sees it again"
        );
        assert_eq!((counts(&c), k.suspects()), ((1, 0), 0));
    }

    #[test]
    fn an_unflushed_suspect_is_reported_stale() {
        let (mut k, c, t0) = (Check::default(), Counters::default(), Instant::now());
        let a = mm(0x80_0000, 0x4c3);
        let at = |ms: u64| t0 + Duration::from_millis(ms);
        assert!(k.judge(vec![a], at(0), &c).is_empty());
        assert!(k.judge(vec![a], at(999), &c).is_empty(), "under 1 s");
        let lines = k.judge(vec![a], at(1000), &c);
        assert_eq!(
            lines,
            [
                "[host] native lane: check: stale va 0x800000: the shadow maps 0x4c3, the kernel's tables allow nothing"
            ]
        );
        assert!(k.judge(vec![a], at(5000), &c).is_empty(), "reported once");
        assert_eq!((counts(&c), k.suspects()), ((0, 1), 1));
        // One entry, however late, is not enough.
        let b = mm(0x90_0000, 0x4c3);
        assert!(k.judge(vec![a, b], at(9000), &c).is_empty());
        assert_eq!(counts(&c), (0, 1));
    }

    #[test]
    fn the_detail_names_the_address_and_both_sides() {
        // EL0 read-write where the kernel's leaf has W but not D.
        let x = Mismatch {
            va: 0x80_0000,
            shadow: 0x0060_0000_0040_0743,
            kernel: Walk::Leaf {
                pa: 0x40_0000,
                r: true,
                w: true,
                x: false,
                d: false,
            },
        };
        assert_eq!(
            detail(&x),
            "va 0x800000: the shadow maps 0x60000000400743, the kernel's tables allow r-- on 0x400000"
        );
        assert!(detail(&mm(0x1000, 0x4c3)).ends_with("allow nothing"));
    }
}
