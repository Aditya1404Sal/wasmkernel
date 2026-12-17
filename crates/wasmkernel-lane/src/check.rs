// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Check mode (design 6.6): at every `run` entry, the whole shadow against the kernel's tables.
//! A mismatch is confirmed when it is still there at the next entry with an empty interrupt word
//! (a remote change may be in flight), or at once with one CPU; each one counts and logs once.

use std::collections::HashSet;
use std::sync::atomic::Ordering;

use crate::engine::Counters;
use crate::guestmem::GuestView;
use crate::shadow::{Mismatch, Shadow};

/// A mismatch by address and the shadow's descriptor: the same entry from one entry to the next.
type Key = (u64, u64);

fn key(m: &Mismatch) -> Key {
    (m.va, m.shadow)
}

/// One CPU's check-mode state.
#[derive(Default)]
pub(crate) struct Check {
    /// Found at the last entry, not confirmed yet.
    suspects: HashSet<Key>,
    /// Confirmed and still there: counted and logged already.
    confirmed: HashSet<Key>,
}

impl Check {
    /// Compares the shadow with the kernel's tables at `pgd`; counts and logs each mismatch newly
    /// confirmed. `word_empty`: the CPU's interrupt word is clear; `one_cpu`: the machine has one.
    pub(crate) fn at_entry(
        &mut self,
        shadow: &Shadow,
        m: &GuestView,
        pgd: u64,
        word_empty: bool,
        one_cpu: bool,
        c: &Counters,
    ) {
        for x in self.confirm(shadow.compare(m, pgd), word_empty, one_cpu) {
            c.check_mismatches.fetch_add(1, Ordering::Relaxed);
            eprintln!("[host] native lane: check: {}", detail(&x));
        }
    }

    /// This entry's mismatches in, the newly confirmed ones out.
    fn confirm(&mut self, found: Vec<Mismatch>, word_empty: bool, one_cpu: bool) -> Vec<Mismatch> {
        let mut new = Vec::new();
        let (mut suspects, mut confirmed) = (HashSet::new(), HashSet::new());
        for x in found {
            let k = key(&x);
            if self.confirmed.contains(&k) {
                confirmed.insert(k);
            } else if one_cpu || (word_empty && self.suspects.contains(&k)) {
                confirmed.insert(k);
                new.push(x);
            } else {
                suspects.insert(k);
            }
        }
        // A mismatch gone since is forgotten: if it comes back, it counts again.
        (self.suspects, self.confirmed) = (suspects, confirmed);
        new
    }
}

/// The log line's detail: the address, the shadow's leaf, the leaf the kernel's tables allow.
fn detail(x: &Mismatch) -> String {
    let kernel = match x.kernel {
        Some(k) => format!("0x{k:x}"),
        None => "nothing".to_string(),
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
            kernel: None,
        }
    }

    #[test]
    fn one_cpu_confirms_at_once_and_once() {
        let mut c = Check::default();
        let a = mm(0x1000, 0x4c3);
        // The interrupt word does not matter with one CPU: no remote change can be in flight.
        assert_eq!(c.confirm(vec![a], false, true), [a]);
        assert_eq!(c.confirm(vec![a], true, true), []);
        assert_eq!(c.confirm(vec![], true, true), []);
        assert_eq!(
            c.confirm(vec![a], true, true),
            [a],
            "back again: counted again"
        );
    }

    #[test]
    fn more_cpus_confirm_at_the_next_entry_with_an_empty_word() {
        let mut c = Check::default();
        let (a, b) = (mm(0x1000, 0x4c3), mm(0x2000, 0x4c3));
        assert_eq!(c.confirm(vec![a], true, false), [], "maybe in flight");
        // The word is set: the shootdown may still be on its way.
        assert_eq!(c.confirm(vec![a, b], false, false), []);
        assert_eq!(c.confirm(vec![a, b], true, false), [a, b]);
        assert_eq!(c.confirm(vec![a, b], true, false), []);
    }

    #[test]
    fn a_mismatch_gone_or_changed_at_the_next_entry_is_not_confirmed() {
        let mut c = Check::default();
        let a = mm(0x1000, 0x4c3);
        assert_eq!(c.confirm(vec![a], true, false), []);
        assert_eq!(c.confirm(vec![], true, false), [], "the flush came");
        assert_eq!(c.confirm(vec![a], true, false), [], "a new suspect");
        let changed = mm(0x1000, 0x443);
        assert_eq!(
            c.confirm(vec![changed], true, false),
            [],
            "another descriptor"
        );
        assert_eq!(c.confirm(vec![changed], true, false), [changed]);
    }

    #[test]
    fn the_detail_names_the_address_and_both_sides() {
        let x = Mismatch {
            va: 0x80_0000,
            shadow: 0x0060_0000_0040_0743,
            kernel: Some(0x0060_0000_0040_07c3),
        };
        assert_eq!(
            detail(&x),
            "va 0x800000: the shadow maps 0x60000000400743, the kernel's tables allow 0x600000004007c3"
        );
        assert!(detail(&mm(0x1000, 0x4c3)).ends_with("allow nothing"));
    }
}
