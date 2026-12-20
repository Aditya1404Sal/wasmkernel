// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Code-generating guests: code the kernel writes reaches instruction fetch through
//! the stub's cache maintenance over every page an exec fill maps, before the next ERET.

use crate::layout::{CACHE_DC_CVAU, CACHE_IC_IVAU, MAX_ICACHE_RANGES};

const PAGE: u64 = 4096;
/// CTR_EL0.IDC: no DC CVAU is needed for instruction-to-data coherence.
const CTR_IDC: u64 = 1 << 28;
/// CTR_EL0.DIC: no IC IVAU is needed.
const CTR_DIC: u64 = 1 << 29;

/// The stub's maintenance per queued page for a host CPU whose CTR_EL0 is `ctr`.
pub(crate) fn cache_ops(ctr: u64) -> u64 {
    let mut ops = 0;
    if ctr & CTR_IDC == 0 {
        ops |= CACHE_DC_CVAU;
    }
    if ctr & CTR_DIC == 0 {
        ops |= CACHE_IC_IVAU;
    }
    ops
}

/// Pages whose new exec leaves need cache maintenance before the next entry.
pub(crate) struct CodePages {
    /// `cache_ops` of the host: with none, nothing is queued.
    ops: u64,
    pages: Vec<u64>,
}

impl CodePages {
    pub(crate) fn new(ops: u64) -> CodePages {
        CodePages {
            ops,
            pages: Vec::new(),
        }
    }

    /// An exec fill mapped `va`'s page.
    pub(crate) fn push(&mut self, va: u64) {
        if self.ops != 0 {
            self.pages.push(va & !(PAGE - 1));
        }
    }

    /// The queued pages still `mapped` (the stub may touch only those): up to `room` (at most
    /// `MAX_ICACHE_RANGES`) to clean at this entry, then the rest, whose leaves the caller must
    /// clear.
    pub(crate) fn take(
        &mut self,
        room: usize,
        mapped: impl Fn(u64) -> bool,
    ) -> (Vec<u64>, Vec<u64>) {
        let mut clean = std::mem::take(&mut self.pages);
        clean.sort_unstable();
        clean.dedup();
        // A page flushed since its fill needs nothing.
        clean.retain(|&va| mapped(va));
        let rest = clean.split_off(clean.len().min(room.min(MAX_ICACHE_RANGES)));
        (clean, rest)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cache_ops_follow_idc_and_dic() {
        // This Mac's CTR_EL0: IDC = 1, DIC = 0.
        assert_eq!(cache_ops(0x9_9444_c004), CACHE_IC_IVAU);
        assert_eq!(cache_ops(0x8444_c004), CACHE_DC_CVAU | CACHE_IC_IVAU);
        assert_eq!(cache_ops(0x8444_c004 | CTR_DIC), CACHE_DC_CVAU);
        assert_eq!(cache_ops(0x8444_c004 | CTR_IDC | CTR_DIC), 0);
    }

    #[test]
    fn a_host_needing_no_maintenance_queues_nothing() {
        let mut c = CodePages::new(0);
        c.push(0x40_0000);
        assert!(c.pages.is_empty());
        let mut c = CodePages::new(CACHE_IC_IVAU);
        c.push(0x40_0123);
        assert_eq!(c.pages, [0x40_0000]);
    }

    #[test]
    fn take_keeps_mapped_pages_and_hands_back_the_overflow() {
        let mut c = CodePages::new(CACHE_IC_IVAU);
        for n in (0..12).rev() {
            c.push(n * PAGE);
        }
        c.push(3 * PAGE);
        let (clean, rest) = c.take(MAX_ICACHE_RANGES, |va| va != 5 * PAGE);
        assert_eq!(clean, [0, 1, 2, 3, 4, 6, 7, 8].map(|n| n * PAGE));
        assert_eq!(rest, [9, 10, 11].map(|n| n * PAGE));
        assert_eq!(
            c.take(MAX_ICACHE_RANGES, |_| true),
            (vec![], vec![]),
            "nothing waits"
        );
        // Ranges an earlier entry left take room: the rest waits for its leaves to come back.
        for n in 0..4 {
            c.push(n * PAGE);
        }
        let (clean, rest) = c.take(3, |_| true);
        assert_eq!((clean.len(), rest.len()), (3, 1));
    }
}
