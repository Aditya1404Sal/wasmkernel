// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The per-vCPU data page the EL1 stub and the host share, and the host-only region's slots.

use std::mem::offset_of;

/// Pending TLB operand pages per exit.
pub(crate) const MAX_TLBI_PAGES: usize = 32;
/// Pending icache-clean ranges per entry.
pub(crate) const MAX_ICACHE_RANGES: usize = 8;
/// The stub's stack inside the data page.
pub(crate) const STACK_BYTES: usize = 2784;
/// `cache_ops` bits: the maintenance the stub runs over each icache range.
pub(crate) const CACHE_DC_CVAU: u64 = 1 << 0;
pub(crate) const CACHE_IC_IVAU: u64 = 1 << 1;

/// One vCPU's data page: the save area, the host's orders to the stub, and the stub's stack.
#[repr(C, align(16))]
pub(crate) struct DataPage {
    pub x: [u64; 31],
    pub sp_el0: u64,
    pub elr: u64,
    pub spsr: u64,
    pub esr: u64,
    pub far: u64,
    pub fpcr: u64,
    pub fpsr: u64,
    pub tpidr_el0: u64,
    pub pad0: u64,
    pub v: [u128; 32],
    /// Why the stub left EL0.
    pub reason: u64,
    /// The ring's state word (`ring.rs`), in the reason's cache line.
    pub ring_state: u64,
    /// The stub's spin for an answer, in counter ticks; 0: exit mode, the stub never posts.
    pub ring_spin: u64,
    /// TLBI-by-page operand count; above `MAX_TLBI_PAGES` the stub flushes by ASID.
    pub tlbi_count: u64,
    pub tlbi_pages: [u64; MAX_TLBI_PAGES],
    pub asid_flush: u64,
    pub icache_count: u64,
    /// Start and length of each range to clean.
    pub icache_ranges: [[u64; 2]; MAX_ICACHE_RANGES],
    pub ttbr0: u64,
    /// Slice deadline for CNTV_CVAL.
    pub cval: u64,
    pub ctr_el0: u64,
    /// TLBI ASIDE1 on this core before the next ERET: this vCPU of the CPU becomes the active one.
    pub local_flush: u64,
    /// TLBI VMALLE1IS before anything else: a re-levelled pool's pages changed table level.
    pub vm_flush: u64,
    /// `CACHE_*` bits, set with the vCPU from the host's CTR_EL0.
    pub cache_ops: u64,
    pub stack: [u8; STACK_BYTES],
}

pub(crate) const OFF_X: usize = offset_of!(DataPage, x);
pub(crate) const OFF_SP_EL0: usize = offset_of!(DataPage, sp_el0);
pub(crate) const OFF_ELR: usize = offset_of!(DataPage, elr);
pub(crate) const OFF_SPSR: usize = offset_of!(DataPage, spsr);
pub(crate) const OFF_ESR: usize = offset_of!(DataPage, esr);
pub(crate) const OFF_FAR: usize = offset_of!(DataPage, far);
pub(crate) const OFF_FPCR: usize = offset_of!(DataPage, fpcr);
pub(crate) const OFF_FPSR: usize = offset_of!(DataPage, fpsr);
pub(crate) const OFF_TPIDR_EL0: usize = offset_of!(DataPage, tpidr_el0);
pub(crate) const OFF_V: usize = offset_of!(DataPage, v);
pub(crate) const OFF_REASON: usize = offset_of!(DataPage, reason);
pub(crate) const OFF_RING_STATE: usize = offset_of!(DataPage, ring_state);
pub(crate) const OFF_RING_SPIN: usize = offset_of!(DataPage, ring_spin);
pub(crate) const OFF_TLBI_COUNT: usize = offset_of!(DataPage, tlbi_count);
pub(crate) const OFF_TLBI_PAGES: usize = offset_of!(DataPage, tlbi_pages);
pub(crate) const OFF_ASID_FLUSH: usize = offset_of!(DataPage, asid_flush);
pub(crate) const OFF_ICACHE_COUNT: usize = offset_of!(DataPage, icache_count);
pub(crate) const OFF_ICACHE_RANGES: usize = offset_of!(DataPage, icache_ranges);
#[cfg(test)]
pub(crate) const OFF_TTBR0: usize = offset_of!(DataPage, ttbr0);
pub(crate) const OFF_CVAL: usize = offset_of!(DataPage, cval);
pub(crate) const OFF_CTR_EL0: usize = offset_of!(DataPage, ctr_el0);
pub(crate) const OFF_LOCAL_FLUSH: usize = offset_of!(DataPage, local_flush);
pub(crate) const OFF_VM_FLUSH: usize = offset_of!(DataPage, vm_flush);
pub(crate) const OFF_CACHE_OPS: usize = offset_of!(DataPage, cache_ops);
pub(crate) const OFF_STACK: usize = offset_of!(DataPage, stack);

/// Stage 2 maps 16 KiB units only (Hypervisor.framework on Apple Silicon).
pub(crate) const UNIT: u64 = 16 * 1024;
/// Start of the host-only region in the VM's IPA space.
pub(crate) const HOST_IPA: u64 = 1 << 32;
/// The VM's IPA size is 36 bits.
#[cfg(test)]
pub(crate) const IPA_LIMIT: u64 = 1 << 36;
/// Most vCPUs one VM holds (tests/facts.rs prints this Mac's `hv_vm_get_max_vcpu_count`).
pub(crate) const MAX_VCPUS: usize = 64;
/// Shadow pool reserved per vCPU.
pub(crate) const POOL_LEN: u64 = 32 << 20;

/// The length check stage 2 and the shadow need of the wasm memory; `Err` says why not.
pub(crate) fn memory_len(len: u64) -> Result<(), &'static str> {
    if len == 0 || !len.is_multiple_of(UNIT) {
        return Err("is not a whole number of 16 KiB units");
    }
    // Shadow leaves map below `len`, so they never reach the host-only region.
    if len > HOST_IPA {
        return Err("is larger than 4 GiB");
    }
    Ok(())
}

/// What the guest's stage 2 grants on a slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Rights {
    Rx,
    Ro,
    Rw,
}

/// One 16 KiB-aligned piece of the host-only region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Slot {
    pub ipa: u64,
    pub len: u64,
    pub rights: Rights,
}

/// Slots of the host-only region: stub, EL1 tables, then every data page, then every pool.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HostLayout {
    vcpus: usize,
}

impl HostLayout {
    /// `None` when `vcpus` is 0 or above `MAX_VCPUS`.
    pub(crate) fn new(vcpus: usize) -> Option<Self> {
        (1..=MAX_VCPUS).contains(&vcpus).then_some(Self { vcpus })
    }

    pub(crate) fn stub(&self) -> Slot {
        Slot {
            ipa: HOST_IPA,
            len: UNIT,
            rights: Rights::Rx,
        }
    }

    /// Four 4 KiB TTBR1 tables, padded to one unit.
    pub(crate) fn tables(&self) -> Slot {
        Slot {
            ipa: HOST_IPA + UNIT,
            len: UNIT,
            rights: Rights::Ro,
        }
    }

    pub(crate) fn data(&self, cpu: usize) -> Option<Slot> {
        (cpu < self.vcpus).then(|| Slot {
            ipa: HOST_IPA + 2 * UNIT + cpu as u64 * UNIT,
            len: UNIT,
            rights: Rights::Rw,
        })
    }

    pub(crate) fn pool(&self, cpu: usize) -> Option<Slot> {
        (cpu < self.vcpus).then(|| Slot {
            ipa: HOST_IPA + (2 + self.vcpus as u64) * UNIT + cpu as u64 * POOL_LEN,
            len: POOL_LEN,
            rights: Rights::Ro,
        })
    }

    /// Bytes from `HOST_IPA` to the end of the last pool.
    pub(crate) fn total_len(&self) -> u64 {
        (2 + self.vcpus as u64) * UNIT + self.vcpus as u64 * POOL_LEN
    }

    pub(crate) fn slots(&self) -> Vec<Slot> {
        let mut v = vec![self.stub(), self.tables()];
        v.extend((0..self.vcpus).filter_map(|c| self.data(c)));
        v.extend((0..self.vcpus).filter_map(|c| self.pool(c)));
        v
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_fits_one_page_and_offsets_are_stable() {
        assert!(size_of::<DataPage>() <= 4096);
        assert_eq!(size_of::<DataPage>(), 4096);
        assert_eq!(OFF_X, 0);
        assert_eq!(OFF_SP_EL0, 248);
        assert_eq!(OFF_ELR, 256);
        assert_eq!(OFF_SPSR, 264);
        assert_eq!(OFF_ESR, 272);
        assert_eq!(OFF_FAR, 280);
        assert_eq!(OFF_FPCR, 288);
        assert_eq!(OFF_FPSR, 296);
        assert_eq!(OFF_TPIDR_EL0, 304);
        assert_eq!(OFF_V, 320);
        assert_eq!(OFF_REASON, 832);
        assert_eq!(OFF_RING_STATE, 840);
        assert_eq!(OFF_RING_SPIN, 848);
        // The state word shares the reason's 64-byte line.
        assert_eq!(OFF_REASON / 64, OFF_RING_STATE / 64);
        assert_eq!(OFF_TLBI_COUNT, 856);
        assert_eq!(OFF_TLBI_PAGES, 864);
        assert_eq!(OFF_ASID_FLUSH, 1120);
        assert_eq!(OFF_ICACHE_COUNT, 1128);
        assert_eq!(OFF_ICACHE_RANGES, 1136);
        assert_eq!(OFF_TTBR0, 1264);
        assert_eq!(OFF_CVAL, 1272);
        assert_eq!(OFF_CTR_EL0, 1280);
        assert_eq!(OFF_LOCAL_FLUSH, 1288);
        assert_eq!(OFF_VM_FLUSH, 1296);
        assert_eq!(OFF_CACHE_OPS, 1304);
        assert_eq!(OFF_STACK, 1312);
        assert_eq!(OFF_STACK + STACK_BYTES, 4096);
        assert_eq!(align_of::<DataPage>(), 16);
    }

    #[test]
    fn every_slot_is_unit_aligned_and_none_overlap() {
        for n in [1, 2, 16, MAX_VCPUS] {
            let layout = HostLayout::new(n).unwrap();
            let mut slots = layout.slots();
            assert_eq!(slots.len(), 2 + 2 * n);
            for s in &slots {
                assert_eq!(s.ipa % UNIT, 0, "{s:?}");
                assert_eq!(s.len % UNIT, 0, "{s:?}");
                assert!(s.len > 0);
                assert!(s.ipa >= HOST_IPA);
                assert!(s.ipa + s.len <= IPA_LIMIT);
            }
            slots.sort_by_key(|s| s.ipa);
            for w in slots.windows(2) {
                assert!(w[0].ipa + w[0].len <= w[1].ipa, "{:?} {:?}", w[0], w[1]);
            }
            let last = slots.last().unwrap();
            assert_eq!(last.ipa + last.len - HOST_IPA, layout.total_len());
        }
    }

    #[test]
    fn data_page_fits_its_slot_and_rights_match_the_design() {
        let l = HostLayout::new(2).unwrap();
        assert!(size_of::<DataPage>() as u64 <= l.data(0).unwrap().len);
        assert_eq!(l.stub().rights, Rights::Rx);
        assert_eq!(l.tables().rights, Rights::Ro);
        assert_eq!(l.data(1).unwrap().rights, Rights::Rw);
        assert_eq!(l.pool(1).unwrap().rights, Rights::Ro);
        assert_eq!(l.pool(0).unwrap().len, 32 << 20);
        assert!(l.data(2).is_none() && l.pool(2).is_none());
        assert!(HostLayout::new(0).is_none() && HostLayout::new(MAX_VCPUS + 1).is_none());
    }
}
