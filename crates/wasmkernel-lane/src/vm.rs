// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The VM: stage 2 maps the wasm memory at IPA 0 and the host-only region at 4 GiB,
//! nothing else; TTBR1 maps the stub and the data pages for EL1 only.

use std::ffi::c_void;
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};

use crate::Off;
use crate::backend::{Backend, MapFlags, SysReg};
use crate::features::HostCpu;
use crate::guestmem::GuestView;
use crate::hvf::{Hvf, Vcpu};
use crate::layout::{DataPage, HOST_IPA, HostLayout, POOL_LEN, Rights, Slot, UNIT, memory_len};
use crate::stub;
use crate::time::TimeBase;

/// The VM's IPA size (HVF's default).
const IPA_BITS: u32 = 36;
/// TTBR1's range with T1SZ = 16: an EL1 address is the IPA in the upper half.
const UPPER: u64 = 0xffff_0000_0000_0000;
const PAGE: u64 = 4096;
/// Shadow table pages the shadow needs at least: one path of four levels.
const MIN_POOL: usize = 4 * PAGE as usize;

unsafe extern "C" {
    fn sys_icache_invalidate(start: *mut c_void, len: usize);
}

/// The host-only region: one anonymous mapping, touched as used.
struct Region {
    ptr: *mut u8,
    len: usize,
}

impl Region {
    fn new(len: usize) -> Result<Region, Off> {
        // SAFETY: an anonymous private mapping; the result is checked below.
        let p = unsafe {
            libc::mmap(
                ptr::null_mut(),
                len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_ANON | libc::MAP_PRIVATE,
                -1,
                0,
            )
        };
        if p == libc::MAP_FAILED {
            return Err(Off::Failed(format!(
                "cannot reserve the lane's {len}-byte host region"
            )));
        }
        Ok(Region { ptr: p.cast(), len })
    }

    /// The host address of `slot` (an IPA range inside the region).
    fn at(&self, ipa: u64) -> *mut u8 {
        self.ptr.wrapping_add((ipa - HOST_IPA) as usize)
    }

    fn put_u64(&self, ipa: u64, v: u64) {
        debug_assert!(ipa >= HOST_IPA && ipa + 8 <= HOST_IPA + self.len as u64);
        // SAFETY: an aligned word of the region, which no vCPU runs on yet.
        unsafe { self.at(ipa).cast::<u64>().write(v) }
    }
}

// SAFETY: the region is owned memory. The stub page and the tables are written only in `open`;
// each data page and pool is touched only by the one LaneCpu that claimed its CPU.
unsafe impl Send for Region {}
// SAFETY: as above: no two threads use one slot.
unsafe impl Sync for Region {}

impl Drop for Region {
    fn drop(&mut self) {
        // SAFETY: the mapping made in `new`, after the VM that mapped it is gone (Vm's field order).
        unsafe { libc::munmap(self.ptr.cast(), self.len) };
    }
}

/// The checks stage 2 and the shadow need of the wasm memory.
fn check_memory(base: *mut u8, len: usize) -> Result<(), Off> {
    let fail = |why: &str| Err(Off::Failed(format!("lane memory {why}")));
    if base.is_null() || !base.addr().is_multiple_of(UNIT as usize) {
        return fail("is not 16 KiB aligned");
    }
    memory_len(len as u64).or_else(fail)
}

fn stage2(r: Rights) -> MapFlags {
    match r {
        Rights::Rx => MapFlags::READ | MapFlags::EXEC,
        Rights::Ro => MapFlags::READ,
        Rights::Rw => MapFlags::READ | MapFlags::WRITE,
    }
}

/// One stage-2 mapping: guest physical `[ipa, ipa + len)` with `flags`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Stage2Map {
    pub ipa: u64,
    pub len: u64,
    pub flags: MapFlags,
}

/// Everything stage 2 maps for a wasm memory of `len` bytes: the memory at IPA 0, then the
/// host-only slots in `layout`'s order.
pub(crate) fn stage2_maps(len: u64, layout: &HostLayout) -> Vec<Stage2Map> {
    let memory = Stage2Map {
        ipa: 0,
        len,
        flags: MapFlags::READ | MapFlags::WRITE | MapFlags::EXEC,
    };
    std::iter::once(memory)
        .chain(layout.slots().into_iter().map(|s| Stage2Map {
            ipa: s.ipa,
            len: s.len,
            flags: stage2(s.rights),
        }))
        .collect()
}

pub(crate) struct Vm {
    /// Dropped first: hv_vm_destroy before the region is unmapped.
    hvf: Hvf,
    region: Region,
    layout: HostLayout,
    host: HostCpu,
    pool_bytes: usize,
    /// The wasm memory as stage 2 maps it now.
    base: AtomicPtr<u8>,
    len: AtomicU64,
    /// The vtimer offset every vCPU of the machine uses.
    time: Arc<TimeBase>,
}

impl Vm {
    /// `host` stands in for the probe (tests).
    ///
    /// # Safety
    /// `base..base + len` stays mapped and is accessed through raw pointers only until the Vm
    /// is dropped or remapped.
    pub(crate) unsafe fn open(
        base: *mut u8,
        len: usize,
        cpus: u32,
        pool_bytes: usize,
        host: Option<HostCpu>,
    ) -> Result<Vm, Off> {
        let layout = HostLayout::new(cpus as usize)
            .ok_or_else(|| Off::Failed(format!("{cpus} CPUs: the lane takes 1 to 64")))?;
        check_memory(base, len)?;
        if !pool_bytes.is_multiple_of(PAGE as usize)
            || !(MIN_POOL..=POOL_LEN as usize).contains(&pool_bytes)
        {
            return Err(Off::Failed(format!(
                "shadow pool of {pool_bytes} bytes: whole 4 KiB pages, 16 KiB to 32 MiB"
            )));
        }
        let hv = crate::hvf::hv()?;
        let host = match host {
            Some(h) => h,
            None => HostCpu::probe(hv)?,
        };
        host.usable()?;
        let region = Region::new(layout.total_len() as usize)?;
        write_stub(&region, &layout)?;
        write_el1_tables(&region, &layout)?;
        let hvf = Hvf::create_vm(IPA_BITS)?;
        let maps = stage2_maps(len as u64, &layout);
        let (memory, slots) = maps.split_first().expect("the wasm memory comes first");
        // SAFETY: the caller keeps the memory alive and unreferenced (this function's contract).
        unsafe { hvf.map(base, memory.ipa, memory.len as usize, memory.flags) }?;
        for s in slots {
            // SAFETY: the region lives in the Vm, which destroys the VM before unmapping it; the
            // host touches it only through raw pointers.
            unsafe { hvf.map(region.at(s.ipa), s.ipa, s.len as usize, s.flags) }?;
        }
        Ok(Vm {
            hvf,
            region,
            layout,
            host,
            pool_bytes,
            base: AtomicPtr::new(base),
            len: AtomicU64::new(len as u64),
            time: Arc::new(TimeBase::new()),
        })
    }

    /// Maps new memory at IPA 0 in place of the old (JIT reset, 6.10).
    ///
    /// # Safety
    /// As `open`; no vCPU of this VM exists, and the old memory stays alive until this returns.
    pub(crate) unsafe fn remap(&self, base: *mut u8, len: usize) -> Result<(), Off> {
        check_memory(base, len)?;
        // The wasm memory comes first.
        let memory = stage2_maps(len as u64, &self.layout)[0];
        self.hvf.unmap(0, self.len.load(Ordering::Acquire) as usize);
        // SAFETY: as `open`.
        unsafe {
            self.hvf
                .map(base, memory.ipa, memory.len as usize, memory.flags)
        }?;
        self.base.store(base, Ordering::Release);
        self.len.store(len as u64, Ordering::Release);
        Ok(())
    }

    pub(crate) fn hvf(&self) -> &Hvf {
        &self.hvf
    }

    pub(crate) fn host(&self) -> &HostCpu {
        &self.host
    }

    /// TCR_EL1 for an entry that owes a flush of the whole VM: no TTBR0 walk until the stub ran it.
    pub(crate) fn tcr_walks_off(&self) -> u64 {
        tcr(&self.host) | TCR_EPD0
    }

    /// The wasm memory as stage 2 maps it now.
    pub(crate) fn view(&self) -> GuestView {
        let (base, len) = (
            self.base.load(Ordering::Acquire),
            self.len.load(Ordering::Acquire),
        );
        debug_assert!(len <= HOST_IPA, "checked in open and remap");
        // SAFETY: `open` and `remap` require the memory to stay mapped until the next remap,
        // which happens only while no vCPU, and so no view, is in use.
        unsafe { GuestView::new(base, len) }
    }

    pub(crate) fn time(&self) -> &Arc<TimeBase> {
        &self.time
    }

    /// Writes the time map at `dst`; false, with nothing written, unless all 24 bytes lie inside.
    pub(crate) fn time_map(&self, dst: u64, clock_ns: &dyn Fn() -> u64) -> bool {
        let m = self.view();
        if dst.checked_add(24).is_none_or(|end| end > m.len()) {
            return false;
        }
        m.store_bytes(dst, &self.time.map(clock_ns).to_bytes())
    }

    pub(crate) fn pool_bytes(&self) -> usize {
        self.pool_bytes
    }

    /// CPU `index`'s shadow pool: host address and IPA.
    pub(crate) fn pool(&self, index: u32) -> Option<(*mut u8, u64)> {
        let s = self.layout.pool(index as usize)?;
        Some((self.region.at(s.ipa), s.ipa))
    }

    /// CPU `index`'s data page, as the host sees it.
    pub(crate) fn data_page(&self, index: u32) -> Option<*mut DataPage> {
        let s = self.layout.data(index as usize)?;
        Some(self.region.at(s.ipa).cast())
    }

    /// Makes CPU `index`'s vCPU on this thread with the VM's fixed registers and the machine's
    /// vtimer `offset`; it starts in the stub.
    pub(crate) fn make_vcpu(&self, index: u32, ttbr0: u64, offset: u64) -> Result<Vcpu, String> {
        let data = self
            .layout
            .data(index as usize)
            .ok_or_else(|| format!("no data page for CPU {index}"))?;
        let mut v = self.hvf.vcpu_create().map_err(|e| e.to_string())?;
        for (r, val) in self.registers(data, ttbr0) {
            v.set(r, val).map_err(|e| format!("set {r:?}: {e}"))?;
        }
        v.set_vtimer_offset(offset)
            .map_err(|e| format!("hv_vcpu_set_vtimer_offset: {e}"))?;
        Ok(v)
    }

    /// An EL0 exception the hypervisor took (EL0 PMU access on this host) enters the stub's
    /// lower-EL synchronous vector, as a trap to EL1 would. False if the vCPU was not at EL0t.
    pub(crate) fn inject_el0_sync(&self, v: &mut Vcpu, esr: u64) -> Result<bool, String> {
        let get = |v: &Vcpu, r| v.get(r).map_err(|e| format!("get {r:?}: {e}"));
        let cpsr = get(v, SysReg::Pstate)?;
        if cpsr & PSTATE_M != PSTATE_EL0T {
            return Ok(false);
        }
        let pc = get(v, SysReg::Pc)?;
        let vector = UPPER | (self.layout.stub().ipa + stub::EL0_SYNC_VECTOR);
        for (r, val) in [
            (SysReg::ElrEl1, pc),
            (SysReg::SpsrEl1, cpsr),
            (SysReg::EsrEl1, esr),
            (SysReg::Pc, vector),
            (SysReg::Pstate, PSTATE_EL1H_MASKED_PAN),
        ] {
            v.set(r, val).map_err(|e| format!("set {r:?}: {e}"))?;
        }
        Ok(true)
    }

    /// Overwrites one instruction of the stub, as a broken stub page would (tests only).
    #[cfg(test)]
    pub(crate) fn patch_stub(&self, off: usize, insn: u32) {
        let at = self.region.at(self.layout.stub().ipa).wrapping_add(off);
        assert!(off.is_multiple_of(4) && off + 4 <= stub::code().len());
        // SAFETY: an aligned word inside the stub slot; then made coherent for instruction fetches.
        unsafe {
            at.cast::<u32>().write(insn);
            sys_icache_invalidate(at.cast(), 4);
        }
    }

    /// The fixed registers of a vCPU whose data page is `data`, then its entry state.
    fn registers(&self, data: Slot, ttbr0: u64) -> Vec<(SysReg, u64)> {
        fixed_registers(&self.host, &self.layout, data, ttbr0)
    }
}

/// The fixed registers of a vCPU on `h` whose data page is `data` and whose TTBR0_EL1 is
/// `ttbr0`, then its entry state, in the order they are set.
pub(crate) fn fixed_registers(
    h: &HostCpu,
    layout: &HostLayout,
    data: Slot,
    ttbr0: u64,
) -> Vec<(SysReg, u64)> {
    let dp = UPPER | data.ipa;
    vec![
        (SysReg::SctlrEl1, sctlr(h)),
        (SysReg::TcrEl1, tcr(h)),
        (SysReg::MairEl1, MAIR),
        (SysReg::CpacrEl1, CPACR_FPEN),
        (SysReg::CntkctlEl1, CNTKCTL_EL0VCTEN),
        (SysReg::MdscrEl1, MDSCR_TDCC),
        (SysReg::TpidrroEl0, 0),
        (SysReg::CntvCtlEl0, 0),
        (SysReg::Ttbr1El1, layout.tables().ipa),
        (SysReg::Ttbr0El1, ttbr0),
        (SysReg::VbarEl1, UPPER | layout.stub().ipa),
        (SysReg::TpidrEl1, dp),
        (SysReg::SpEl1, dp + 4096),
        (
            SysReg::Pc,
            UPPER | (layout.stub().ipa + stub::entry_offset() as u64),
        ),
        (SysReg::Pstate, PSTATE_EL1H_MASKED_PAN),
    ]
}

// System register fields (Arm ARM D19), each checked against facts.md.
const SCTLR_M: u64 = 1 << 0;
const SCTLR_C: u64 = 1 << 2;
/// RES1 in v8.0: exception exit is context synchronizing.
const SCTLR_EOS: u64 = 1 << 11;
const SCTLR_I: u64 = 1 << 12;
const SCTLR_DZE: u64 = 1 << 14;
/// RES1 in v8.0: EL0 SCXTNUM access traps.
const SCTLR_TSCXT: u64 = 1 << 20;
/// RES1 in v8.0: exception entry is context synchronizing.
const SCTLR_EIS: u64 = 1 << 22;
/// SPAN = 0 sets PAN on exception entry; RES1 without FEAT_PAN.
const SCTLR_SPAN: u64 = 1 << 23;
const SCTLR_UCI: u64 = 1 << 26;
const SCTLR_NTLSMD: u64 = 1 << 28;
const SCTLR_LSMAOE: u64 = 1 << 29;

/// M, C, I; A = SA0 = nAA = UMA = WXN = 0; UCT = nTWI = nTWE = 0 (traps); UCI; DZE per the
/// block; SPAN = 0; PAC, BTI and MTE off (their bits 0).
fn sctlr(h: &HostCpu) -> u64 {
    let mut v = SCTLR_M
        | SCTLR_C
        | SCTLR_I
        | SCTLR_EOS
        | SCTLR_TSCXT
        | SCTLR_EIS
        | SCTLR_UCI
        | SCTLR_NTLSMD
        | SCTLR_LSMAOE;
    if h.dze() {
        v |= SCTLR_DZE;
    }
    if !h.pan {
        v |= SCTLR_SPAN;
    }
    v
}

/// TCR_EL1.EPD0: no TTBR0 walks.
pub(crate) const TCR_EPD0: u64 = 1 << 7;

/// T0SZ = T1SZ = 16, 4 KiB granules, inner shareable write-back walks for both halves, IPS 36
/// bits, AS with 16-bit ASIDs, TBI0 = 1, HA = HD = 0, E0PD1 with FEAT_E0PD.
fn tcr(h: &HostCpu) -> u64 {
    const WALK: u64 = 1 | 1 << 2 | 3 << 4; // IRGN, ORGN write-back; SH inner
    let mut v = 16 | WALK << 8 | 16 << 16 | WALK << 24 | 2 << 30 | 1 << 32 | 1 << 37;
    if h.asid16 {
        v |= 1 << 36;
    }
    if h.e0pd {
        v |= 1 << 56;
    }
    v
}

/// Attr0: normal memory, write-back, read and write allocate (the shadow's AttrIndx 0).
const MAIR: u64 = 0xff;
/// FP and AdvSIMD on; SVE (ZEN) and SME (SMEN) trap.
const CPACR_FPEN: u64 = 3 << 20;
/// EL0 reads CNTVCT_EL0 and CNTFRQ_EL0 untrapped, for the vDSO; physical counter and timers trap.
const CNTKCTL_EL0VCTEN: u64 = 1 << 1;
/// EL0 debug-comms access traps.
const MDSCR_TDCC: u64 = 1 << 12;
/// EL1h, DAIF masked, PAN set.
const PSTATE_EL1H_MASKED_PAN: u64 = 0x3c5 | 1 << 22;
/// PSTATE.M[4:0], and its value at EL0 in AArch64 (EL0t).
const PSTATE_M: u64 = 0x1f;
const PSTATE_EL0T: u64 = 0;

// Stage-1 descriptors, 4 KiB granule.
const DESC: u64 = 0b11;
const AF: u64 = 1 << 10;
const SH_INNER: u64 = 3 << 8;
const AP_EL1_RO: u64 = 0b10 << 6;
const PXN: u64 = 1 << 53;
const UXN: u64 = 1 << 54;
/// Table descriptor: nothing below it for EL0 (APTable = 01) or executable at EL0 (UXNTable).
const TABLE_EL1_ONLY: u64 = DESC | 1 << 60 | 0b01 << 61;

fn write_stub(region: &Region, layout: &HostLayout) -> Result<(), Off> {
    let code = stub::code();
    let slot = layout.stub();
    if code.len() as u64 > slot.len {
        return Err(Off::Failed("the stub outgrew its slot".into()));
    }
    let dst = region.at(slot.ipa);
    // SAFETY: `code` fits the stub slot inside the region, which no vCPU runs on yet; then the
    // range is made coherent for instruction fetches.
    unsafe {
        ptr::copy_nonoverlapping(code.as_ptr(), dst, code.len());
        sys_icache_invalidate(dst.cast(), code.len());
    }
    Ok(())
}

/// TTBR1's four tables (L0..L3) in the tables slot, as the (IPA, word) pairs to store in order:
/// the `stub_pages` stub pages read-only and executable at EL1, each data page read-write at
/// EL1, nothing for EL0.
pub(crate) fn el1_table_words(
    layout: &HostLayout,
    stub_pages: u64,
) -> Result<Vec<(u64, u64)>, Off> {
    let t = layout.tables().ipa;
    let index = |va: u64, level: u32| ((va >> (12 + 9 * (3 - level))) & 511) * 8;
    let mut leaves: Vec<(u64, u64)> = (0..stub_pages)
        .map(|k| (layout.stub().ipa + k * PAGE, AP_EL1_RO | UXN))
        .collect();
    leaves.extend(
        layout
            .slots()
            .iter()
            .filter(|s| s.rights == Rights::Rw)
            .map(|s| (s.ipa, PXN | UXN)),
    );
    // One L3 table covers them all: they lie in one 2 MiB block.
    let block = |ipa: u64| ipa >> 21;
    if leaves.iter().any(|&(ipa, _)| block(ipa) != block(HOST_IPA)) {
        return Err(Off::Failed(
            "the stub and data pages span more than 2 MiB".into(),
        ));
    }
    let va = UPPER | HOST_IPA;
    let tables = (0..3).map(|level| {
        let table = t + level as u64 * PAGE;
        (
            table + index(va, level),
            (t + (level as u64 + 1) * PAGE) | TABLE_EL1_ONLY,
        )
    });
    let leaves = leaves.into_iter().map(|(ipa, attrs)| {
        (
            t + 3 * PAGE + index(UPPER | ipa, 3),
            ipa | attrs | DESC | AF | SH_INNER,
        )
    });
    Ok(tables.chain(leaves).collect())
}

/// Stores TTBR1's tables for the real stub.
fn write_el1_tables(region: &Region, layout: &HostLayout) -> Result<(), Off> {
    let stub_pages = stub::code().len().div_ceil(PAGE as usize) as u64;
    for (ipa, word) in el1_table_words(layout, stub_pages)? {
        region.put_u64(ipa, word);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::VM_LOCK;
    use crate::layout::MAX_VCPUS;
    use crate::vcpu::ttbr0;
    use crate::wall::{FENCE, fence_layout, flag, fnv1a64, hex, vector_lines};
    use std::sync::PoisonError;

    const MEM: usize = 4 << 20;

    /// Zeroed memory, 16 KiB aligned, freed on drop.
    struct Memory(*mut u8);

    impl Memory {
        fn new() -> Memory {
            let layout = std::alloc::Layout::from_size_align(MEM, UNIT as usize).unwrap();
            // SAFETY: a non-zero size.
            Memory(unsafe { std::alloc::alloc_zeroed(layout) })
        }
    }

    impl Drop for Memory {
        fn drop(&mut self) {
            let layout = std::alloc::Layout::from_size_align(MEM, UNIT as usize).unwrap();
            // SAFETY: allocated in `new` with this layout.
            unsafe { std::alloc::dealloc(self.0, layout) };
        }
    }

    #[test]
    fn memory_and_pool_are_checked_before_any_vm() {
        let m = Memory::new();
        let open = |base: *mut u8, len: usize, cpus: u32, pool: usize| {
            // SAFETY: each call fails its checks before it maps anything.
            unsafe { Vm::open(base, len, cpus, pool, None) }.err()
        };
        let failed = |e: Option<Off>| matches!(e, Some(Off::Failed(_)));
        assert!(failed(open(
            m.0.wrapping_add(4096),
            MEM - UNIT as usize,
            1,
            MIN_POOL
        )));
        assert!(failed(open(m.0, MEM - 4096, 1, MIN_POOL)));
        assert!(failed(open(m.0, 0, 1, MIN_POOL)));
        let too_long = open(m.0, (HOST_IPA + UNIT) as usize, 1, MIN_POOL);
        assert!(
            matches!(&too_long, Some(Off::Failed(why)) if why.ends_with("larger than 4 GiB")),
            "{too_long:?}"
        );
        assert!(check_memory(m.0, HOST_IPA as usize).is_ok());
        assert!(failed(open(ptr::null_mut(), MEM, 1, MIN_POOL)));
        assert!(failed(open(m.0, MEM, 0, MIN_POOL)));
        assert!(failed(open(m.0, MEM, 65, MIN_POOL)));
        assert!(failed(open(m.0, MEM, 1, MIN_POOL - 4096)));
        assert!(failed(open(m.0, MEM, 1, MIN_POOL + 1)));
        assert!(failed(open(m.0, MEM, 1, POOL_LEN as usize + 4096)));
    }

    #[test]
    fn system_registers_read_back_as_set() {
        let _g = VM_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        let m = Memory::new();
        // SAFETY: `m` outlives the VM, dropped first.
        let vm =
            unsafe { Vm::open(m.0, MEM, 2, MIN_POOL, None) }.expect("a VM (signed test binary)");
        let h = vm.host;
        assert!(
            h.lse && h.lse2 && h.asid16 && h.pan && h.e0pd && h.gran4,
            "{h:?}"
        );
        assert_eq!(h.ctr, 0x9_9444_c004, "this Mac's CTR_EL0");
        assert_eq!(h.dczid, 4, "this Mac's DCZID_EL0");
        let data = vm.layout.data(1).unwrap();
        let v = vm.make_vcpu(1, 0x1234_5000 | 2 << 48, 77).expect("vCPU");
        assert_eq!(v.vtimer_offset(), Ok(77));
        for (r, want) in vm.registers(data, 0x1234_5000 | 2 << 48) {
            assert_eq!(v.get(r), Ok(want), "{r:?}");
        }
        assert_eq!(
            sctlr(&h),
            0x3450_5805,
            "facts' value 0x34d05805 with SPAN = 0"
        );
        assert_eq!(tcr(&h), 0x0100_0031_b510_3510);
        drop(v);
        drop(vm);
    }

    #[test]
    fn el1_tables_map_the_stub_and_data_pages_only() {
        let layout = HostLayout::new(3).unwrap();
        let region = Region::new(layout.total_len() as usize).unwrap();
        write_el1_tables(&region, &layout).unwrap();
        let read = |ipa: u64| {
            // SAFETY: an aligned word inside the region.
            unsafe { region.at(ipa).cast::<u64>().read() }
        };
        let t = layout.tables().ipa;
        // Walk TTBR1 by hand for each address.
        let walk = |va: u64| -> Option<u64> {
            let mut table = t;
            for level in 0..4u32 {
                let e = read(table + ((va >> (12 + 9 * (3 - level))) & 511) * 8);
                if e & 1 == 0 {
                    return None;
                }
                if level == 3 {
                    return Some(e);
                }
                assert_eq!(e & TABLE_EL1_ONLY, TABLE_EL1_ONLY, "level {level}");
                table = e & 0x0000_ffff_ffff_f000;
            }
            None
        };
        let stub = walk(UPPER | layout.stub().ipa).expect("the stub");
        assert_eq!(stub & 0x0000_ffff_ffff_f000, layout.stub().ipa);
        assert_eq!(stub & (0b11 << 6 | PXN | UXN), AP_EL1_RO | UXN);
        for cpu in 0..3 {
            let d = layout.data(cpu).unwrap().ipa;
            let e = walk(UPPER | d).expect("a data page");
            assert_eq!(e & 0x0000_ffff_ffff_f000, d);
            assert_eq!(
                e & (0b11 << 6 | PXN | UXN),
                PXN | UXN,
                "EL1 read-write only"
            );
            assert_eq!(walk(UPPER | (d + PAGE)), None, "only the first 4 KiB");
        }
        assert_eq!(walk(UPPER | layout.tables().ipa), None);
        assert_eq!(walk(UPPER | layout.pool(0).unwrap().ipa), None);
        assert_eq!(walk(UPPER), None);
    }

    /// Stage-2 flags as the vector files write them: `rwx`, `-` for each right that is off.
    fn flags_text(f: MapFlags) -> String {
        [
            (MapFlags::READ, 'r'),
            (MapFlags::WRITE, 'w'),
            (MapFlags::EXEC, 'x'),
        ]
        .iter()
        .map(|&(b, c)| if f.contains(b) { c } else { '-' })
        .collect()
    }

    /// Stage-2 flags as the hashed word: read 1, write 2, exec 4.
    fn flags_word(f: MapFlags) -> u64 {
        [MapFlags::READ, MapFlags::WRITE, MapFlags::EXEC]
            .iter()
            .enumerate()
            .filter(|&(_, &b)| f.contains(b))
            .map(|(i, _)| 1 << i)
            .sum()
    }

    fn count(s: &str, line: usize) -> usize {
        s.parse()
            .unwrap_or_else(|e| panic!("fence.txt:{line}: {e}"))
    }

    #[test]
    fn wall_fence_vectors() {
        assert!(
            FENCE.starts_with("# format 1 kind fence "),
            "fence.txt: unknown header"
        );
        let stub_pages = stub::code().len().div_ceil(PAGE as usize) as u64;
        let (mut stage2, mut maps, mut el1, mut words, mut real) = (0, 0, 0, 0, 0);
        let mut cpus_seen = std::collections::BTreeSet::new();
        for (line, fields) in vector_lines(FENCE) {
            match fields.as_slice() {
                ["stage2", cpus, len, n, hash] => {
                    let m = stage2_maps(hex(len), &fence_layout(cpus, line));
                    assert_eq!(m.len(), count(n, line), "fence.txt:{line}: map count");
                    let found = fnv1a64(m.iter().flat_map(|s| [s.ipa, s.len, flags_word(s.flags)]));
                    assert_eq!(found, hex(hash), "fence.txt:{line}: stage-2 maps");
                    cpus_seen.insert(count(cpus, line));
                    stage2 += 1;
                }
                ["stage2-map", cpus, len, i, ipa, size, flags] => {
                    let m = stage2_maps(hex(len), &fence_layout(cpus, line))[count(i, line)];
                    assert_eq!(
                        (m.ipa, m.len, flags_text(m.flags)),
                        (hex(ipa), hex(size), flags.to_string()),
                        "fence.txt:{line}: stage-2 map"
                    );
                    maps += 1;
                }
                ["el1", cpus, pages, n, hash] => {
                    let pages = count(pages, line) as u64;
                    let w = el1_table_words(&fence_layout(cpus, line), pages)
                        .unwrap_or_else(|e| panic!("fence.txt:{line}: {e:?}"));
                    assert_eq!(w.len(), count(n, line), "fence.txt:{line}: word count");
                    let found = fnv1a64(w.iter().flat_map(|&(ipa, word)| [ipa, word]));
                    assert_eq!(found, hex(hash), "fence.txt:{line}: TTBR1 words");
                    if pages == stub_pages {
                        real += 1;
                    }
                    el1 += 1;
                }
                ["el1-word", cpus, pages, i, ipa, word] => {
                    let w = el1_table_words(&fence_layout(cpus, line), count(pages, line) as u64)
                        .unwrap_or_else(|e| panic!("fence.txt:{line}: {e:?}"));
                    assert_eq!(
                        w[count(i, line)],
                        (hex(ipa), hex(word)),
                        "fence.txt:{line}: TTBR1 word"
                    );
                    words += 1;
                }
                ["regs", ..] | ["ttbr", ..] | ["ttbr0", ..] | ["memory", ..] => {}
                _ => panic!("fence.txt:{line}: not a fence case: {fields:?}"),
            }
        }
        // Three lengths and four stub sizes per CPU count; full lists for 1 and 64 CPUs.
        assert_eq!(cpus_seen.len(), MAX_VCPUS, "fence.txt: CPU counts");
        assert_eq!(stage2, 3 * MAX_VCPUS, "fence.txt: stage2 cases");
        assert_eq!(el1, 4 * MAX_VCPUS, "fence.txt: el1 cases");
        assert_eq!(
            real, MAX_VCPUS,
            "fence.txt: words for the stub's {stub_pages} page(s)"
        );
        assert_eq!(
            maps,
            (1 + 2 + 2) + (1 + 2 + 2 * MAX_VCPUS),
            "fence.txt: stage2-map lines"
        );
        assert_eq!(
            words,
            (4 + 1) + (7 + 1) + (4 + MAX_VCPUS) + (7 + MAX_VCPUS),
            "fence.txt: el1-word lines"
        );
    }

    /// The one value `regs` sets `r` to.
    fn only(regs: &[(SysReg, u64)], r: SysReg) -> u64 {
        let set: Vec<u64> = regs
            .iter()
            .filter(|&&(q, _)| q == r)
            .map(|&(_, v)| v)
            .collect();
        assert_eq!(set.len(), 1, "{r:?} set {} times", set.len());
        set[0]
    }

    /// A host with every feature the probe reads.
    fn full_host() -> HostCpu {
        HostCpu {
            lse: true,
            lse2: true,
            asid16: true,
            pan: true,
            e0pd: true,
            gran4: true,
            ctr: 0,
            dczid: 4,
        }
    }

    #[test]
    fn wall_register_vectors() {
        let mut seen = std::collections::BTreeSet::new();
        let layout = HostLayout::new(1).unwrap();
        for (line, fields) in vector_lines(FENCE) {
            let ["regs", asid16, e0pd, pan, dze, want_tcr, want_sctlr] = fields.as_slice() else {
                continue;
            };
            let (asid16, e0pd, pan, dze) = (flag(asid16), flag(e0pd), flag(pan), flag(dze));
            let h = HostCpu {
                asid16,
                pan,
                e0pd,
                dczid: if dze { 4 } else { 0 },
                ..full_host()
            };
            assert_eq!(h.dze(), dze, "fence.txt:{line}: DCZID_EL0 for dze");
            // The values the vCPU gets, from the list `Vm::registers` sets.
            let regs = fixed_registers(&h, &layout, layout.data(0).unwrap(), 0);
            assert_eq!(
                only(&regs, SysReg::TcrEl1),
                hex(want_tcr),
                "fence.txt:{line}: TCR_EL1"
            );
            assert_eq!(
                only(&regs, SysReg::SctlrEl1),
                hex(want_sctlr),
                "fence.txt:{line}: SCTLR_EL1"
            );
            assert!(
                seen.insert((asid16, e0pd, pan, dze)),
                "fence.txt:{line}: twice"
            );
        }
        assert_eq!(seen.len(), 16, "fence.txt: every feature combination");
    }

    #[test]
    fn wall_ttbr_vectors() {
        let (mut layouts, mut full) = (0, 0);
        for (line, fields) in vector_lines(FENCE) {
            match fields.as_slice() {
                ["ttbr", cpus, ttbr1, hash] => {
                    let layout = fence_layout(cpus, line);
                    let mut ttbr0s = Vec::new();
                    for c in 0..count(cpus, line) {
                        // Runner::vcpu's TTBR0: the root of CPU c's shadow, which starts its pool.
                        let t0 = ttbr0(layout.pool(c).unwrap().ipa, c as u32);
                        let regs =
                            fixed_registers(&full_host(), &layout, layout.data(c).unwrap(), t0);
                        assert_eq!(
                            only(&regs, SysReg::Ttbr0El1),
                            t0,
                            "fence.txt:{line}: TTBR0_EL1"
                        );
                        assert_eq!(
                            only(&regs, SysReg::Ttbr1El1),
                            hex(ttbr1),
                            "fence.txt:{line}: TTBR1_EL1"
                        );
                        ttbr0s.push(t0);
                    }
                    assert_eq!(
                        fnv1a64(ttbr0s),
                        hex(hash),
                        "fence.txt:{line}: TTBR0 of each CPU"
                    );
                    layouts += 1;
                }
                ["ttbr0", cpus, cpu, want] => {
                    let layout = fence_layout(cpus, line);
                    let c = count(cpu, line);
                    assert_eq!(
                        ttbr0(layout.pool(c).unwrap().ipa, c as u32),
                        hex(want),
                        "fence.txt:{line}: TTBR0_EL1"
                    );
                    full += 1;
                }
                _ => {}
            }
        }
        assert_eq!(layouts, MAX_VCPUS, "fence.txt: ttbr cases");
        // Every CPU of the layouts of 1 and 64 CPUs.
        assert_eq!(full, 1 + MAX_VCPUS, "fence.txt: ttbr0 lines");
    }
}
