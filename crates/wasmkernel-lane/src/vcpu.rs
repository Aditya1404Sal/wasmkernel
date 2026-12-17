// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! One CPU's engine (design 6.4): its vCPU, shadow and data page, and `run`'s steps (1)-(7).

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, PoisonError};
use std::time::Instant;
use std::{mem, ptr};

use crate::backend::{Backend, RawExit, SysReg};
use crate::check::Check;
use crate::codegen::{self, CodePages};
use crate::contract::{self, AccessKind, EMULATE, Event};
use crate::engine::{CpuSlot, IN, Lane, OUT};
use crate::exits::{self, AbortKind, Decoded};
use crate::features;
use crate::guestmem::GuestView;
use crate::hvf::Vcpu;
use crate::layout::{DataPage, MAX_TLBI_PAGES, OFF_SP_EL0, OFF_V, OFF_X};
use crate::shadow::{self, Fill, Shadow, TlbOp};
use crate::stub::{EXIT_HVC, FATAL_HVC, REASON_PREEMPT, REASON_SYNC};
use crate::time::{self, TimeBase};

/// ESR's class for a trapped MSR, MRS or system instruction.
const EC_SYSREG: u64 = 0x18;

const PAGE: u64 = 4096;
/// The public part of `struct kw_cpu` the engine reads and writes.
const KW_CPU_LEN: u64 = contract::cpu::FLUSH_ALL as u64 + 4;
const REGS_LEN: usize = contract::regs::SIZE;
const UXN: u64 = 1 << 54;
const NZCV: u64 = 0xf000_0000;
/// BRK with its immediate in bits 5..20.
const BRK: u64 = 0xD420_0000;
/// x0..x30 and sp, then v0..v31: one byte image in kw_regs and in the save area.
const XSP_LEN: usize = contract::regs::PC;
const V_LEN: usize = contract::regs::SIZE - contract::regs::V0;
const _: () = {
    assert!(contract::regs::X0 == 0 && contract::regs::SP == 248 && XSP_LEN == 256);
    assert!(OFF_SP_EL0 == OFF_X + 248 && V_LEN == 32 * 16);
    assert!(cfg!(target_endian = "little"));
};

/// A vCPU that owes a PREEMPT exit is given this long per watchdog firing, and this many
/// firings, before the machine ends (100 ms, 500 slices), so a stub stuck at EL1 cannot hang it.
const WATCHDOG_NS: u64 = 25_000_000;
const WATCHDOG_FIRINGS: u32 = 4;

/// What `run` hands back: an event (kind, access, addr, insn) or a fatal reason.
type Step = Result<Next, String>;

enum Next {
    /// Back to step (1): a fill, a skipped WFx.
    Again,
    /// A PREEMPT exit: 6.4's table decides.
    Preempted,
    Event(u32, u32, u64, u64),
}

/// The machine's share of a live vCPU: the kicker's handle and the vtimer offset's use.
struct Live {
    cpus: Arc<[CpuSlot]>,
    index: usize,
    time: Arc<TimeBase>,
    offset: u64,
}

impl Drop for Live {
    fn drop(&mut self) {
        if let Some(c) = self.cpus.get(self.index) {
            *c.exit.lock().unwrap_or_else(PoisonError::into_inner) = None;
        }
        self.time.detach();
    }
}

/// A vCPU and its share. `live` drops first, so no kick reaches a destroyed vCPU through it.
struct Made {
    live: Live,
    v: Vcpu,
}

fn event(e: Event) -> Next {
    Next::Event(e as u32, 0, 0, 0)
}

fn access(a: exits::AccessKind) -> AccessKind {
    match a {
        exits::AccessKind::Read => AccessKind::Read,
        exits::AccessKind::Write => AccessKind::Write,
        exits::AccessKind::Exec => AccessKind::Exec,
    }
}

/// TLB operations owed to the stub, merged as Vm > Asid > Pages.
fn merge(a: TlbOp, b: TlbOp) -> TlbOp {
    match (a, b) {
        (TlbOp::None, x) | (x, TlbOp::None) => x,
        (TlbOp::Vm, _) | (_, TlbOp::Vm) => TlbOp::Vm,
        (TlbOp::Asid, _) | (_, TlbOp::Asid) => TlbOp::Asid,
        (TlbOp::Pages(mut p), TlbOp::Pages(q)) => {
            p.extend(q);
            if p.len() > MAX_TLBI_PAGES {
                TlbOp::Asid
            } else {
                TlbOp::Pages(p)
            }
        }
    }
}

pub(crate) struct Runner {
    index: u32,
    data: *mut DataPage,
    shadow: Shadow,
    /// Made at the first `run` on this thread (L1).
    made: Option<Made>,
    /// The address space the shadow mirrors.
    pgd: Option<u64>,
    pending: TlbOp,
    /// Pages whose new exec leaves need cache maintenance before the next entry (6.7).
    code: CodePages,
    /// Check mode's state, when it is on (6.6).
    check: Option<Check>,
    /// The last FAULT: its regs, address and access, for the fill after a fault (6.6).
    after_fault: Option<(u64, u64, AccessKind)>,
    /// kw_regs as last read, so its padding goes back unchanged.
    regs: [u8; REGS_LEN],
    fatal: Option<String>,
}

impl Runner {
    /// The caller has claimed CPU `index`, so its pool and data page are this Runner's alone.
    pub(crate) fn new(lane: &Lane, index: u32) -> Result<Runner, String> {
        let vm = &lane.vm;
        let (Some((pool, pool_ipa)), Some(data)) = (vm.pool(index), vm.data_page(index)) else {
            return Err(format!("no CPU {index} in this lane"));
        };
        // SAFETY: the pool is this CPU's (claimed), lives with the VM, which outlives the Runner
        // (LaneCpu holds the Lane), and stage 2 maps it at `pool_ipa` for the walker only.
        let mut shadow = unsafe { Shadow::new(pool, pool_ipa, vm.pool_bytes()) };
        // Check mode judges each fill against the PTE it was built from: a wrong one shows at once.
        if lane.check {
            shadow.record_fills();
        }
        Ok(Runner {
            index,
            data,
            shadow,
            made: None,
            pgd: None,
            // An earlier owner of this pool and ASID may have left walks behind, of any level.
            pending: TlbOp::Vm,
            code: CodePages::new(codegen::cache_ops(vm.host().ctr)),
            check: lane.check.then(Check::default),
            after_fault: None,
            regs: [0; REGS_LEN],
            fatal: None,
        })
    }

    pub(crate) fn fatal(&self) -> Option<&str> {
        self.fatal.as_deref()
    }

    /// Ends the machine at this CPU's next run.
    pub(crate) fn set_fatal(&mut self, why: String) {
        self.fatal.get_or_insert(why);
    }

    /// kw_set_pgd: a new address space.
    pub(crate) fn set_pgd(&mut self, slot: &CpuSlot, pgd: u64) {
        self.switch(pgd);
        slot.c.flushes.fetch_add(1, Ordering::Relaxed);
    }

    /// kw_flush_tlb_range, or kw_flush_tlb_all when `end` is 0.
    pub(crate) fn flush(&mut self, slot: &CpuSlot, start: u64, end: u64) {
        let op = if end == 0 {
            self.shadow.clear_all()
        } else {
            self.shadow.clear_range(start, end)
        };
        if let Some(c) = &mut self.check {
            c.flushed(start, end);
        }
        self.pending = merge(mem::replace(&mut self.pending, TlbOp::None), op);
        slot.c.flushes.fetch_add(1, Ordering::Relaxed);
    }

    /// kw_host_reset: drop this CPU's engine state; the vCPU is made again at the next run.
    pub(crate) fn reset(&mut self, lane: &Lane) {
        self.made = None;
        if let Ok(fresh) = Runner::new(lane, self.index) {
            let fatal = self.fatal.take();
            *self = Runner { fatal, ..fresh };
        }
    }

    /// Test knobs for check mode: a too wide fill, a leaf a flush misses, the suspects.
    #[cfg(any(test, feature = "test-hooks"))]
    pub(crate) fn widen_next_fill(&mut self) {
        self.shadow.widen_next = true;
    }

    #[cfg(any(test, feature = "test-hooks"))]
    pub(crate) fn keep_through_flush(&mut self, va: u64) {
        self.shadow.keep = Some(va & !(PAGE - 1));
    }

    #[cfg(any(test, feature = "test-hooks"))]
    pub(crate) fn check_suspects(&self) -> usize {
        self.check.as_ref().map_or(0, Check::suspects)
    }

    fn switch(&mut self, pgd: u64) {
        let op = self.shadow.clear_all();
        if let Some(c) = &mut self.check {
            c.flushed(0, 0);
        }
        self.pending = merge(mem::replace(&mut self.pending, TlbOp::None), op);
        self.pgd = Some(pgd);
        self.after_fault = None;
    }

    /// kw_run on the hardware. Every address the kernel passed is checked against the memory.
    pub(crate) fn run(&mut self, lane: &Lane, slot: &CpuSlot, cpu: u64, regs: u64) -> Option<u32> {
        if self.fatal.is_some() {
            return None;
        }
        let t = Instant::now();
        let mut guest = 0;
        let out = self.run_steps(lane, slot, cpu, regs, &mut guest);
        let total = t.elapsed().as_nanos() as u64;
        slot.c.guest_ns.fetch_add(guest, Ordering::Relaxed);
        slot.c
            .exit_ns
            .fetch_add(total.saturating_sub(guest), Ordering::Relaxed);
        match out {
            Ok(ev) => Some(ev),
            Err(why) => {
                self.fatal = Some(why);
                None
            }
        }
    }

    fn run_steps(
        &mut self,
        lane: &Lane,
        slot: &CpuSlot,
        cpu: u64,
        regs: u64,
        guest: &mut u64,
    ) -> Result<u32, String> {
        let m = lane.vm.view();
        let inside = |at: u64, n: u64| at.checked_add(n).is_some_and(|end| end <= m.len());
        if !inside(cpu, KW_CPU_LEN) || !cpu.is_multiple_of(8) || !inside(regs, REGS_LEN as u64) {
            return Err(format!(
                "kw_cpu 0x{cpu:x} or kw_regs 0x{regs:x} outside the memory"
            ));
        }
        // Made (and its data page zeroed) before anything is written there.
        self.vcpu(lane)?;
        let word = |off: usize| m.load_u64(cpu + off as u64).unwrap_or(0);
        let pgd = word(contract::cpu::PGD);
        if self.pgd != Some(pgd) {
            self.switch(pgd);
        }
        if let Some(check) = &mut self.check {
            check.at_entry(&self.shadow, &m, pgd, &slot.c);
        }
        let mut loaded = false;
        let tb = time::timebase();
        let (kind, acc, addr, insn) = loop {
            // (1), (2)
            let budget = word(contract::cpu::BUDGET);
            if budget == 0 {
                break (Event::Budget as u32, 0, 0, 0);
            }
            if irq_raised(&m, cpu)? {
                break (Event::Interrupt as u32, 0, 0, 0);
            }
            // (3)
            if !loaded {
                loaded = true;
                if let Some(pc) = self.load_regs(&m, regs)? {
                    break (Event::Fault as u32, AccessKind::Exec as u32, pc, 0);
                }
                self.fill_after_fault(&m, slot, regs, pgd);
            }
            // (4): the runner's half of 6.5's Dekker pair with the kicker.
            slot.state.store(IN, Ordering::SeqCst);
            let raised = irq_raised(&m, cpu);
            if raised != Ok(false) {
                slot.state.store(OUT, Ordering::SeqCst);
                raised?;
                break (Event::Interrupt as u32, 0, 0, 0);
            }
            // The slice deadline and the charge share one start (6.5).
            let start = time::host_ticks();
            let cval = time::counter_now(self.offset())
                .saturating_add(tb.ns_to_ticks_ceil(budget))
                .max(1);
            self.prepare_entry(slot, cval);
            // (5)
            let entered = self.enter(lane, slot);
            // (6)
            slot.state.store(OUT, Ordering::SeqCst);
            let exit = entered?;
            let ns = tb.ticks_to_ns(time::host_ticks().wrapping_sub(start));
            *guest += ns;
            self.charge(&m, cpu, ns);
            // (7)
            match self.decode(lane, slot, &m, exit, regs, pgd)? {
                Next::Again => continue,
                // INTERRUPT if the word is set, else BUDGET if 0, else continue (6.4).
                Next::Preempted => {
                    if irq_raised(&m, cpu)? {
                        break (Event::Interrupt as u32, 0, 0, 0);
                    }
                    if word(contract::cpu::BUDGET) == 0 {
                        break (Event::Budget as u32, 0, 0, 0);
                    }
                }
                Next::Event(k, a, ad, i) => break (k, a, ad, i),
            }
        };
        if loaded {
            self.store_regs(&m, regs)?;
        }
        let mut ev = [0u8; 24];
        ev[0..4].copy_from_slice(&kind.to_le_bytes());
        ev[4..8].copy_from_slice(&acc.to_le_bytes());
        ev[8..16].copy_from_slice(&addr.to_le_bytes());
        ev[16..24].copy_from_slice(&insn.to_le_bytes());
        m.store_bytes(cpu + contract::cpu::EV_KIND as u64, &ev);
        Ok(kind)
    }

    /// Budget and icount count nanoseconds on the lane (6.5).
    fn charge(&self, m: &GuestView, cpu: u64, ns: u64) {
        let at = |off: usize| cpu + off as u64;
        let budget = m.load_u64(at(contract::cpu::BUDGET)).unwrap_or(0);
        let icount = m.load_u64(at(contract::cpu::ICOUNT)).unwrap_or(0);
        m.store_bytes(
            at(contract::cpu::BUDGET),
            &budget.saturating_sub(ns).to_le_bytes(),
        );
        m.store_bytes(
            at(contract::cpu::ICOUNT),
            &icount.wrapping_add(ns).to_le_bytes(),
        );
    }

    /// Copies kw_regs into the save area; a pc at or above 2^48 (after untagging) is returned
    /// for a FAULT (exec) without entering.
    fn load_regs(&mut self, m: &GuestView, regs: u64) -> Result<Option<u64>, String> {
        use contract::regs as r;
        if !m.load_bytes(regs, &mut self.regs) {
            return Err(format!("kw_regs 0x{regs:x} outside the memory"));
        }
        let b = &self.regs;
        let u64_at = |o: usize| u64::from_le_bytes(b[o..o + 8].try_into().unwrap_or_default());
        let u32_at = |o: usize| u32::from_le_bytes(b[o..o + 4].try_into().unwrap_or_default());
        let pc = exits::untag(u64_at(r::PC));
        let d = self.data;
        // SAFETY: this CPU's data page, idle while its vCPU is at a stub exit or not made; raw
        // writes. x0..sp and v0..v31 have one byte image in both (asserted at the top).
        unsafe {
            let dst = d.cast::<u8>();
            ptr::copy_nonoverlapping(b.as_ptr(), dst.add(OFF_X), XSP_LEN);
            ptr::copy_nonoverlapping(b.as_ptr().add(r::V0), dst.add(OFF_V), V_LEN);
            (*d).elr = pc;
            (*d).spsr = u64::from(u32_at(r::NZCV)) & NZCV;
            (*d).fpcr = u64::from(u32_at(r::FPCR));
            (*d).fpsr = u64::from(u32_at(r::FPSR));
            (*d).tpidr_el0 = u64_at(r::TPIDR_EL0);
        }
        Ok((pc >= 1 << 48).then_some(pc))
    }

    /// Copies the save area back to kw_regs, so kw_regs is exact at every event.
    fn store_regs(&mut self, m: &GuestView, regs: u64) -> Result<(), String> {
        use contract::regs as r;
        let d = self.data;
        let b = &mut self.regs;
        // SAFETY: as in `load_regs`: raw reads of this CPU's data page while the vCPU is out.
        let (pc, nzcv, fpcr, fpsr, tpidr) = unsafe {
            let src = d.cast::<u8>().cast_const();
            ptr::copy_nonoverlapping(src.add(OFF_X), b.as_mut_ptr(), XSP_LEN);
            ptr::copy_nonoverlapping(src.add(OFF_V), b.as_mut_ptr().add(r::V0), V_LEN);
            (
                (*d).elr,
                (*d).spsr & NZCV,
                (*d).fpcr,
                (*d).fpsr,
                (*d).tpidr_el0,
            )
        };
        b[r::PC..r::PC + 8].copy_from_slice(&pc.to_le_bytes());
        b[r::NZCV..r::NZCV + 4].copy_from_slice(&(nzcv as u32).to_le_bytes());
        b[r::FPCR..r::FPCR + 4].copy_from_slice(&(fpcr as u32).to_le_bytes());
        b[r::FPSR..r::FPSR + 4].copy_from_slice(&(fpsr as u32).to_le_bytes());
        b[r::TPIDR_EL0..r::TPIDR_EL0 + 8].copy_from_slice(&tpidr.to_le_bytes());
        if m.store_bytes(regs, &self.regs) {
            Ok(())
        } else {
            Err(format!("kw_regs 0x{regs:x} outside the memory"))
        }
    }

    /// After a FAULT, the next run with the same regs maps the page if the kernel fixed it.
    fn fill_after_fault(&mut self, m: &GuestView, slot: &CpuSlot, regs: u64, pgd: u64) {
        if let Some((r, va, a)) = self.after_fault.take()
            && r == regs
        {
            self.fill(m, slot, pgd, va, a);
        }
    }

    /// Maps `va` for `a` if the kernel's tables allow it; false for a refusal.
    fn fill(&mut self, m: &GuestView, slot: &CpuSlot, pgd: u64, va: u64, a: AccessKind) -> bool {
        let got = self.shadow.fill(m, pgd, va, a);
        slot.c
            .batch_filled
            .fetch_add(self.shadow.take_batched(), Ordering::Relaxed);
        if let Some(c) = &mut self.check {
            c.after_fill(&mut self.shadow, m, pgd, &slot.c);
        }
        match got {
            Fill::Mapped { exec } => {
                if exec {
                    self.code.push(va);
                }
            }
            Fill::Upgraded { va } => {
                self.pending = merge(
                    mem::replace(&mut self.pending, TlbOp::None),
                    TlbOp::Pages(vec![va]),
                );
                if self.shadow.leaf(va).is_some_and(|d| d & UXN == 0) {
                    self.code.push(va);
                }
            }
            Fill::Fault(_) => return false,
        }
        slot.c.fills.fetch_add(1, Ordering::Relaxed);
        true
    }

    /// Makes the vCPU on this thread at the first run (L1), on the machine's vtimer offset,
    /// and hands the kicker its handle.
    fn vcpu(&mut self, lane: &Lane) -> Result<&mut Vcpu, String> {
        if self.made.is_none() {
            let host = lane.vm.host();
            // SAFETY: this CPU's data page, while no vCPU uses it; zeroed for the new one, then
            // the stub's answer to EL0's MRS CTR_EL0 (6.8) and its cache maintenance (6.7).
            unsafe {
                self.data.write_bytes(0, 1);
                (*self.data).ctr_el0 = features::ctr_for_guest(host.ctr);
                (*self.data).cache_ops = codegen::cache_ops(host.ctr);
            }
            let asid = u64::from(self.index) + 1;
            let ttbr0 = self.shadow.root_ipa() | asid << 48;
            let time = lane.vm.time().clone();
            let live = Live {
                cpus: lane.cpus.clone(),
                index: self.index as usize,
                offset: time.attach(),
                time,
            };
            let v = lane.vm.make_vcpu(self.index, ttbr0, live.offset)?;
            if let Some(c) = lane.cpus.get(self.index as usize) {
                *c.exit.lock().unwrap_or_else(PoisonError::into_inner) =
                    Some(lane.vm.hvf().exit_handle(&v));
            }
            self.made = Some(Made { live, v });
        }
        self.made
            .as_mut()
            .map(|m| &mut m.v)
            .ok_or_else(|| "no vCPU".to_string())
    }

    /// The vtimer offset of the vCPU (made by `vcpu` before any entry).
    fn offset(&self) -> u64 {
        self.made.as_ref().map_or(0, |m| m.live.offset)
    }

    /// Writes the slice deadline, the owed TLB operations and code ranges into the data page.
    /// Only here, with the vCPU at a stub exit (or new), does the host write the page.
    fn prepare_entry(&mut self, slot: &CpuSlot, cval: u64) {
        let shadow = &self.shadow;
        let (pages, rest) = self.code.take(|va| shadow.leaf(va).is_some());
        // Code pages past what the stub cleans per entry lose their leaves: they fault and come back.
        for va in rest {
            let op = self.shadow.clear_range(va, va + PAGE);
            self.pending = merge(mem::replace(&mut self.pending, TlbOp::None), op);
        }
        let op = merge(
            mem::replace(&mut self.pending, TlbOp::None),
            self.shadow.take_pending(),
        );
        let d = self.data;
        // SAFETY: this CPU's data page, while its vCPU is stopped at a stub exit or not made yet.
        let n = unsafe {
            // The stub arms CNTV_CVAL from it at every resume.
            (*d).cval = cval;
            match op {
                TlbOp::None => 0,
                TlbOp::Vm => {
                    (*d).vm_flush = 1;
                    1
                }
                TlbOp::Asid => {
                    (*d).asid_flush = 1;
                    1
                }
                // `merge` turns more than MAX_TLBI_PAGES into Asid.
                TlbOp::Pages(p) => {
                    let n = p.len().min(MAX_TLBI_PAGES);
                    for (i, va) in p.iter().take(n).enumerate() {
                        (*d).tlbi_pages[i] = *va;
                    }
                    (*d).tlbi_count = n as u64;
                    n as u64
                }
            }
        };
        slot.c.tlbi.fetch_add(n, Ordering::Relaxed);
        if pages.is_empty() {
            return;
        }
        // SAFETY: as above; `take` returns at most MAX_ICACHE_RANGES pages.
        unsafe {
            for (i, &va) in pages.iter().enumerate() {
                (*d).icache_ranges[i] = [va, PAGE];
            }
            (*d).icache_count = pages.len() as u64;
        }
        slot.c
            .icache_pages
            .fetch_add(pages.len() as u64, Ordering::Relaxed);
    }

    /// Runs the vCPU until it leaves through the stub. A deadline or a kick (maybe late: never an
    /// error) stops it anywhere; the virtual IRQ then brings exact registers by PREEMPT (6.4).
    fn enter(&mut self, lane: &Lane, slot: &CpuSlot) -> Result<RawExit, String> {
        let hvf = lane.vm.hvf();
        let offset = self.offset();
        let v = self.vcpu(lane)?;
        let hv =
            |what: &str, r: Result<(), crate::hvf::HvError>| r.map_err(|e| format!("{what}: {e}"));
        // Some while a PREEMPT exit is owed: the watchdog's deadline and how often it fired.
        let mut owed: Option<(u64, u32)> = None;
        loop {
            if owed.is_some() {
                // The IRQ lasts one run (hv_vcpu_set_pending_interrupt's header says so): assert
                // it before each until PREEMPT.
                hv("hv_vcpu_set_pending_interrupt", v.set_pending_irq(true))?;
            }
            let exit = hvf.run(v);
            slot.c.exits.fetch_add(1, Ordering::Relaxed);
            match exit {
                RawExit::Canceled | RawExit::Vtimer => {
                    if exit == RawExit::Canceled {
                        slot.c.exits_kick.fetch_add(1, Ordering::Relaxed);
                    }
                    let now = time::counter_now(offset);
                    let wd = now.saturating_add(time::timebase().ns_to_ticks_ceil(WATCHDOG_NS));
                    match &mut owed {
                        None => owed = Some((wd, 0)),
                        // The watchdog fired: the vCPU did not take the IRQ (a broken stub).
                        Some((deadline, fired)) if exit == RawExit::Vtimer => {
                            *fired += 1;
                            if *fired == WATCHDOG_FIRINGS {
                                return Err(format!(
                                    "the vCPU did not take the interrupt in {} ms after a deadline or kick (stub stuck at EL1?)",
                                    u64::from(WATCHDOG_FIRINGS) * WATCHDOG_NS / 1_000_000
                                ));
                            }
                            *deadline = wd;
                        }
                        // Kicks never move it. A stub stopped before its CVAL write puts the slice
                        // deadline over it once: the bound is the later one + 3 * WATCHDOG_NS.
                        Some(_) => {}
                    }
                    let deadline = owed.map_or(wd, |(d, _)| d);
                    // HVF masks the timer at each VTIMER exit until the host unmasks it: re-arm,
                    // then unmask.
                    hv("set CNTV_CVAL_EL0", v.set(SysReg::CntvCvalEl0, deadline))?;
                    hv("set CNTV_CTL_EL0", v.set(SysReg::CntvCtlEl0, 1))?;
                    hv("hv_vcpu_set_vtimer_mask", v.set_vtimer_mask(false))?;
                }
                // EL0 PMU access traps to the hypervisor here; the stub takes it to EMULATE, so
                // kwemu answers it as on any host.
                RawExit::Exception(esr) if (esr >> 26) & 0x3f == EC_SYSREG => {
                    if !lane.vm.inject_el0_sync(v, esr)? {
                        return Ok(exit);
                    }
                }
                _ => return Ok(exit),
            }
        }
    }

    /// Step (7): the stub's exit as an event, or back to (1).
    fn decode(
        &mut self,
        lane: &Lane,
        slot: &CpuSlot,
        m: &GuestView,
        exit: RawExit,
        regs: u64,
        pgd: u64,
    ) -> Step {
        let c = &slot.c;
        let d = self.data;
        match exit {
            RawExit::Hvc(EXIT_HVC) => {}
            RawExit::Hvc(FATAL_HVC) => {
                let v = self.vcpu(lane)?;
                let get = |r| v.get(r).unwrap_or(u64::MAX);
                return Err(format!(
                    "exception in the EL1 stub: ESR 0x{:x}, ELR 0x{:x}, FAR 0x{:x}",
                    get(SysReg::EsrEl1),
                    get(SysReg::ElrEl1),
                    get(SysReg::FarEl1)
                ));
            }
            RawExit::Exception(syndrome) => {
                return Err(format!("vCPU exception exit, syndrome 0x{syndrome:x}"));
            }
            RawExit::Other { reason, syndrome } => {
                return Err(format!(
                    "vCPU exit reason {reason}, syndrome 0x{syndrome:x}"
                ));
            }
            other => return Err(format!("unexpected vCPU exit {other:?}")),
        }
        // SAFETY: this CPU's data page, read while its vCPU is stopped at a stub exit.
        let (reason, esr, far, elr) = unsafe {
            let r = (*d).reason;
            (*d).reason = 0;
            (r, (*d).esr, (*d).far, (*d).elr)
        };
        match reason {
            REASON_SYNC => {}
            REASON_PREEMPT => {
                c.exits_preempt.fetch_add(1, Ordering::Relaxed);
                return Ok(Next::Preempted);
            }
            r => return Err(format!("stub exit with reason {r}")),
        }
        let count = |f: &std::sync::atomic::AtomicU64| f.fetch_add(1, Ordering::Relaxed);
        Ok(match exits::decode(esr, far) {
            Decoded::Syscall => {
                count(&c.exits_syscall);
                event(Event::Syscall)
            }
            Decoded::Abort {
                far,
                access: a,
                kind: AbortKind::Translation | AbortKind::Permission,
            } => {
                let a = access(a);
                if self.fill(m, slot, pgd, far, a) {
                    count(&c.exits_fill);
                    return Ok(Next::Again);
                }
                count(&c.exits_fault);
                if shadow::outside_memory(m, pgd, far) {
                    count(&c.bad_tables);
                    log_outside_once(&lane.bad_logged, far);
                }
                self.after_fault = Some((regs, far, a));
                Next::Event(Event::Fault as u32, a as u32, far, 0)
            }
            Decoded::Abort { far, .. } => {
                count(&c.exits_other);
                Next::Event(Event::Misaligned as u32, 0, far, 0)
            }
            Decoded::PcAlign => {
                count(&c.exits_other);
                Next::Event(Event::Misaligned as u32, 0, elr, 0)
            }
            Decoded::Brk { imm } => {
                count(&c.exits_other);
                Next::Event(Event::Breakpoint as u32, 0, elr, BRK | u64::from(imm) << 5)
            }
            Decoded::Emulate => {
                count(&c.exits_emulate);
                Next::Event(EMULATE, 0, elr, 0)
            }
            // The stub skips these itself; skip one here too rather than stop.
            Decoded::Wfx => {
                // SAFETY: as above.
                unsafe { (*d).elr = elr.wrapping_add(4) };
                Next::Again
            }
            Decoded::Fatal(why) => return Err(format!("{why}: ESR 0x{esr:x}")),
        })
    }
}

/// `*cpu->irq_pending != 0`; a null pointer means no word (kw_emu.h).
fn irq_raised(m: &GuestView, cpu: u64) -> Result<bool, String> {
    let p = m
        .load_u64(cpu + contract::cpu::IRQ_PENDING as u64)
        .unwrap_or(0);
    if p == 0 {
        return Ok(false);
    }
    m.load_u32(p)
        .map(|w| w != 0)
        .ok_or_else(|| format!("irq_pending 0x{p:x} outside the memory"))
}

/// A broken kernel's tables point outside its memory: said once per Lane (6.6).
fn log_outside_once(logged: &AtomicBool, va: u64) {
    if !logged.swap(true, Ordering::Relaxed) {
        eprintln!(
            "[host] native lane: the kernel's page tables point outside its memory (va 0x{va:x}); refused, logged once"
        );
    }
}

#[cfg(test)]
mod tests {
    use std::alloc::{Layout, alloc_zeroed, dealloc};
    use std::sync::PoisonError;
    use std::time::Duration;

    use super::*;
    use crate::stub::EL0_SYNC_VECTOR;
    use crate::{LaneCpu, LaneOptions, RUN_FATAL, VM_LOCK};

    const MEM: usize = 1 << 20;
    const CPU: u64 = 0x1000;
    const REGS: u64 = 0x2000;
    const ROOT: u64 = 0x4000;
    const CODE_PA: u64 = 0x8000;
    const CODE_VA: u64 = 0x40_0000;
    /// Sv48 PTE bits (kw_emu.h): V, R, X, U, A.
    const LEAF_RX: u64 = 1 | 1 << 1 | 1 << 3 | 1 << 4 | 1 << 6;
    const B_SELF: u32 = 0x1400_0000;

    /// Zeroed memory, 16 KiB aligned, freed on drop.
    struct Memory(*mut u8);

    impl Memory {
        fn layout() -> Layout {
            Layout::from_size_align(MEM, 16 << 10).expect("layout")
        }

        fn new() -> Memory {
            // SAFETY: a non-zero size.
            let p = unsafe { alloc_zeroed(Memory::layout()) };
            assert!(!p.is_null());
            Memory(p)
        }

        fn put(&self, pa: u64, v: u64) {
            assert!(pa.is_multiple_of(8) && pa + 8 <= MEM as u64);
            // SAFETY: an aligned word inside the allocation, written before any vCPU runs.
            unsafe { self.0.add(pa as usize).cast::<u64>().write(v) }
        }
    }

    impl Drop for Memory {
        fn drop(&mut self) {
            // SAFETY: allocated in `new` with this layout.
            unsafe { dealloc(self.0, Memory::layout()) }
        }
    }

    /// `b .` at CODE_VA through four Sv48 tables at ROOT; kw_cpu with a 200 µs budget.
    fn spinning_guest(m: &Memory) {
        let pte = |pa: u64, flags: u64| (pa >> 12) << 10 | flags;
        for level in 0..3 {
            let table = ROOT + level * PAGE;
            m.put(
                table + ((CODE_VA >> (39 - 9 * level)) & 511) * 8,
                pte(table + PAGE, 1),
            );
        }
        m.put(
            ROOT + 3 * PAGE + ((CODE_VA >> 12) & 511) * 8,
            pte(CODE_PA, LEAF_RX),
        );
        m.put(CODE_PA, u64::from(B_SELF));
        m.put(CPU + contract::cpu::PGD as u64, ROOT);
        m.put(CPU + contract::cpu::BUDGET as u64, 200_000);
        m.put(REGS + contract::regs::PC as u64, CODE_VA);
    }

    /// A broken stub that spins at EL1 with interrupts masked never brings the PREEMPT exit:
    /// the re-run loop gives up and ends the machine instead of hanging `run`.
    #[test]
    fn a_vcpu_that_never_takes_the_interrupt_ends_the_machine() {
        let _g = VM_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
        let m = Memory::new();
        spinning_guest(&m);
        // SAFETY: `m` outlives the Lane, dropped first below.
        let lane = unsafe { crate::Lane::open(m.0, MEM, 1, LaneOptions::default()) }
            .expect("a VM (signed test binary)");
        // The lower-EL IRQ vector follows the synchronous one.
        lane.vm.patch_stub(EL0_SYNC_VECTOR as usize + 0x80, B_SELF);
        let mut cpu = LaneCpu::new(lane.clone(), 0);
        let t = Instant::now();
        // SAFETY: the Lane maps `m`, which holds kw_cpu and kw_regs.
        let ev = unsafe { cpu.run(CPU, REGS) };
        let took = t.elapsed();
        assert_eq!(ev, RUN_FATAL);
        let why = cpu.fatal().unwrap_or_default().to_string();
        assert!(why.contains("did not take the interrupt"), "{why}");
        assert!(
            (Duration::from_millis(90)..Duration::from_secs(2)).contains(&took),
            "gave up after {took:?}"
        );
        drop(cpu);
        drop(lane);
        drop(m);
    }
}
