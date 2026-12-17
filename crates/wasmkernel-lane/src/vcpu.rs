// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! One CPU's engine (design 6.4): its vCPU, shadow and data page, and `run`'s steps (1)-(7).

use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;
use std::{mem, ptr};

use crate::backend::{Backend, RawExit, SysReg};
use crate::contract::{self, AccessKind, EMULATE, Event};
use crate::engine::{CpuSlot, IN, Lane, OUT};
use crate::exits::{self, AbortKind, Decoded};
use crate::guestmem::GuestView;
use crate::hvf::Vcpu;
use crate::layout::{DataPage, MAX_ICACHE_RANGES, MAX_TLBI_PAGES, OFF_SP_EL0, OFF_V, OFF_X};
use crate::shadow::{self, Fill, Shadow, TlbOp};
use crate::stub::{FATAL_HVC, REASON_PREEMPT, REASON_SYNC};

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

/// What `run` hands back: an event (kind, access, addr, insn) or a fatal reason.
type Step = Result<Next, String>;

enum Next {
    /// Back to step (1): a fill, a skipped WFx, a preemption.
    Again,
    Event(u32, u32, u64, u64),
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
    vcpu: Option<Vcpu>,
    /// The address space the shadow mirrors.
    pgd: Option<u64>,
    pending: TlbOp,
    /// Pages whose new exec leaves need cache maintenance before the next entry (6.7).
    code: Vec<u64>,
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
        let shadow = unsafe { Shadow::new(pool, pool_ipa, vm.pool_bytes()) };
        Ok(Runner {
            index,
            data,
            shadow,
            vcpu: None,
            pgd: None,
            // An earlier owner of this pool and ASID may have left walks behind (R26).
            pending: TlbOp::Vm,
            code: Vec::new(),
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
        self.pending = merge(mem::replace(&mut self.pending, TlbOp::None), op);
        slot.c.flushes.fetch_add(1, Ordering::Relaxed);
    }

    /// kw_host_reset: drop this CPU's engine state; the vCPU is made again at the next run.
    pub(crate) fn reset(&mut self, lane: &Lane) {
        self.vcpu = None;
        if let Ok(fresh) = Runner::new(lane, self.index) {
            let fatal = self.fatal.take();
            *self = Runner { fatal, ..fresh };
        }
    }

    fn switch(&mut self, pgd: u64) {
        let op = self.shadow.clear_all();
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
        let mut loaded = false;
        let (kind, acc, addr, insn) = loop {
            // (1), (2)
            if word(contract::cpu::BUDGET) == 0 {
                break (Event::Budget as u32, 0, 0, 0);
            }
            if self.irq_raised(&m, cpu)? {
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
            if self.irq_raised(&m, cpu)? {
                slot.state.store(OUT, Ordering::SeqCst);
                break (Event::Interrupt as u32, 0, 0, 0);
            }
            self.prepare_entry(slot);
            // (5)
            let (exit, ns) = self.enter(lane, slot)?;
            // (6)
            slot.state.store(OUT, Ordering::SeqCst);
            *guest += ns;
            self.charge(&m, cpu, ns);
            // (7)
            match self.decode(lane, slot, &m, exit, regs, pgd)? {
                Next::Again => continue,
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

    /// `*cpu->irq_pending != 0`; a null pointer means no word (kw_emu.h).
    fn irq_raised(&self, m: &GuestView, cpu: u64) -> Result<bool, String> {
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
        match got {
            Fill::Mapped { exec } => {
                if exec {
                    self.code.push(va & !(PAGE - 1));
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

    /// Makes the vCPU on this thread at the first run (L1).
    fn vcpu(&mut self, lane: &Lane) -> Result<&mut Vcpu, String> {
        if self.vcpu.is_none() {
            // SAFETY: this CPU's data page, while no vCPU uses it; zeroed for the new one.
            unsafe { self.data.write_bytes(0, 1) };
            let asid = u64::from(self.index) + 1;
            let ttbr0 = self.shadow.root_ipa() | asid << 48;
            self.vcpu = Some(lane.vm.make_vcpu(self.index, ttbr0)?);
        }
        self.vcpu.as_mut().ok_or_else(|| "no vCPU".to_string())
    }

    /// Writes the owed TLB operations and code ranges into the data page. Only here, with the
    /// vCPU at a stub exit (or new), does the host write the page.
    fn prepare_entry(&mut self, slot: &CpuSlot) {
        let op = merge(
            mem::replace(&mut self.pending, TlbOp::None),
            self.shadow.take_pending(),
        );
        let d = self.data;
        // SAFETY: this CPU's data page, while its vCPU is stopped at a stub exit or not made yet.
        let n = unsafe {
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
        if self.code.is_empty() {
            return;
        }
        self.code.sort_unstable();
        self.code.dedup();
        // At most two pages wait here: one fill per exit, plus the fill after a fault.
        debug_assert!(self.code.len() <= MAX_ICACHE_RANGES);
        let mut n = 0;
        let mut later = Vec::new();
        for va in mem::take(&mut self.code) {
            // A page flushed since its fill needs nothing, and the stub may touch only mapped pages.
            if self.shadow.leaf(va).is_none() {
                continue;
            }
            if n == MAX_ICACHE_RANGES {
                later.push(va);
                continue;
            }
            // SAFETY: as above.
            unsafe { (*d).icache_ranges[n] = [va, PAGE] };
            n += 1;
        }
        self.code = later;
        // SAFETY: as above.
        unsafe { (*d).icache_count = n as u64 };
        slot.c.icache_pages.fetch_add(n as u64, Ordering::Relaxed);
    }

    /// Runs the vCPU until it leaves through the stub. A kick or the timer stops it anywhere, so
    /// the virtual IRQ brings it into the stub before the host reads the save area (6.4).
    fn enter(&mut self, lane: &Lane, slot: &CpuSlot) -> Result<(RawExit, u64), String> {
        let hvf = lane.vm.hvf();
        let v = self.vcpu(lane)?;
        let t = Instant::now();
        loop {
            let exit = hvf.run(v);
            slot.c.exits.fetch_add(1, Ordering::Relaxed);
            match exit {
                RawExit::Canceled | RawExit::Vtimer => {
                    if exit == RawExit::Canceled {
                        slot.c.exits_kick.fetch_add(1, Ordering::Relaxed);
                    }
                    hvf.set_pending_irq(v, true);
                }
                // EL0 PMU access traps to the hypervisor here; the stub takes it to EMULATE (R28).
                RawExit::Exception(esr) if (esr >> 26) & 0x3f == EC_SYSREG => {
                    if !lane.vm.inject_el0_sync(v, esr)? {
                        return Ok((exit, t.elapsed().as_nanos() as u64));
                    }
                }
                _ => return Ok((exit, t.elapsed().as_nanos() as u64)),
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
            RawExit::Hvc(0) => {}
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
                return Ok(Next::Again);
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

/// A broken kernel's tables point outside its memory: said once per Lane (6.6).
fn log_outside_once(logged: &AtomicBool, va: u64) {
    if !logged.swap(true, Ordering::Relaxed) {
        eprintln!(
            "[host] native lane: the kernel's page tables point outside its memory (va 0x{va:x}); refused, logged once"
        );
    }
}
