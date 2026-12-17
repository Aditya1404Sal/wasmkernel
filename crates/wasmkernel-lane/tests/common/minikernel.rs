// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A tiny kernel for engine tests: its memory plays the wasm memory and holds `kw_cpu`, `kw_regs` and Sv48
//! user tables as kw_emu.h lays them out; it serves a few syscalls and demand-maps faults, as the spike did.

use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::slice;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use wasmkernel_lane::contract::{AccessKind, Event};

/// Sv48 PTE bits (kw_emu.h:24-33): a valid entry with R = W = X = 0 points to the next level.
pub mod pte {
    pub const V: u64 = 1 << 0;
    pub const R: u64 = 1 << 1;
    pub const W: u64 = 1 << 2;
    pub const X: u64 = 1 << 3;
    pub const U: u64 = 1 << 4;
    pub const G: u64 = 1 << 5;
    pub const A: u64 = 1 << 6;
    pub const D: u64 = 1 << 7;
    /// The PPN (physical address >> 12) is bits 10..53.
    pub const PPN_SHIFT: u32 = 10;
    pub const PPN_MASK: u64 = (1 << 44) - 1;

    pub const USER_R: u64 = R | U | A;
    pub const USER_RW: u64 = R | W | U | A | D;
    pub const USER_RX: u64 = R | X | U | A;
}

pub const PAGE: u64 = 4096;
pub const CPU_PA: u64 = 0x1000;
pub const IRQ_PA: u64 = 0x1800;
pub const REGS_PA: u64 = 0x2000;
const FIRST_FREE: u64 = 0x4000;
/// Anonymous mmap regions start here, each on its own 2 MiB.
pub const MMAP_BASE: u64 = 0x10_0000_0000;
/// The kernel's slice (F7): `serve` refills the budget with it after BUDGET and INTERRUPT.
pub const KW_SLICE: u64 = 200_000;
const VA_LIMIT: u64 = 1 << 48;
/// The host page size on Apple Silicon: `hv_vm_map` takes whole host pages.
const ALIGN: usize = 16 << 10;

const EFAULT: i64 = 14;
const ENODEV: i64 = 19;
const EINVAL: i64 = 22;
const ENOSYS: i64 = 38;
const MAP_ANONYMOUS: u64 = 0x20;
const PROT_READ: u64 = 1;
const PROT_WRITE: u64 = 2;
const PROT_EXEC: u64 = 4;

/// `struct kw_cpu`'s public part (kw_emu.h:149-160); the kernel's pointers are 8 bytes.
#[repr(C)]
pub struct KwCpu {
    pub phys_base: u64,
    pub pgd: u64,
    /// A pointer: the interrupt word's physical address.
    pub irq_pending: u64,
    pub budget: u64,
    pub icount: u64,
    pub ev_kind: u32,
    pub ev_access: u32,
    pub ev_addr: u64,
    pub ev_insn: u64,
    pub jit_busy: u32,
    pub flush_all: u32,
}

/// `struct kw_regs` (kw_emu.h:86-105, F1).
#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub struct KwRegs {
    pub x: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub nzcv: u32,
    pub fpcr: u32,
    pub fpsr: u32,
    _pad: u32,
    pub tpidr_el0: u64,
    pub v: [[u64; 2]; 32],
}

/// What `serve` did with an event.
#[derive(Debug, PartialEq, Eq)]
pub enum Served {
    /// Handled: forward `take_flushes` to the engine, then run again.
    Continue,
    /// exit or exit_group, with the status.
    Exit(i32),
    /// A fault that no region allows.
    Segv { addr: u64, access: u32 },
    /// An event this kernel leaves to the test: ILLEGAL, BREAKPOINT, MISALIGNED, EMULATE.
    Other(u32),
}

struct Region {
    start: u64,
    end: u64,
    flags: u64,
}

pub struct MiniKernel {
    mem: *mut u8,
    len: u64,
    next: u64,
    free: Vec<u64>,
    regions: Vec<Region>,
    mmap_next: u64,
    flushes: Vec<(u64, u64)>,
    out: Vec<u8>,
}

impl MiniKernel {
    /// `mem_mib` MiB of zeroed memory, 16 KiB aligned, with the CPU, the registers and an empty root table.
    pub fn new(mem_mib: usize) -> MiniKernel {
        assert!(mem_mib > 0);
        let len = mem_mib << 20;
        let layout = Layout::from_size_align(len, ALIGN).expect("memory layout");
        // SAFETY: the layout's size is not zero.
        let mem = unsafe { alloc_zeroed(layout) };
        assert!(!mem.is_null(), "MiniKernel: out of host memory");
        let mut k = MiniKernel {
            mem,
            len: len as u64,
            next: FIRST_FREE,
            free: Vec::new(),
            regions: Vec::new(),
            mmap_next: MMAP_BASE,
            flushes: Vec::new(),
            out: Vec::new(),
        };
        let root = k.alloc_page();
        let cpu = k.cpu_mut();
        cpu.pgd = root;
        cpu.irq_pending = IRQ_PA;
        cpu.budget = KW_SLICE;
        k
    }

    pub fn base(&self) -> *mut u8 {
        self.mem
    }

    pub fn mem_len(&self) -> usize {
        self.len as usize
    }

    pub fn cpu_addr(&self) -> u64 {
        CPU_PA
    }

    pub fn regs_addr(&self) -> u64 {
        REGS_PA
    }

    pub fn cpu_mut(&mut self) -> &mut KwCpu {
        // SAFETY: CPU_PA is 8-aligned with room for KwCpu inside memory that lives as long as
        // `self`; all-zero bytes are a valid KwCpu; `&mut self` makes this the only borrow.
        unsafe { &mut *self.mem.add(CPU_PA as usize).cast::<KwCpu>() }
    }

    pub fn regs_mut(&mut self) -> &mut KwRegs {
        // SAFETY: REGS_PA is 16-aligned with room for KwRegs inside memory that lives as long as
        // `self`; all-zero bytes are a valid KwRegs; `&mut self` makes this the only borrow.
        unsafe { &mut *self.mem.add(REGS_PA as usize).cast::<KwRegs>() }
    }

    /// The interrupt word `kw_cpu.irq_pending` points to.
    pub fn irq_word(&self) -> &AtomicU32 {
        // SAFETY: IRQ_PA is 4-aligned inside memory that lives as long as `self`.
        unsafe { AtomicU32::from_ptr(self.mem.add(IRQ_PA as usize).cast()) }
    }

    /// The 8 bytes at physical address `pa`, as the engine's walker reads them.
    pub fn load_pa(&self, pa: u64) -> u64 {
        self.word(pa).load(Ordering::Acquire)
    }

    pub fn output(&self) -> &[u8] {
        &self.out
    }

    /// Ranges the kernel unmapped since the last call: the test forwards each to the engine's `flush`.
    pub fn take_flushes(&mut self) -> Vec<(u64, u64)> {
        std::mem::take(&mut self.flushes)
    }

    fn word(&self, pa: u64) -> &AtomicU64 {
        assert!(
            pa.is_multiple_of(8) && pa + 8 <= self.len,
            "physical address 0x{pa:x}"
        );
        // SAFETY: checked inside memory and 8-aligned; the memory lives as long as `self`.
        unsafe { AtomicU64::from_ptr(self.mem.add(pa as usize).cast()) }
    }

    fn bytes_mut(&mut self, pa: u64, n: u64) -> &mut [u8] {
        assert!(pa + n <= self.len, "physical range 0x{pa:x} + {n}");
        // SAFETY: checked inside memory; `&mut self` makes this the only borrow.
        unsafe { slice::from_raw_parts_mut(self.mem.add(pa as usize), n as usize) }
    }

    /// A zeroed page.
    pub fn alloc_page(&mut self) -> u64 {
        if let Some(pa) = self.free.pop() {
            self.bytes_mut(pa, PAGE).fill(0);
            return pa;
        }
        assert!(self.next + PAGE <= self.len, "MiniKernel memory is full");
        let pa = self.next;
        self.next += PAGE;
        pa
    }

    fn leaf_pte(pa: u64, flags: u64) -> u64 {
        ((pa >> 12) << pte::PPN_SHIFT) | flags | pte::V
    }

    fn pte_pa(e: u64) -> u64 {
        ((e >> pte::PPN_SHIFT) & pte::PPN_MASK) << 12
    }

    fn index(va: u64, level: u32) -> u64 {
        (va >> (12 + 9 * level)) & 511
    }

    /// The physical address of `va`'s last-level entry, if its tables exist.
    fn find_slot(&self, va: u64) -> Option<u64> {
        let mut table = self.load_pa(CPU_PA + 8);
        for level in [3, 2, 1] {
            let e = self.load_pa(table + Self::index(va, level) * 8);
            if e & pte::V == 0 {
                return None;
            }
            assert!(
                e & (pte::R | pte::W | pte::X) == 0,
                "a leaf above the last level"
            );
            table = Self::pte_pa(e);
        }
        Some(table + Self::index(va, 0) * 8)
    }

    fn make_slot(&mut self, va: u64) -> u64 {
        assert!(va < VA_LIMIT, "user address 0x{va:x}");
        let mut table = self.load_pa(CPU_PA + 8);
        for level in [3, 2, 1] {
            let slot = table + Self::index(va, level) * 8;
            let e = self.load_pa(slot);
            table = if e & pte::V == 0 {
                let next = self.alloc_page();
                self.word(slot)
                    .store(Self::leaf_pte(next, 0), Ordering::Release);
                next
            } else {
                Self::pte_pa(e)
            };
        }
        table + Self::index(va, 0) * 8
    }

    /// The last-level entry for `va`, valid or not.
    pub fn pte(&self, va: u64) -> Option<u64> {
        self.find_slot(va).map(|s| self.load_pa(s))
    }

    /// Where `va` lives in memory, if a valid leaf maps it.
    pub fn pa_of(&self, va: u64) -> Option<u64> {
        let e = self.pte(va)?;
        (e & pte::V != 0).then(|| Self::pte_pa(e) | (va & (PAGE - 1)))
    }

    /// Maps a fresh zeroed page at `va` with `flags` (V is added); returns its physical address.
    pub fn map(&mut self, va: u64, flags: u64) -> u64 {
        assert!(va.is_multiple_of(PAGE), "unaligned page 0x{va:x}");
        let pa = self.alloc_page();
        let slot = self.make_slot(va);
        self.word(slot)
            .store(Self::leaf_pte(pa, flags), Ordering::Release);
        pa
    }

    /// Writes `e` as `va`'s last-level entry as is, making its tables as needed.
    pub fn set_pte(&mut self, va: u64, e: u64) {
        let slot = self.make_slot(va);
        self.word(slot).store(e, Ordering::Release);
    }

    /// Replaces the flags of `va`'s leaf, keeping its page (V is added).
    pub fn set_flags(&mut self, va: u64, flags: u64) {
        let slot = self.find_slot(va).expect("no table for the address");
        let e = self.load_pa(slot);
        assert!(e & pte::V != 0, "no leaf at 0x{va:x}");
        self.word(slot)
            .store(Self::leaf_pte(Self::pte_pa(e), flags), Ordering::Release);
    }

    /// Declares `[start, start + len)` a region whose pages a fault maps with `flags`.
    pub fn region(&mut self, start: u64, len: u64, flags: u64) {
        self.regions.push(Region {
            start,
            end: start + len,
            flags,
        });
    }

    /// Writes A64 code at `va`, mapping missing pages read and exec for the user.
    pub fn load_code(&mut self, va: u64, code: &[u32]) {
        let bytes: Vec<u8> = code.iter().flat_map(|w| w.to_le_bytes()).collect();
        let end = va + bytes.len() as u64;
        let mut page = va & !(PAGE - 1);
        while page < end {
            if self.pa_of(page).is_none() {
                self.map(page, pte::USER_RX);
            }
            page += PAGE;
        }
        assert!(self.write_user(va, &bytes), "load_code at 0x{va:x}");
    }

    /// The kernel's copy to user memory: any mapped page, or one a region can map.
    pub fn write_user(&mut self, va: u64, data: &[u8]) -> bool {
        let mut done = 0;
        while done < data.len() {
            let at = va + done as u64;
            let Some(pa) = self.user_pa(at) else {
                return false;
            };
            let n = ((PAGE - (at & (PAGE - 1))) as usize).min(data.len() - done);
            self.bytes_mut(pa, n as u64)
                .copy_from_slice(&data[done..done + n]);
            done += n;
        }
        true
    }

    /// The kernel's copy from user memory.
    pub fn read_user(&mut self, va: u64, len: usize) -> Option<Vec<u8>> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let at = va + out.len() as u64;
            let pa = self.user_pa(at)?;
            let n = ((PAGE - (at & (PAGE - 1))) as usize).min(len - out.len());
            out.extend_from_slice(self.bytes_mut(pa, n as u64));
        }
        Some(out)
    }

    fn user_pa(&mut self, va: u64) -> Option<u64> {
        if va >= VA_LIMIT {
            return None;
        }
        if let Some(pa) = self.pa_of(va) {
            return Some(pa);
        }
        let flags = self.region_flags(va)?;
        let pa = self.map(va & !(PAGE - 1), flags | pte::A | pte::D);
        Some(pa | (va & (PAGE - 1)))
    }

    fn region_flags(&self, va: u64) -> Option<u64> {
        self.regions
            .iter()
            .find(|r| (r.start..r.end).contains(&va))
            .map(|r| r.flags)
    }

    /// Handles what `run` returned. After `Continue`, forward `take_flushes` before the next run.
    pub fn serve(&mut self, event: u32) -> Served {
        const BUDGET: u32 = Event::Budget as u32;
        const SYSCALL: u32 = Event::Syscall as u32;
        const FAULT: u32 = Event::Fault as u32;
        const INTERRUPT: u32 = Event::Interrupt as u32;
        match event {
            SYSCALL => self.syscall(),
            FAULT => {
                let cpu = self.cpu_mut();
                let (addr, access) = (cpu.ev_addr, cpu.ev_access);
                if self.fix_fault(addr, access) {
                    Served::Continue
                } else {
                    Served::Segv { addr, access }
                }
            }
            BUDGET | INTERRUPT => {
                if event == INTERRUPT {
                    self.irq_word().store(0, Ordering::SeqCst);
                }
                self.cpu_mut().budget = KW_SLICE;
                Served::Continue
            }
            other => Served::Other(other),
        }
    }

    /// The fault path, as the kernel's (F10): map the page, or add A (D for a write) and the right
    /// the region grants to the mapped page and flush it locally.
    fn fix_fault(&mut self, addr: u64, access: u32) -> bool {
        let page = addr & !(PAGE - 1);
        if page >= VA_LIMIT {
            return false;
        }
        let Some(flags) = self.region_flags(page) else {
            return false;
        };
        let (need, ad) = match access {
            a if a == AccessKind::Write as u32 => (pte::W, pte::A | pte::D),
            a if a == AccessKind::Exec as u32 => (pte::X, pte::A),
            _ => (pte::R, pte::A),
        };
        if flags & need == 0 {
            return false;
        }
        match self.find_slot(page) {
            Some(slot) if self.load_pa(slot) & pte::V != 0 => {
                self.word(slot).fetch_or(need | ad, Ordering::AcqRel);
                self.flushes.push((page, page + PAGE));
            }
            _ => {
                self.map(page, flags | ad);
            }
        }
        true
    }

    fn syscall(&mut self) -> Served {
        let r = self.regs_mut();
        let nr = r.x[8];
        let a = [r.x[0], r.x[1], r.x[2], r.x[3], r.x[4], r.x[5]];
        let ret = match nr {
            64 => self.sys_write(a[1], a[2]),
            93 | 94 => return Served::Exit(a[0] as i32),
            113 => self.sys_clock_gettime(a[1]),
            173 => 1,
            215 => self.sys_munmap(a[0], a[1]),
            222 => self.sys_mmap(a[1], a[2], a[3]),
            _ => -ENOSYS,
        };
        self.regs_mut().x[0] = ret as u64;
        Served::Continue
    }

    fn sys_write(&mut self, buf: u64, len: u64) -> i64 {
        let len = len.min(1 << 20) as usize;
        match self.read_user(buf, len) {
            Some(bytes) => {
                self.out.extend_from_slice(&bytes);
                len as i64
            }
            None => -EFAULT,
        }
    }

    fn sys_clock_gettime(&mut self, tp: u64) -> i64 {
        let mut ts = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: `ts` is a valid out-pointer.
        unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) };
        let mut b = [0u8; 16];
        b[..8].copy_from_slice(&ts.tv_sec.to_le_bytes());
        b[8..].copy_from_slice(&ts.tv_nsec.to_le_bytes());
        if self.write_user(tp, &b) { 0 } else { -EFAULT }
    }

    fn sys_mmap(&mut self, len: u64, prot: u64, flags: u64) -> i64 {
        if flags & MAP_ANONYMOUS == 0 {
            return -ENODEV;
        }
        if len == 0 || len > 1 << 40 {
            return -EINVAL;
        }
        let mut rights = pte::U;
        if prot & (PROT_READ | PROT_WRITE) != 0 {
            rights |= pte::R;
        }
        if prot & PROT_WRITE != 0 {
            rights |= pte::W;
        }
        if prot & PROT_EXEC != 0 {
            rights |= pte::X;
        }
        let va = self.mmap_next;
        let len = len.next_multiple_of(PAGE);
        self.mmap_next += len.next_multiple_of(2 << 20);
        self.region(va, len, rights);
        va as i64
    }

    fn sys_munmap(&mut self, addr: u64, len: u64) -> i64 {
        if !addr.is_multiple_of(PAGE) || len == 0 || addr >= VA_LIMIT {
            return -EINVAL;
        }
        let end = addr
            .saturating_add(len.next_multiple_of(PAGE))
            .min(VA_LIMIT);
        let mut page = addr;
        while page < end {
            if let Some(slot) = self.find_slot(page) {
                let e = self.word(slot).swap(0, Ordering::AcqRel);
                if e & pte::V != 0 {
                    self.free.push(Self::pte_pa(e));
                }
            }
            page += PAGE;
        }
        let mut kept = Vec::new();
        for r in self.regions.drain(..) {
            if r.end <= addr || r.start >= end {
                kept.push(r);
                continue;
            }
            if r.start < addr {
                kept.push(Region { end: addr, ..r });
            }
            if r.end > end {
                kept.push(Region { start: end, ..r });
            }
        }
        self.regions = kept;
        self.flushes.push((addr, end));
        0
    }
}

impl Drop for MiniKernel {
    fn drop(&mut self) {
        let layout = Layout::from_size_align(self.len as usize, ALIGN).expect("memory layout");
        // SAFETY: `mem` came from alloc_zeroed with this layout and is freed once.
        unsafe { dealloc(self.mem, layout) };
    }
}
