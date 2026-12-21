// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The EL1 stub: vectors and a loop that enters EL0 and turns every EL0 exception
//! into an exit. It holds no policy and is copied into the host-only region's stub page.

use crate::layout::*;
use crate::ring::{ANSWERED, IDLE, POSTED, WITHDRAWN};
use crate::vm::TCR_EPD0;

/// The stub's way out. Not 0: HVF answers an `hvc #0` whose w0 reads as an SMCCC CPU-service
/// call (0xC1xxxxxx) itself, with no exit, and w0 holds EL0's SP there.
pub(crate) const EXIT_HVC: u16 = 2;
/// `reason` values the stub writes before `hvc #EXIT_HVC`.
pub(crate) const REASON_SYNC: u64 = 1;
pub(crate) const REASON_PREEMPT: u64 = 2;
/// The ring thread's, never the stub's: it posts why the machine must end (`ring.rs`).
pub(crate) const REASON_RING_FATAL: u64 = 3;
/// An EL1 exception (or an EL0 FIQ, SError, AArch32 one) exits with `hvc #FATAL_HVC` and touches
/// no memory, so a broken stub mapping cannot loop.
pub(crate) const FATAL_HVC: u16 = 1;
const _: () = assert!(EXIT_HVC != 0 && EXIT_HVC != FATAL_HVC);
// Take stores xzr; the ring's moves the stub makes are ring::step's.
const _: () = assert!(IDLE == 0 && POSTED < 4096 && ANSWERED < 4096 && WITHDRAWN < 4096);
/// The lower-EL AArch64 synchronous vector's offset from VBAR_EL1 (Arm ARM D1.10.2).
pub(crate) const EL0_SYNC_VECTOR: u64 = 0x400;

/// The save area's pairs are stored with STP: each pair's second field follows its first.
const _: () = {
    assert!(OFF_X == 0);
    assert!(OFF_SP_EL0 == OFF_X + 31 * 8);
    assert!(OFF_SPSR == OFF_ELR + 8);
    assert!(OFF_FAR == OFF_ESR + 8);
    assert!(OFF_FPSR == OFF_FPCR + 8);
    assert!(OFF_STACK + STACK_BYTES == 4096);
};

/// Vector 0 holds, after its branch, the stub's length and its entry's offset: one global symbol
/// only, since the linker may move a symbol that ends a block.
const LEN_AT: usize = 8;
const ENTRY_AT: usize = 16;

// Vectors at offset 0 (VBAR_EL1 = the stub page). SP_EL1 is the top of the data page's stack while
// EL0 runs and the data page's base while the stub runs, so the save area is SP-relative.
core::arch::global_asm!(
    ".text",
    ".p2align 12",
    ".globl _wk_lane_stub_start",
    "_wk_lane_stub_start:",
    // Current EL with SP0, current EL with SPx: the stub itself faulted.
    "b Lwk_fatal",
    ".p2align 3",
    ".quad Lwk_end - _wk_lane_stub_start",
    ".quad Lwk_entry - _wk_lane_stub_start",
    ".p2align 7",
    ".rept 7",
    "b Lwk_fatal",
    ".p2align 7",
    ".endr",
    // Lower EL, AArch64: sync, IRQ, then FIQ and SError; lower EL, AArch32.
    "b Lwk_el0_sync",
    ".p2align 7",
    "b Lwk_el0_irq",
    ".p2align 7",
    ".rept 6",
    "b Lwk_fatal",
    ".p2align 7",
    ".endr",
    // WFI and WFE are skipped here; everything else saves EL0's state.
    "Lwk_el0_sync:",
    "sub sp, sp, #{top}",
    "stp x0, x1, [sp, #{x}]",
    "mrs x0, esr_el1",
    "lsr x1, x0, #26",
    "cmp x1, #0x01",
    "b.ne 1f",
    "mrs x0, elr_el1",
    "add x0, x0, #4",
    "msr elr_el1, x0",
    "ldp x0, x1, [sp, #{x}]",
    "add sp, sp, #{top}",
    "eret",
    "1:",
    "mov x1, #{sync}",
    "b Lwk_save",
    "Lwk_el0_irq:",
    "sub sp, sp, #{top}",
    "stp x0, x1, [sp, #{x}]",
    "mov x1, #{preempt}",
    // x0 and x1 are saved; x1 holds the reason until the exit.
    "Lwk_save:",
    "stp x2, x3, [sp, #({x} + 16)]",
    "stp x4, x5, [sp, #({x} + 32)]",
    "stp x6, x7, [sp, #({x} + 48)]",
    "stp x8, x9, [sp, #({x} + 64)]",
    "stp x10, x11, [sp, #({x} + 80)]",
    "stp x12, x13, [sp, #({x} + 96)]",
    "stp x14, x15, [sp, #({x} + 112)]",
    "stp x16, x17, [sp, #({x} + 128)]",
    "stp x18, x19, [sp, #({x} + 144)]",
    "stp x20, x21, [sp, #({x} + 160)]",
    "stp x22, x23, [sp, #({x} + 176)]",
    "stp x24, x25, [sp, #({x} + 192)]",
    "stp x26, x27, [sp, #({x} + 208)]",
    "stp x28, x29, [sp, #({x} + 224)]",
    "mrs x0, sp_el0",
    "stp x30, x0, [sp, #({x} + 240)]",
    "mrs x2, elr_el1",
    "mrs x3, spsr_el1",
    "stp x2, x3, [sp, #{elr}]",
    "mrs x2, esr_el1",
    "mrs x3, far_el1",
    "stp x2, x3, [sp, #{esr}]",
    "mrs x2, fpcr",
    "mrs x3, fpsr",
    "stp x2, x3, [sp, #{fpcr}]",
    "mrs x2, tpidr_el0",
    "str x2, [sp, #{tpidr}]",
    "add x2, sp, #{v}",
    "stp q0, q1, [x2, #0]",
    "stp q2, q3, [x2, #32]",
    "stp q4, q5, [x2, #64]",
    "stp q6, q7, [x2, #96]",
    "stp q8, q9, [x2, #128]",
    "stp q10, q11, [x2, #160]",
    "stp q12, q13, [x2, #192]",
    "stp q14, q15, [x2, #224]",
    "stp q16, q17, [x2, #256]",
    "stp q18, q19, [x2, #288]",
    "stp q20, q21, [x2, #320]",
    "stp q22, q23, [x2, #352]",
    "stp q24, q25, [x2, #384]",
    "stp q26, q27, [x2, #416]",
    "stp q28, q29, [x2, #448]",
    "stp q30, q31, [x2, #480]",
    // MRS CTR_EL0 (UCT = 0 traps it) is answered from the data page when the host set a value.
    "cmp x1, #{sync}",
    "b.ne Lwk_exit",
    "ldr x2, [sp, #{esr}]",
    "lsr x3, x2, #26",
    "cmp x3, #0x18",
    "b.ne Lwk_exit",
    "and x3, x2, #0x1ffffff",
    "bic x3, x3, #0x3e0",
    "mov x4, #0xc001",
    "movk x4, #0x32, lsl #16",
    "cmp x3, x4",
    "b.ne Lwk_exit",
    "ldr x4, [sp, #{ctr}]",
    "cbz x4, Lwk_exit",
    "ubfx x3, x2, #5, #5",
    "cmp x3, #31",
    "b.eq 2f",
    "str x4, [sp, x3, lsl #3]",
    "2:",
    "ldr x2, [sp, #{elr}]",
    "add x2, x2, #4",
    "str x2, [sp, #{elr}]",
    "b Lwk_resume",
    "Lwk_exit:",
    "str x1, [sp, #{reason}]",
    // A deadline left armed would end the next entry before the stub arms its own.
    "msr cntv_ctl_el0, xzr",
    // Ring mode (a spin budget): post a synchronous event and spin for its answer. An IRQ (a
    // deadline or a kick) always exits; the ring thread posts it.
    "cmp x1, #{sync}",
    "b.ne Lwk_hvc",
    "ldr x3, [sp, #{ring_spin}]",
    "cbz x3, Lwk_hvc",
    // Post: IDLE -> POSTED, the save area released with it.
    "add x2, sp, #{ring_state}",
    "mov x0, #{posted}",
    "stlr x0, [x2]",
    "mrs x4, cntvct_el0",
    "add x3, x3, x4",
    "1:",
    "ldar x0, [x2]",
    "cmp x0, #{posted}",
    "b.ne 2f",
    "mrs x4, cntvct_el0",
    "cmp x4, x3",
    "b.lo 1b",
    // Withdraw: POSTED -> WITHDRAWN, unless an answer or a recall moved the word first. An
    // exclusive pair, as CAS is ARMv8.1 (LSE); Lwk_resume's CLREX drops the monitor.
    "13:",
    "ldaxr x0, [x2]",
    "cmp x0, #{posted}",
    "b.ne 2f",
    "mov x4, #{withdrawn}",
    "stlxr w5, x4, [x2]",
    "cbnz w5, 13b",
    "b Lwk_hvc",
    "2:",
    // ANSWERED: take it (-> IDLE) and resume; WITHDRAWN (recalled): exit, and the save area
    // stays as posted.
    "cmp x0, #{answered}",
    "b.ne Lwk_hvc",
    "str xzr, [x2]",
    "b Lwk_resume",
    "Lwk_hvc:",
    "hvc #{exit}",
    "b Lwk_resume",
    // The first run starts here, with SP_EL1 at the top of the stack.
    "Lwk_entry:",
    "sub sp, sp, #{top}",
    // The host's queued TLB operations: the whole VM, else this ASID, else pages. The host enters
    // owing the VM's with TTBR0 walks off (EPD0), and only data-page loads come before they go on.
    "Lwk_resume:",
    "dsb ishst",
    "ldr x0, [sp, #{vm_flush}]",
    "cbz x0, 1f",
    "tlbi vmalle1is",
    "dsb ish",
    "mrs x0, tcr_el1",
    "bic x0, x0, #{epd0}",
    "msr tcr_el1, x0",
    "isb",
    "b 3f",
    "1:",
    "mrs x2, ttbr0_el1",
    "and x2, x2, #0xffff000000000000",
    "ldr x0, [sp, #{asid_flush}]",
    "ldr x1, [sp, #{tlbi_count}]",
    "cbnz x0, 4f",
    "cmp x1, #{max_tlbi}",
    "b.hi 4f",
    "cbz x1, 3f",
    "add x3, sp, #{tlbi_pages}",
    "2:",
    "ldr x4, [x3], #8",
    "ubfx x4, x4, #12, #44",
    "orr x4, x4, x2",
    "tlbi vae1is, x4",
    "subs x1, x1, #1",
    "b.ne 2b",
    "b 3f",
    "4:",
    "tlbi aside1is, x2",
    "3:",
    // The CPU's other vCPU ran last: entries it left on this core go. Only extra: the IS-broadcast
    // orders above carry correctness.
    "ldr x0, [sp, #{local_flush}]",
    "cbz x0, 12f",
    "mrs x2, ttbr0_el1",
    "and x2, x2, #0xffff000000000000",
    "tlbi aside1, x2",
    "str xzr, [sp, #{local_flush}]",
    "12:",
    "str xzr, [sp, #{vm_flush}]",
    "str xzr, [sp, #{asid_flush}]",
    "str xzr, [sp, #{tlbi_count}]",
    "dsb ish",
    // Clean and invalidate the queued code ranges (EL0 addresses), by the real line sizes; DC CVAU
    // and IC IVAU only if `cache_ops` asks (the host's CTR_EL0.IDC and DIC).
    "ldr x1, [sp, #{ic_count}]",
    "cbz x1, 7f",
    "mov x0, #{max_ic}",
    "cmp x1, x0",
    "csel x1, x1, x0, ls",
    "mrs x5, ctr_el0",
    "ubfx x6, x5, #16, #4",
    "mov x7, #4",
    "lsl x6, x7, x6",
    "and x8, x5, #0xf",
    "lsl x7, x7, x8",
    "ldr x10, [sp, #{cache_ops}]",
    "add x3, sp, #{ic_ranges}",
    "5:",
    "ldp x0, x4, [x3], #16",
    "add x4, x4, x0",
    "tbz x10, #{dc_bit}, 10f",
    "sub x9, x6, #1",
    "bic x8, x0, x9",
    "6:",
    "dc cvau, x8",
    "add x8, x8, x6",
    "cmp x8, x4",
    "b.lo 6b",
    "10:",
    "dsb ish",
    "tbz x10, #{ic_bit}, 11f",
    "sub x9, x7, #1",
    "bic x8, x0, x9",
    "8:",
    "ic ivau, x8",
    "add x8, x8, x7",
    "cmp x8, x4",
    "b.lo 8b",
    "11:",
    "dsb ish",
    "subs x1, x1, #1",
    "b.ne 5b",
    "str xzr, [sp, #{ic_count}]",
    "7:",
    // The slice deadline; 0 leaves the timer as it is.
    "ldr x0, [sp, #{cval}]",
    "cbz x0, 9f",
    "msr cntv_cval_el0, x0",
    "mov x0, #1",
    "msr cntv_ctl_el0, x0",
    "9:",
    "isb",
    "clrex",
    // EL0's registers from the save area, then ERET.
    "add x2, sp, #{v}",
    "ldp q0, q1, [x2, #0]",
    "ldp q2, q3, [x2, #32]",
    "ldp q4, q5, [x2, #64]",
    "ldp q6, q7, [x2, #96]",
    "ldp q8, q9, [x2, #128]",
    "ldp q10, q11, [x2, #160]",
    "ldp q12, q13, [x2, #192]",
    "ldp q14, q15, [x2, #224]",
    "ldp q16, q17, [x2, #256]",
    "ldp q18, q19, [x2, #288]",
    "ldp q20, q21, [x2, #320]",
    "ldp q22, q23, [x2, #352]",
    "ldp q24, q25, [x2, #384]",
    "ldp q26, q27, [x2, #416]",
    "ldp q28, q29, [x2, #448]",
    "ldp q30, q31, [x2, #480]",
    "ldp x2, x3, [sp, #{elr}]",
    "msr elr_el1, x2",
    // Back to EL0t with interrupts unmasked, whatever the save area says: ERET never reaches EL1.
    "bic x3, x3, #0x1f",
    "bic x3, x3, #0x3c0",
    "msr spsr_el1, x3",
    "ldp x2, x3, [sp, #{fpcr}]",
    "msr fpcr, x2",
    "msr fpsr, x3",
    "ldr x2, [sp, #{tpidr}]",
    "msr tpidr_el0, x2",
    "ldp x30, x2, [sp, #({x} + 240)]",
    "msr sp_el0, x2",
    "ldp x2, x3, [sp, #({x} + 16)]",
    "ldp x4, x5, [sp, #({x} + 32)]",
    "ldp x6, x7, [sp, #({x} + 48)]",
    "ldp x8, x9, [sp, #({x} + 64)]",
    "ldp x10, x11, [sp, #({x} + 80)]",
    "ldp x12, x13, [sp, #({x} + 96)]",
    "ldp x14, x15, [sp, #({x} + 112)]",
    "ldp x16, x17, [sp, #({x} + 128)]",
    "ldp x18, x19, [sp, #({x} + 144)]",
    "ldp x20, x21, [sp, #({x} + 160)]",
    "ldp x22, x23, [sp, #({x} + 176)]",
    "ldp x24, x25, [sp, #({x} + 192)]",
    "ldp x26, x27, [sp, #({x} + 208)]",
    "ldp x28, x29, [sp, #({x} + 224)]",
    "ldp x0, x1, [sp, #{x}]",
    "add sp, sp, #{top}",
    "eret",
    "Lwk_fatal:",
    "hvc #{fatal}",
    "b Lwk_fatal",
    "Lwk_end:",
    top = const OFF_STACK + STACK_BYTES,
    x = const OFF_X,
    elr = const OFF_ELR,
    esr = const OFF_ESR,
    fpcr = const OFF_FPCR,
    tpidr = const OFF_TPIDR_EL0,
    v = const OFF_V,
    reason = const OFF_REASON,
    ring_state = const OFF_RING_STATE,
    ring_spin = const OFF_RING_SPIN,
    local_flush = const OFF_LOCAL_FLUSH,
    posted = const POSTED,
    answered = const ANSWERED,
    withdrawn = const WITHDRAWN,
    tlbi_count = const OFF_TLBI_COUNT,
    tlbi_pages = const OFF_TLBI_PAGES,
    asid_flush = const OFF_ASID_FLUSH,
    vm_flush = const OFF_VM_FLUSH,
    epd0 = const TCR_EPD0,
    ic_count = const OFF_ICACHE_COUNT,
    ic_ranges = const OFF_ICACHE_RANGES,
    cache_ops = const OFF_CACHE_OPS,
    dc_bit = const CACHE_DC_CVAU.trailing_zeros(),
    ic_bit = const CACHE_IC_IVAU.trailing_zeros(),
    cval = const OFF_CVAL,
    ctr = const OFF_CTR_EL0,
    max_tlbi = const MAX_TLBI_PAGES,
    max_ic = const MAX_ICACHE_RANGES,
    sync = const REASON_SYNC,
    preempt = const REASON_PREEMPT,
    fatal = const FATAL_HVC,
    exit = const EXIT_HVC,
);

unsafe extern "C" {
    static wk_lane_stub_start: u8;
}

/// The word at `at` in the stub's first vector.
fn header(at: usize) -> usize {
    let p = std::ptr::with_exposed_provenance::<u64>(
        (&raw const wk_lane_stub_start).expose_provenance() + at,
    );
    // SAFETY: an 8-aligned word inside vector 0's padding, in this binary's read-only text.
    unsafe { p.read() as usize }
}

/// The stub's machine code; its vectors are at offset 0.
pub(crate) fn code() -> &'static [u8] {
    let start = (&raw const wk_lane_stub_start).expose_provenance();
    // SAFETY: the block from the start symbol is the stub, `header(LEN_AT)` bytes long, in this
    // binary's text, mapped read-only for the life of the process.
    unsafe { std::slice::from_raw_parts(std::ptr::with_exposed_provenance(start), header(LEN_AT)) }
}

/// Where the first run starts, from the stub's start.
pub(crate) fn entry_offset() -> usize {
    header(ENTRY_AT)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn word(at: usize) -> u32 {
        let c = code();
        u32::from_le_bytes([c[at], c[at + 1], c[at + 2], c[at + 3]])
    }

    #[test]
    fn the_stub_fits_one_page_with_its_vectors_first() {
        let c = code();
        assert!(c.len() > 0x800 && c.len() <= 4096, "{} bytes", c.len());
        assert!(entry_offset() > 0x800 && entry_offset() < c.len());
        assert!(entry_offset().is_multiple_of(4));
        // Every vector slot starts with a branch (B: 0b000101 in bits 31..26).
        for slot in 0..16 {
            assert_eq!(word(slot * 0x80) >> 26, 0b000101, "vector {slot}");
        }
        // The fatal path ends the code: hvc #FATAL_HVC; b back to it.
        let end = c.len();
        assert_eq!(word(end - 8), 0xD400_0002 | u32::from(FATAL_HVC) << 5);
        assert_eq!(word(end - 4), 0x17ff_ffff);
    }

    #[test]
    fn the_stub_exits_off_the_smccc_conduit() {
        let imms: Vec<u16> = (0..code().len() / 4)
            .map(|i| word(4 * i))
            .filter(|&w| w & 0xFFE0_001F == 0xD400_0002)
            .map(|w| (w >> 5) as u16)
            .collect();
        assert_eq!(imms, [EXIT_HVC, FATAL_HVC]);
    }

    #[test]
    fn the_stub_clears_spsr_mode_and_daif_before_eret() {
        // msr spsr_el1, x3, after bic x3, x3, #0x1f and bic x3, x3, #0x3c0.
        let words: Vec<u32> = (0..code().len() / 4).map(|i| word(4 * i)).collect();
        let at = words
            .iter()
            .position(|&w| w == 0xD518_4003)
            .expect("msr spsr_el1, x3");
        assert_eq!(words[at - 2..at], [0x927b_e863, 0x9276_ec63]);
    }

    #[test]
    fn the_stub_turns_ttbr0_walks_on_only_after_the_vm_flush() {
        let words: Vec<u32> = (0..code().len() / 4).map(|i| word(4 * i)).collect();
        let at = words
            .iter()
            .position(|&w| w == 0xD508_831F)
            .expect("tlbi vmalle1is");
        // dsb ish; mrs x0, tcr_el1; bic x0, x0, #EPD0; msr tcr_el1, x0; isb: its one TCR write.
        assert_eq!(
            words[at + 1..at + 6],
            [
                0xD503_3B9F,
                0xD538_2040,
                0x9278_F800,
                0xD518_2040,
                0xD503_3FDF
            ]
        );
        assert_eq!(words.iter().filter(|&&w| w == 0xD518_2040).count(), 1);
        // From the entry to the flush, loads and stores use SP (the data page, TTBR1), and no DC
        // or IC names an address: with EPD0 = 1 a TTBR0 address would fault.
        for &w in &words[entry_offset() / 4..at] {
            if (w >> 25) & 0b101 == 0b100 {
                assert_eq!((w >> 5) & 31, 31, "0x{w:08x} is not SP-relative");
            }
            assert_ne!(w & 0xFFF8_F000, 0xD508_7000, "0x{w:08x} is a DC or IC");
        }
    }
}
