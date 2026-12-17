// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A64 encoders for test guests. Registers are numbers (31 is XZR or SP, by instruction);
//! branch offsets are bytes from the instruction.

/// A system register as MRS and MSR encode it (o0, op1, CRn, CRm, op2; op0 is 2 or 3).
pub const fn sysreg(op0: u32, op1: u32, crn: u32, crm: u32, op2: u32) -> u32 {
    ((op0 - 2) << 14) | (op1 << 11) | (crn << 7) | (crm << 3) | op2
}

pub mod sr {
    use super::sysreg;

    pub const MIDR_EL1: u32 = sysreg(3, 0, 0, 0, 0);
    pub const MPIDR_EL1: u32 = sysreg(3, 0, 0, 0, 5);
    pub const REVIDR_EL1: u32 = sysreg(3, 0, 0, 0, 6);
    pub const ID_AA64PFR0_EL1: u32 = sysreg(3, 0, 0, 4, 0);
    pub const ID_AA64ISAR0_EL1: u32 = sysreg(3, 0, 0, 6, 0);
    pub const ID_AA64MMFR0_EL1: u32 = sysreg(3, 0, 0, 7, 0);
    pub const TPIDR_EL1: u32 = sysreg(3, 0, 13, 0, 4);
    pub const CTR_EL0: u32 = sysreg(3, 3, 0, 0, 1);
    pub const DCZID_EL0: u32 = sysreg(3, 3, 0, 0, 7);
    pub const TPIDR_EL0: u32 = sysreg(3, 3, 13, 0, 2);
    pub const CNTFRQ_EL0: u32 = sysreg(3, 3, 14, 0, 0);
    pub const CNTVCT_EL0: u32 = sysreg(3, 3, 14, 0, 2);
    pub const CNTV_CTL_EL0: u32 = sysreg(3, 3, 14, 3, 1);
    pub const CNTV_CVAL_EL0: u32 = sysreg(3, 3, 14, 3, 2);
    pub const NZCV: u32 = sysreg(3, 3, 4, 2, 0);
    pub const DIT: u32 = sysreg(3, 3, 4, 2, 5);
    pub const SSBS: u32 = sysreg(3, 3, 4, 2, 6);
    pub const FPCR: u32 = sysreg(3, 3, 4, 4, 0);
    pub const FPSR: u32 = sysreg(3, 3, 4, 4, 1);
    pub const PMCR_EL0: u32 = sysreg(3, 3, 9, 12, 0);
    pub const PMSWINC_EL0: u32 = sysreg(3, 3, 9, 12, 4);
    pub const PMSELR_EL0: u32 = sysreg(3, 3, 9, 12, 5);
    pub const PMCEID0_EL0: u32 = sysreg(3, 3, 9, 12, 6);
    pub const PMCCNTR_EL0: u32 = sysreg(3, 3, 9, 13, 0);
    pub const PMUSERENR_EL0: u32 = sysreg(3, 3, 9, 14, 0);
    pub const PMEVCNTR0_EL0: u32 = sysreg(3, 3, 14, 8, 0);
}

fn r(n: u32) -> u32 {
    assert!(n < 32, "register {n}");
    n
}

pub fn movz(rd: u32, imm16: u16, hw: u32) -> u32 {
    assert!(hw < 4);
    0xD280_0000 | hw << 21 | (imm16 as u32) << 5 | r(rd)
}

pub fn movk(rd: u32, imm16: u16, hw: u32) -> u32 {
    assert!(hw < 4);
    0xF280_0000 | hw << 21 | (imm16 as u32) << 5 | r(rd)
}

/// MOVZ and three MOVKs: any 64-bit value into `rd`.
pub fn mov64(rd: u32, imm: u64) -> [u32; 4] {
    [
        movz(rd, imm as u16, 0),
        movk(rd, (imm >> 16) as u16, 1),
        movk(rd, (imm >> 32) as u16, 2),
        movk(rd, (imm >> 48) as u16, 3),
    ]
}

pub fn add_imm(rd: u32, rn: u32, imm12: u32) -> u32 {
    assert!(imm12 < 4096);
    0x9100_0000 | imm12 << 10 | r(rn) << 5 | r(rd)
}

pub fn sub_imm(rd: u32, rn: u32, imm12: u32) -> u32 {
    assert!(imm12 < 4096);
    0xD100_0000 | imm12 << 10 | r(rn) << 5 | r(rd)
}

/// LDR Xt, [Xn, #off] with an unsigned offset that is a multiple of 8.
pub fn ldr_x(rt: u32, rn: u32, off: u32) -> u32 {
    assert!(off.is_multiple_of(8) && off / 8 < 4096);
    0xF940_0000 | (off / 8) << 10 | r(rn) << 5 | r(rt)
}

/// STR Xt, [Xn, #off] with an unsigned offset that is a multiple of 8.
pub fn str_x(rt: u32, rn: u32, off: u32) -> u32 {
    assert!(off.is_multiple_of(8) && off / 8 < 4096);
    0xF900_0000 | (off / 8) << 10 | r(rn) << 5 | r(rt)
}

/// A signed pair offset in bytes, as the 7-bit field scaled by `size`.
fn imm7(off: i32, size: i32) -> u32 {
    assert!(
        off % size == 0 && (-64..64).contains(&(off / size)),
        "pair offset {off}"
    );
    (off / size) as u32 & 0x7f
}

/// STP Xt, Xt2, [Xn, #off]!
pub fn stp_x_pre(rt: u32, rt2: u32, rn: u32, off: i32) -> u32 {
    0xA980_0000 | imm7(off, 8) << 15 | r(rt2) << 10 | r(rn) << 5 | r(rt)
}

/// LDP Xt, Xt2, [Xn], #off
pub fn ldp_x_post(rt: u32, rt2: u32, rn: u32, off: i32) -> u32 {
    0xA8C0_0000 | imm7(off, 8) << 15 | r(rt2) << 10 | r(rn) << 5 | r(rt)
}

/// STP Xt, Xt2, [Xn, #off]
pub fn stp_x(rt: u32, rt2: u32, rn: u32, off: i32) -> u32 {
    0xA900_0000 | imm7(off, 8) << 15 | r(rt2) << 10 | r(rn) << 5 | r(rt)
}

/// STP Qt, Qt2, [Xn, #off]
pub fn stp_q(rt: u32, rt2: u32, rn: u32, off: i32) -> u32 {
    0xAD00_0000 | imm7(off, 16) << 15 | r(rt2) << 10 | r(rn) << 5 | r(rt)
}

/// EOR Xd, Xn, Xm
pub fn eor(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCA00_0000 | r(rm) << 16 | r(rn) << 5 | r(rd)
}

/// NOT Vd.16B, Vn.16B
pub fn not_v(vd: u32, vn: u32) -> u32 {
    0x6E20_5800 | r(vn) << 5 | r(vd)
}

pub fn ldxr(rt: u32, rn: u32) -> u32 {
    0xC85F_7C00 | r(rn) << 5 | r(rt)
}

pub fn b(off: i32) -> u32 {
    assert!(off % 4 == 0 && (-(1 << 27)..(1 << 27)).contains(&off));
    0x1400_0000 | ((off >> 2) as u32 & 0x03FF_FFFF)
}

pub fn br(rn: u32) -> u32 {
    0xD61F_0000 | r(rn) << 5
}

pub fn blr(rn: u32) -> u32 {
    0xD63F_0000 | r(rn) << 5
}

pub fn cbnz(rt: u32, off: i32) -> u32 {
    assert!(off % 4 == 0 && (-(1 << 20)..(1 << 20)).contains(&off));
    0xB500_0000 | ((off >> 2) as u32 & 0x7FFFF) << 5 | r(rt)
}

pub fn svc(imm: u16) -> u32 {
    0xD400_0001 | (imm as u32) << 5
}

pub fn hvc(imm: u16) -> u32 {
    0xD400_0002 | (imm as u32) << 5
}

pub fn smc(imm: u16) -> u32 {
    0xD400_0003 | (imm as u32) << 5
}

pub fn brk(imm: u16) -> u32 {
    0xD420_0000 | (imm as u32) << 5
}

pub fn udf(imm: u16) -> u32 {
    imm as u32
}

pub fn mrs(rt: u32, sysreg: u32) -> u32 {
    assert!(sysreg < 1 << 15);
    0xD530_0000 | sysreg << 5 | r(rt)
}

pub fn msr(sysreg: u32, rt: u32) -> u32 {
    assert!(sysreg < 1 << 15);
    0xD510_0000 | sysreg << 5 | r(rt)
}

pub fn dc_cvau(rt: u32) -> u32 {
    0xD50B_7B20 | r(rt)
}

pub fn ic_ivau(rt: u32) -> u32 {
    0xD50B_7520 | r(rt)
}

pub fn dc_zva(rt: u32) -> u32 {
    0xD50B_7420 | r(rt)
}

/// RDVL Xd, #imm (SVE).
pub fn rdvl(rd: u32, imm6: i32) -> u32 {
    assert!((-32..32).contains(&imm6));
    0x04BF_5000 | (imm6 as u32 & 0x3f) << 5 | r(rd)
}

/// RDSVL Xd, #imm (SME).
pub fn rdsvl(rd: u32, imm6: i32) -> u32 {
    assert!((-32..32).contains(&imm6));
    0x04BF_5800 | (imm6 as u32 & 0x3f) << 5 | r(rd)
}

/// PTRUE Pd.B (SVE), all elements.
pub fn ptrue_b(pd: u32) -> u32 {
    assert!(pd < 16);
    0x2518_E3E0 | pd
}

/// SMSTART (SME): MSR SVCRSMZA, #1.
pub fn smstart() -> u32 {
    0xD503_477F
}

pub fn dsb_ish() -> u32 {
    0xD503_3B9F
}

pub fn isb() -> u32 {
    0xD503_3FDF
}

pub fn nop() -> u32 {
    0xD503_201F
}

pub fn wfi() -> u32 {
    0xD503_207F
}

pub fn wfe() -> u32 {
    0xD503_205F
}

pub fn ret() -> u32 {
    0xD65F_03C0
}

pub fn eret() -> u32 {
    0xD69F_03E0
}
