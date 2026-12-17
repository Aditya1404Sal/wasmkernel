// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Checks of the shared test helpers: the A64 encoder against the assembler, and MiniKernel's
//! structures, tables and syscalls against the contract and kw_emu.h. No hypervisor needed.

mod common;

use std::mem::{offset_of, size_of};
use std::sync::atomic::Ordering;

use common::a64::{self, sr};
use common::minikernel::{KW_SLICE, KwCpu, KwRegs, MMAP_BASE, MiniKernel, Served, pte};
use wasmkernel_lane::contract::{self, AccessKind, Event};

#[test]
fn a64_matches_the_assembler() {
    // Words from `clang -target aarch64-apple-darwin -c` and `objdump -d` of the same instructions.
    let cases = [
        (a64::movz(3, 0x1234, 1), 0xd2a2_4683),
        (a64::movk(30, 0xbeef, 3), 0xf2f7_ddfe),
        (a64::movz(0, 1, 0), 0xd280_0020),
        (a64::add_imm(1, 2, 0xfff), 0x913f_fc41),
        (a64::add_imm(31, 31, 16), 0x9100_43ff),
        (a64::sub_imm(3, 3, 1), 0xd100_0463),
        (a64::sub_imm(0, 1, 0xfff), 0xd13f_fc20),
        (a64::ldr_x(5, 6, 32760), 0xf97f_fcc5),
        (a64::ldr_x(0, 1, 0), 0xf940_0020),
        (a64::str_x(7, 8, 8), 0xf900_0507),
        (a64::ldxr(9, 10), 0xc85f_7d49),
        (a64::b(8), 0x1400_0002),
        (a64::b(-4), 0x17ff_ffff),
        (a64::cbnz(11, 16), 0xb500_008b),
        (a64::cbnz(0, -8), 0xb5ff_ffc0),
        (a64::svc(0), 0xd400_0001),
        (a64::svc(0xffff), 0xd41f_ffe1),
        (a64::brk(5), 0xd420_00a0),
        (a64::udf(0x1234), 0x0000_1234),
        (a64::hvc(0x108), 0xd400_2102),
        (a64::mrs(0, sr::MIDR_EL1), 0xd538_0000),
        (a64::mrs(1, sr::CNTFRQ_EL0), 0xd53b_e001),
        (a64::mrs(2, sr::CNTVCT_EL0), 0xd53b_e042),
        (a64::mrs(3, sr::CTR_EL0), 0xd53b_0023),
        (a64::mrs(4, sr::DCZID_EL0), 0xd53b_00e4),
        (a64::mrs(5, sr::ID_AA64ISAR0_EL1), 0xd538_0605),
        (a64::msr(sr::TPIDR_EL1, 9), 0xd518_d089),
        (a64::msr(sr::CNTV_CVAL_EL0, 1), 0xd51b_e341),
        (a64::msr(sr::CNTV_CVAL_EL0, 0), 0xd51b_e340),
        (a64::msr(sr::CNTV_CTL_EL0, 31), 0xd51b_e33f),
        (a64::mrs(5, sr::CNTV_CTL_EL0), 0xd53b_e325),
        (a64::mrs(9, sr::TPIDR_EL1), 0xd538_d089),
        (a64::dc_cvau(0), 0xd50b_7b20),
        (a64::ic_ivau(1), 0xd50b_7521),
        (a64::dc_zva(2), 0xd50b_7422),
        (a64::dsb_ish(), 0xd503_3b9f),
        (a64::isb(), 0xd503_3fdf),
        (a64::wfi(), 0xd503_207f),
        (a64::wfe(), 0xd503_205f),
        (a64::ret(), 0xd65f_03c0),
        (a64::blr(1), 0xd63f_0020),
        (a64::blr(17), 0xd63f_0220),
        (a64::mrs(0, sr::DIT), 0xd53b_42a0),
        (a64::msr(sr::DIT, 0), 0xd51b_42a0),
        (a64::mrs(2, sr::SSBS), 0xd53b_42c2),
        (a64::msr(sr::SSBS, 2), 0xd51b_42c2),
        (a64::mrs(3, sr::MPIDR_EL1), 0xd538_00a3),
        (a64::mrs(4, sr::REVIDR_EL1), 0xd538_00c4),
        (a64::mrs(5, sr::ID_AA64PFR0_EL1), 0xd538_0405),
        (a64::mrs(6, sr::ID_AA64MMFR0_EL1), 0xd538_0706),
        (a64::mrs(17, sr::CTR_EL0), 0xd53b_0031),
        (a64::mrs(30, sr::CTR_EL0), 0xd53b_003e),
        (a64::mrs(31, sr::CTR_EL0), 0xd53b_003f),
        (a64::rdvl(0, 1), 0x04bf_5020),
        (a64::rdsvl(0, 1), 0x04bf_5820),
        (a64::ptrue_b(0), 0x2518_e3e0),
        (a64::smstart(), 0xd503_477f),
        (a64::eret(), 0xd69f_03e0),
    ];
    for (i, (got, want)) in cases.into_iter().enumerate() {
        assert_eq!(
            got, want,
            "case {i}: 0x{got:08x}, the assembler gives 0x{want:08x}"
        );
    }
    let mov = a64::mov64(7, 0x1122_3344_5566_7788);
    assert_eq!(mov[0], a64::movz(7, 0x7788, 0));
    assert_eq!(mov[3], a64::movk(7, 0x1122, 3));
}

#[test]
fn kw_structs_match_the_contract() {
    use contract::{cpu, regs};
    assert_eq!(offset_of!(KwCpu, phys_base), cpu::PHYS_BASE);
    assert_eq!(offset_of!(KwCpu, pgd), cpu::PGD);
    assert_eq!(offset_of!(KwCpu, irq_pending), cpu::IRQ_PENDING);
    assert_eq!(offset_of!(KwCpu, budget), cpu::BUDGET);
    assert_eq!(offset_of!(KwCpu, icount), cpu::ICOUNT);
    assert_eq!(offset_of!(KwCpu, ev_kind), cpu::EV_KIND);
    assert_eq!(offset_of!(KwCpu, ev_access), cpu::EV_ACCESS);
    assert_eq!(offset_of!(KwCpu, ev_addr), cpu::EV_ADDR);
    assert_eq!(offset_of!(KwCpu, ev_insn), cpu::EV_INSN);
    assert_eq!(offset_of!(KwCpu, jit_busy), cpu::JIT_BUSY);
    assert_eq!(offset_of!(KwCpu, flush_all), cpu::FLUSH_ALL);
    assert_eq!(offset_of!(KwRegs, x), regs::X0);
    assert_eq!(offset_of!(KwRegs, sp), regs::SP);
    assert_eq!(offset_of!(KwRegs, pc), regs::PC);
    assert_eq!(offset_of!(KwRegs, nzcv), regs::NZCV);
    assert_eq!(offset_of!(KwRegs, fpcr), regs::FPCR);
    assert_eq!(offset_of!(KwRegs, fpsr), regs::FPSR);
    assert_eq!(offset_of!(KwRegs, tpidr_el0), regs::TPIDR_EL0);
    assert_eq!(offset_of!(KwRegs, v), regs::V0);
    assert_eq!(size_of::<KwRegs>(), regs::SIZE);
}

#[test]
fn map_writes_sv48_ptes_as_kw_emu_h_says() {
    assert_eq!(
        [
            pte::V,
            pte::R,
            pte::W,
            pte::X,
            pte::U,
            pte::G,
            pte::A,
            pte::D
        ],
        [1, 2, 4, 8, 16, 32, 64, 128]
    );
    let mut k = MiniKernel::new(4);
    assert_eq!(k.base() as usize % (16 << 10), 0, "16 KiB aligned");
    let cpu = k.cpu_addr();
    assert_eq!(k.load_pa(cpu), 0, "phys_base");
    let va = 0x0000_7f12_3456_7000_u64;
    let pa = k.map(va, pte::USER_RW);
    let mut table = k.load_pa(cpu + contract::cpu::PGD as u64);
    for level in [3, 2, 1] {
        let e = k.load_pa(table + ((va >> (12 + 9 * level)) & 511) * 8);
        assert_eq!(e & 0x3ff, pte::V, "a table entry has V alone");
        table = (e >> 10) << 12;
    }
    let leaf = k.load_pa(table + ((va >> 12) & 511) * 8);
    assert_eq!(leaf, ((pa >> 12) << 10) | pte::V | pte::USER_RW);
    assert_eq!(k.pa_of(va + 0x10), Some(pa + 0x10));
    k.set_flags(va, pte::R | pte::U);
    assert_eq!(
        k.pte(va),
        Some(((pa >> 12) << 10) | pte::V | pte::R | pte::U)
    );
}

fn syscall(k: &mut MiniKernel, nr: u64, args: [u64; 6]) -> Served {
    let r = k.regs_mut();
    r.x[8] = nr;
    r.x[..6].copy_from_slice(&args);
    k.serve(Event::Syscall as u32)
}

fn fault(k: &mut MiniKernel, addr: u64, access: AccessKind) -> Served {
    let c = k.cpu_mut();
    c.ev_addr = addr;
    c.ev_access = access as u32;
    k.serve(Event::Fault as u32)
}

#[test]
fn serve_runs_the_syscalls_and_demand_maps() {
    let mut k = MiniKernel::new(8);
    let buf = 0x40_0000;
    k.map(buf, pte::USER_RW);
    assert!(k.write_user(buf, b"hi\n"));
    assert_eq!(syscall(&mut k, 64, [1, buf, 3, 0, 0, 0]), Served::Continue);
    assert_eq!(k.regs_mut().x[0], 3);
    assert_eq!(k.output(), b"hi\n");
    assert_eq!(
        syscall(&mut k, 64, [1, 0x5000_0000, 3, 0, 0, 0]),
        Served::Continue
    );
    assert_eq!(k.regs_mut().x[0] as i64, -14, "EFAULT");

    syscall(&mut k, 173, [0; 6]);
    assert_eq!(k.regs_mut().x[0], 1, "getppid");
    syscall(&mut k, 999, [0; 6]);
    assert_eq!(k.regs_mut().x[0] as i64, -38, "ENOSYS");
    syscall(&mut k, 113, [1, buf, 0, 0, 0, 0]);
    assert_eq!(k.regs_mut().x[0], 0, "clock_gettime");
    let ts = k.read_user(buf, 16).unwrap();
    assert_ne!(ts, [0; 16]);

    // mmap(0, 8192, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)
    syscall(&mut k, 222, [0, 8192, 3, 0x22, u64::MAX, 0]);
    let m = k.regs_mut().x[0];
    assert_eq!(m, MMAP_BASE);
    assert_eq!(k.pte(m), None, "mapped on demand only");
    assert_eq!(fault(&mut k, m + 8, AccessKind::Read), Served::Continue);
    let e = k.pte(m).unwrap();
    assert_eq!(e & (pte::A | pte::D), pte::A, "a read sets A only");
    assert!(k.take_flushes().is_empty(), "a new page needs no flush");
    assert_eq!(fault(&mut k, m + 8, AccessKind::Write), Served::Continue);
    assert_eq!(k.pte(m).unwrap() & pte::D, pte::D, "a write sets D");
    assert_eq!(
        k.take_flushes(),
        [(m, m + 4096)],
        "A/D on a mapped page flushes it (F10)"
    );

    // A mapped page that lacks a right its region grants gets it on a fault.
    let r = MMAP_BASE + (64 << 20);
    k.region(r, 4096, pte::R | pte::W | pte::U);
    k.map(r, pte::R | pte::U | pte::A);
    assert_eq!(fault(&mut k, r, AccessKind::Write), Served::Continue);
    assert_eq!(
        k.pte(r).unwrap() & (pte::W | pte::D),
        pte::W | pte::D,
        "W added with D"
    );
    assert_eq!(k.take_flushes(), [(r, r + 4096)]);
    assert_eq!(
        fault(&mut k, m + 8, AccessKind::Exec),
        Served::Segv {
            addr: m + 8,
            access: AccessKind::Exec as u32
        }
    );
    assert!(matches!(
        fault(&mut k, 0x5000_0000, AccessKind::Read),
        Served::Segv { .. }
    ));

    // munmap of the first page punches a hole and asks for a flush
    fault(&mut k, m + 4096, AccessKind::Write);
    syscall(&mut k, 215, [m, 4096, 0, 0, 0, 0]);
    assert_eq!(k.regs_mut().x[0], 0);
    assert_eq!(k.pa_of(m), None);
    assert!(k.pa_of(m + 4096).is_some());
    assert_eq!(k.take_flushes(), [(m, m + 4096)]);
    assert!(matches!(
        fault(&mut k, m, AccessKind::Read),
        Served::Segv { .. }
    ));
    assert_eq!(fault(&mut k, m + 4096, AccessKind::Read), Served::Continue);

    k.cpu_mut().budget = 0;
    assert_eq!(k.serve(Event::Budget as u32), Served::Continue);
    assert_eq!(k.cpu_mut().budget, KW_SLICE);
    k.irq_word().store(1 << 24, Ordering::SeqCst);
    assert_eq!(k.serve(Event::Interrupt as u32), Served::Continue);
    assert_eq!(k.irq_word().load(Ordering::SeqCst), 0);
    assert_eq!(k.serve(Event::Illegal as u32), Served::Other(3));
    assert_eq!(k.serve(contract::EMULATE), Served::Other(0x100));
    assert_eq!(syscall(&mut k, 94, [7, 0, 0, 0, 0, 0]), Served::Exit(7));
}

#[test]
fn load_code_maps_user_exec_pages() {
    let mut k = MiniKernel::new(4);
    let code: Vec<u32> = (0..1100).map(|_| a64::nop()).collect();
    k.load_code(0x10_0000, &code);
    assert_eq!(k.pte(0x10_0000).unwrap() & 0x3ff, pte::V | pte::USER_RX);
    assert!(
        k.pa_of(0x10_1000).is_some(),
        "code spills onto a second page"
    );
    let pa = k.pa_of(0x10_0000).unwrap();
    assert_eq!(k.load_pa(pa) as u32, a64::nop());
}
