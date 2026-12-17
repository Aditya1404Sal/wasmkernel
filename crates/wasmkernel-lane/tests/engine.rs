// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The engine on MiniKernel: user code at EL0, events in kwemu's format, shadow fills between.
//! One Lane at a time (one VM per process on macOS); a host without a usable hypervisor skips.

mod common;

use std::env;
use std::process::Command;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Instant;

use common::a64::{self, sr};
use common::minikernel::{KwRegs, MiniKernel, PAGE, Served, pte};
use wasmkernel_lane::contract::{AccessKind, EMULATE, Event};
use wasmkernel_lane::{Lane, LaneCpu, LaneOptions, Off, Stats};

static LOCK: Mutex<()> = Mutex::new(());

const BUDGET: u32 = Event::Budget as u32;
const SYSCALL: u32 = Event::Syscall as u32;
const FAULT: u32 = Event::Fault as u32;
const BREAKPOINT: u32 = Event::Breakpoint as u32;
const MISALIGNED: u32 = Event::Misaligned as u32;
const INTERRUPT: u32 = Event::Interrupt as u32;

const MEM_MIB: usize = 16;
const CODE: u64 = 0x40_0000;
const DATA: u64 = 0x80_0000;
const STACK: u64 = 0x7f_0000_0000;
/// The stub's and CPU 0's data page EL1 addresses (upper half, layout.rs slots at 4 GiB).
const STUB_VA: u64 = 0xffff_0001_0000_0000;
const DATA_PAGE_VA: u64 = 0xffff_0001_0000_8000;
const DAIF: u32 = a64::sysreg(3, 3, 4, 2, 1);
/// Every loop that waits for an event gives up after this many runs.
const RUNS: usize = 10_000;
/// The child of `a_ppn_outside_memory_faults_and_logs_once` runs the scenario.
const CHILD: &str = "WK_LANE_ENGINE_CHILD";

/// A MiniKernel, its Lane and CPU 0. Fields drop in order: the vCPU, the VM, then the memory.
struct Rig {
    cpu: LaneCpu,
    lane: Arc<Lane>,
    k: MiniKernel,
    _g: MutexGuard<'static, ()>,
}

fn rig() -> Option<Rig> {
    let g = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let k = MiniKernel::new(MEM_MIB);
    // SAFETY: the memory lives in `k`, which the Rig drops after the Lane.
    match unsafe { Lane::open(k.base(), k.mem_len(), 1, LaneOptions::default()) } {
        Ok(lane) => Some(Rig {
            cpu: LaneCpu::new(lane.clone(), 0),
            lane,
            k,
            _g: g,
        }),
        Err(off) => {
            println!("skipped: no usable hypervisor ({off})");
            None
        }
    }
}

impl Rig {
    /// Loads `code` at `at` and points the CPU there with a fresh stack.
    fn start(&mut self, at: u64, code: &[u32]) {
        self.k.load_code(at, code);
        self.k
            .region(STACK - 16 * PAGE, 16 * PAGE, pte::R | pte::W | pte::U);
        let r = self.k.regs_mut();
        r.pc = at;
        r.sp = STACK;
    }

    fn run(&mut self) -> u32 {
        // SAFETY: the Lane maps `k`'s memory, which holds both structs and outlives the call.
        unsafe { self.cpu.run(self.k.cpu_addr(), self.k.regs_addr()) }
    }

    /// The kernel's flushes go to the engine, as the shim forwards them.
    fn forward_flushes(&mut self) {
        for (start, end) in self.k.take_flushes() {
            self.cpu.flush(self.k.cpu_addr(), start, end);
        }
    }

    /// Runs until an event the kernel does not absorb (BUDGET, INTERRUPT, fixed faults).
    fn next(&mut self) -> u32 {
        for _ in 0..RUNS {
            let ev = self.run();
            match ev {
                BUDGET | INTERRUPT => {
                    self.k.serve(ev);
                }
                FAULT => match self.k.serve(FAULT) {
                    Served::Continue => self.forward_flushes(),
                    _ => return FAULT,
                },
                _ => return ev,
            }
        }
        panic!("no event in {RUNS} runs");
    }

    /// Runs until a SYSCALL; any other event fails the test.
    fn syscall(&mut self) {
        let ev = self.next();
        assert_eq!(ev, SYSCALL, "{}", self.describe(ev));
    }

    fn describe(&mut self, ev: u32) -> String {
        let pc = self.k.regs_mut().pc;
        let c = self.k.cpu_mut();
        format!(
            "event {ev:#x} pc 0x{pc:x} access {} addr 0x{:x} insn 0x{:x}; fatal {:?}",
            c.ev_access,
            c.ev_addr,
            c.ev_insn,
            self.cpu.fatal()
        )
    }

    fn expect_fault(&mut self, access: AccessKind, addr: u64) {
        let ev = self.run();
        assert_eq!(ev, FAULT, "{}", self.describe(ev));
        let c = self.k.cpu_mut();
        assert_eq!(
            (c.ev_kind, c.ev_access, c.ev_addr),
            (FAULT, access as u32, addr)
        );
    }
}

fn delta(after: &Stats, before: &Stats) -> Stats {
    Stats {
        exits: after.exits - before.exits,
        exits_syscall: after.exits_syscall - before.exits_syscall,
        exits_fault: after.exits_fault - before.exits_fault,
        exits_fill: after.exits_fill - before.exits_fill,
        exits_emulate: after.exits_emulate - before.exits_emulate,
        exits_preempt: after.exits_preempt - before.exits_preempt,
        exits_kick: after.exits_kick - before.exits_kick,
        exits_other: after.exits_other - before.exits_other,
        fills: after.fills - before.fills,
        batch_filled: after.batch_filled - before.batch_filled,
        flushes: after.flushes - before.flushes,
        tlbi: after.tlbi - before.tlbi,
        icache_pages: after.icache_pages - before.icache_pages,
        guest_ns: after.guest_ns - before.guest_ns,
        exit_ns: after.exit_ns - before.exit_ns,
        bad_tables: after.bad_tables - before.bad_tables,
    }
}

/// `x0 = 0; x8 = getppid; svc; if x0 == 0 brk #1; repeat`: x0 must come back answered.
fn getppid_loop() -> Vec<u32> {
    vec![
        a64::movz(0, 0, 0),
        a64::movz(8, 173, 0),
        a64::svc(0),
        a64::cbnz(0, 8),
        a64::brk(1),
        a64::b(-20),
    ]
}

#[test]
fn getppid_loop_returns_syscalls() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &getppid_loop());
    for i in 0..1000 {
        r.syscall();
        let regs = r.k.regs_mut();
        assert_eq!(regs.pc, CODE + 12, "call {i}: pc past the SVC");
        assert_eq!((regs.x[8], regs.x[0]), (173, 0), "call {i}");
        assert_eq!(r.k.serve(SYSCALL), Served::Continue);
        assert_eq!(r.k.regs_mut().x[0], 1, "the kernel's answer");
    }
    let s = r.lane.stats();
    assert!(s.exits_syscall >= 1000, "{s:?}");
}

#[test]
fn first_touch_faults_then_fills() {
    let Some(mut r) = rig() else { return };
    // A clear: the walk refuses until the kernel sets it.
    r.k.map(DATA, pte::R | pte::U);
    r.k.region(DATA, PAGE, pte::R | pte::U);
    assert!(r.k.write_user(DATA, &0x1234_5678_9abc_def0u64.to_le_bytes()));
    let mut code = a64::mov64(1, DATA).to_vec();
    code.extend([a64::ldr_x(0, 1, 0), a64::svc(0)]);
    r.start(CODE, &code);

    r.expect_fault(AccessKind::Read, DATA);
    assert_eq!(r.k.regs_mut().pc, CODE + 16, "pc at the load");
    assert_eq!(r.k.serve(FAULT), Served::Continue);
    assert_ne!(r.k.pte(DATA).unwrap() & pte::A, 0, "the kernel set A");
    r.forward_flushes();

    let before = r.lane.stats();
    assert_eq!(r.run(), SYSCALL);
    let d = delta(&r.lane.stats(), &before);
    assert_eq!(r.k.regs_mut().x[0], 0x1234_5678_9abc_def0);
    assert_eq!(
        d.exits, 1,
        "filled before entry, so only the SVC exits: {d:?}"
    );
    assert!(d.fills >= 1, "{d:?}");
}

#[test]
fn a_store_to_a_clean_page_faults_write() {
    let Some(mut r) = rig() else { return };
    // R W with D clear: reads map read-only, the store faults for write.
    r.k.map(DATA, pte::R | pte::W | pte::U | pte::A);
    r.k.region(DATA, PAGE, pte::R | pte::W | pte::U);
    let mut code = a64::mov64(1, DATA).to_vec();
    code.extend([
        a64::movz(0, 0x55, 0),
        a64::ldr_x(2, 1, 8),
        a64::str_x(0, 1, 0),
        a64::svc(0),
    ]);
    r.start(CODE, &code);

    r.expect_fault(AccessKind::Write, DATA);
    assert_eq!(r.k.regs_mut().pc, CODE + 24, "pc at the store");
    assert_eq!(r.k.serve(FAULT), Served::Continue);
    assert_ne!(r.k.pte(DATA).unwrap() & pte::D, 0, "the kernel set D");
    r.forward_flushes();
    r.syscall();
    assert_eq!(r.k.read_user(DATA, 8).unwrap(), 0x55u64.to_le_bytes());
}

/// Distinct values for every field of kw_regs but pc.
fn fill_regs(k: &mut MiniKernel, seed: u64) {
    let r = k.regs_mut();
    for (i, x) in r.x.iter_mut().enumerate() {
        *x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (i as u64) << 56 ^ i as u64;
    }
    r.sp = seed << 32 | 0xfff0;
    r.nzcv = if seed & 1 == 0 {
        0x9000_0000
    } else {
        0x6000_0000
    };
    // DN, FZ, RMode; QC, IDC and the cumulative flags.
    r.fpcr = if seed & 1 == 0 {
        0x0340_0000
    } else {
        0x0280_0000
    };
    r.fpsr = if seed & 1 == 0 {
        0x0800_009f
    } else {
        0x0000_0015
    };
    r.tpidr_el0 = 0x1122_3344_5566_7788 ^ seed;
    for (i, v) in r.v.iter_mut().enumerate() {
        *v = [seed ^ (0xa5a5 << 16 | i as u64), !seed ^ (i as u64) << 40];
    }
}

/// Compares every field but the pc.
fn same_regs(got: &KwRegs, want: &KwRegs, what: &str) {
    for i in 0..31 {
        assert_eq!(got.x[i], want.x[i], "{what}: x{i}");
    }
    assert_eq!(got.sp, want.sp, "{what}: sp");
    assert_eq!(got.nzcv, want.nzcv, "{what}: nzcv");
    assert_eq!(got.fpcr, want.fpcr, "{what}: fpcr");
    assert_eq!(got.fpsr, want.fpsr, "{what}: fpsr");
    assert_eq!(got.tpidr_el0, want.tpidr_el0, "{what}: tpidr_el0");
    for i in 0..32 {
        assert_eq!(got.v[i], want.v[i], "{what}: v{i}");
    }
}

// What the guest does to each field before its first SVC.
const X_ADD: u32 = 0x101;
const SP_ADD: u32 = 0x40;
const TPIDR_EOR: u64 = 0x5a5a_0000_ffff_1234;
const NZCV_EOR: u64 = 0xf000_0000;
// DN, FZ, RMode; QC and three cumulative flags.
const FPCR_EOR: u64 = 0x03c0_0000;
const FPSR_EOR: u64 = 0x0800_0015;
const SYSREGS: [u32; 4] = [sr::TPIDR_EL0, sr::NZCV, sr::FPCR, sr::FPSR];

/// Changes every field, SVC; then stores every field at sp (x, sp, v, the four SYSREGS), SVC.
fn every_field_code() -> (Vec<u32>, u64) {
    let mut c = vec![a64::stp_x_pre(0, 1, 31, -16)];
    for (s, k) in SYSREGS
        .into_iter()
        .zip([TPIDR_EOR, NZCV_EOR, FPCR_EOR, FPSR_EOR])
    {
        c.push(a64::mrs(0, s));
        c.extend(a64::mov64(1, k));
        c.extend([a64::eor(0, 0, 1), a64::msr(s, 0)]);
    }
    c.push(a64::ldp_x_post(0, 1, 31, 16));
    for i in 0..31 {
        c.push(a64::add_imm(i, i, X_ADD + i));
    }
    c.push(a64::add_imm(31, 31, SP_ADD));
    for i in 0..32 {
        c.push(a64::not_v(i, i));
    }
    c.push(a64::svc(0));
    let first = 4 * c.len() as u64;
    for i in (0..30).step_by(2) {
        c.push(a64::stp_x(i, i + 1, 31, 8 * i as i32));
    }
    c.extend([
        a64::str_x(30, 31, 240),
        a64::add_imm(0, 31, 0),
        a64::str_x(0, 31, 248),
    ]);
    for i in (0..32).step_by(2) {
        c.push(a64::stp_q(i, i + 1, 31, 256 + 16 * i as i32));
    }
    for (n, s) in SYSREGS.into_iter().enumerate() {
        c.extend([a64::mrs(0, s), a64::str_x(0, 31, 768 + 8 * n as u32)]);
    }
    c.extend([a64::ldr_x(0, 31, 0), a64::svc(0)]);
    (c, first)
}

#[test]
fn regs_survive_a_syscall_exactly() {
    let Some(mut r) = rig() else { return };
    let (code, first) = every_field_code();
    r.start(CODE, &code);

    // The guest changes every field: the host must see exactly the new values.
    fill_regs(&mut r.k, 2);
    r.k.regs_mut().sp = STACK - 0x100;
    let before = *r.k.regs_mut();
    r.syscall();
    let mut want = before;
    for (i, x) in want.x.iter_mut().enumerate() {
        *x = x.wrapping_add(u64::from(X_ADD) + i as u64);
    }
    want.sp += u64::from(SP_ADD);
    want.tpidr_el0 ^= TPIDR_EOR;
    want.nzcv ^= NZCV_EOR as u32;
    want.fpcr ^= FPCR_EOR as u32;
    want.fpsr ^= FPSR_EOR as u32;
    for v in &mut want.v {
        *v = v.map(|w| !w);
    }
    let got = *r.k.regs_mut();
    assert_eq!(got.pc, CODE + first);
    same_regs(&got, &want, "changed by the guest");

    // The host changes every field: the guest must see exactly the new values.
    fill_regs(&mut r.k, 7);
    let dump = STACK - 0x2000;
    r.k.regs_mut().sp = dump;
    let set = *r.k.regs_mut();
    r.syscall();
    assert_eq!(r.k.regs_mut().pc, CODE + 4 * code.len() as u64);
    let b = r.k.read_user(dump, 800).expect("the guest's dump");
    let at = |o: usize| u64::from_le_bytes(b[o..o + 8].try_into().expect("8 bytes"));
    let mut seen = set;
    for (i, x) in seen.x.iter_mut().enumerate() {
        *x = at(8 * i);
    }
    seen.sp = at(248);
    for (i, v) in seen.v.iter_mut().enumerate() {
        *v = [at(256 + 16 * i), at(264 + 16 * i)];
    }
    seen.tpidr_el0 = at(768);
    (seen.nzcv, seen.fpcr, seen.fpsr) = (at(776) as u32, at(784) as u32, at(792) as u32);
    same_regs(&seen, &set, "set by the host, as the guest saw it");
    same_regs(r.k.regs_mut(), &set, "set by the host, back out");
}

/// EL0 PMU access traps to the hypervisor on this host; the engine hands it to the stub (R28),
/// so kwemu gets EMULATE and answers ILLEGAL, as without the lane.
#[test]
fn pmu_access_at_el0_returns_emulate() {
    let Some(mut r) = rig() else { return };
    let insns = [
        a64::mrs(3, sr::PMCCNTR_EL0),
        a64::mrs(3, sr::PMCR_EL0),
        a64::mrs(3, sr::PMUSERENR_EL0),
        a64::mrs(3, sr::PMCEID0_EL0),
        a64::mrs(3, sr::PMEVCNTR0_EL0),
        a64::mrs(3, sr::PMSELR_EL0),
        a64::msr(sr::PMCR_EL0, 3),
        a64::msr(sr::PMSWINC_EL0, 3),
    ];
    let code: Vec<u32> = insns.iter().flat_map(|&i| [i, a64::svc(0)]).collect();
    r.start(CODE, &code);
    for (n, insn) in insns.into_iter().enumerate() {
        let at = CODE + 8 * n as u64;
        fill_regs(&mut r.k, n as u64 + 3);
        r.k.regs_mut().pc = at;
        let before = *r.k.regs_mut();
        let ev = r.next();
        assert_eq!(ev, EMULATE, "{insn:#010x}: {}", r.describe(ev));
        assert_eq!(r.k.regs_mut().pc, at, "{insn:#010x}: pc at it");
        assert_eq!(r.k.cpu_mut().ev_addr, at);
        same_regs(r.k.regs_mut(), &before, &format!("{insn:#010x}"));
        // kwemu would raise SIGILL; past the instruction, the machine runs on.
        r.k.regs_mut().pc = at + 4;
        r.syscall();
        assert_eq!(r.k.regs_mut().pc, at + 8);
    }
    assert!(r.lane.stats().exits_emulate >= insns.len() as u64);
}

#[test]
fn udf_returns_emulate_with_pc_at_it() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::nop(), a64::udf(0x1234), a64::svc(0)]);
    assert_eq!(r.next(), EMULATE);
    assert_eq!(r.k.regs_mut().pc, CODE + 4);
    assert!(r.lane.stats().exits_emulate >= 1);
}

#[test]
fn brk_is_breakpoint_with_its_insn() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::nop(), a64::brk(0x1234), a64::svc(0)]);
    let ev = r.next();
    assert_eq!(ev, BREAKPOINT, "{}", r.describe(ev));
    assert_eq!(r.k.regs_mut().pc, CODE + 4);
    let c = r.k.cpu_mut();
    assert_eq!(c.ev_kind, BREAKPOINT);
    assert_eq!(c.ev_insn, 0xD420_0000 | 0x1234 << 5);
    assert_eq!(c.ev_addr, CODE + 4);
}

#[test]
fn an_unaligned_ldxr_is_misaligned() {
    let Some(mut r) = rig() else { return };
    r.k.map(DATA, pte::USER_RW);
    // Aligned: runs. Across 16 bytes (facts row j3): MISALIGNED at the address.
    let mut code = a64::mov64(1, DATA + 8).to_vec();
    code.extend([a64::ldxr(0, 1), a64::svc(0)]);
    code.extend(a64::mov64(1, DATA + 12));
    code.extend([a64::ldxr(0, 1), a64::svc(0)]);
    r.start(CODE, &code);
    r.syscall();
    let ev = r.next();
    assert_eq!(ev, MISALIGNED, "{}", r.describe(ev));
    assert_eq!(r.k.regs_mut().pc, CODE + 40, "pc at the LDXR");
    let c = r.k.cpu_mut();
    assert_eq!((c.ev_kind, c.ev_addr), (MISALIGNED, DATA + 12));
}

#[test]
fn pc_top_byte_is_cleared_and_pc_at_2_pow_48_faults_exec() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::svc(0), a64::svc(0)]);
    r.k.regs_mut().pc = 0xa5 << 56 | CODE;
    r.syscall();
    assert_eq!(r.k.regs_mut().pc, CODE + 4, "the tag is gone");

    for pc in [1 << 48, STUB_VA, !3] {
        r.k.regs_mut().pc = pc;
        let before = r.lane.stats();
        r.expect_fault(AccessKind::Exec, pc);
        assert_eq!(
            delta(&r.lane.stats(), &before).exits,
            0,
            "refused before entry"
        );
        assert_eq!(r.k.regs_mut().pc, pc);
    }
}

#[test]
fn the_upper_half_and_unmapped_addresses_fault() {
    let Some(mut r) = rig() else { return };
    let targets = [
        0x5000_0000,
        DATA,
        STUB_VA,
        DATA_PAGE_VA,
        1 << 48,
        0x00ff_0000_0000_0000,
        0xffff_ffff_ffff_f000,
    ];
    let mut at = CODE;
    for addr in targets {
        for access in [AccessKind::Read, AccessKind::Write, AccessKind::Exec] {
            let op = match access {
                AccessKind::Read => a64::ldr_x(0, 1, 0),
                AccessKind::Write => a64::str_x(0, 1, 0),
                AccessKind::Exec => a64::br(1),
            };
            let mut code = a64::mov64(1, addr).to_vec();
            code.extend([op, a64::svc(0)]);
            // A fresh page each time: the kernel would flush a page it rewrites.
            r.start(at, &code);
            r.expect_fault(access, addr);
            let want_pc = if access == AccessKind::Exec {
                addr
            } else {
                at + 16
            };
            assert_eq!(r.k.regs_mut().pc, want_pc, "{access:?} 0x{addr:x}");
            assert!(
                matches!(r.k.serve(FAULT), Served::Segv { .. }),
                "the kernel has nothing there"
            );
            at += PAGE;
        }
    }
}

#[test]
fn hvc_smc_msr_el1_eret_at_el0_return_emulate() {
    let Some(mut r) = rig() else { return };
    let insns = [
        a64::hvc(0),
        a64::smc(0),
        a64::msr(sr::TPIDR_EL1, 0),
        a64::mrs(0, sr::TPIDR_EL1),
        a64::eret(),
        a64::msr(DAIF, 0),
    ];
    let mut at = CODE;
    for insn in insns {
        r.start(at, &[a64::nop(), insn, a64::svc(0)]);
        let ev = r.next();
        assert_eq!(ev, EMULATE, "0x{insn:08x}: {}", r.describe(ev));
        assert_eq!(r.k.regs_mut().pc, at + 4, "0x{insn:08x}");
        at += PAGE;
    }
}

#[test]
fn a_ppn_outside_memory_faults_and_logs_once() {
    if env::var_os(CHILD).is_some() {
        return ppn_outside_memory_child();
    }
    let _g = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let out = Command::new(env::current_exe().expect("test binary"))
        .args([
            "--exact",
            "a_ppn_outside_memory_faults_and_logs_once",
            "--nocapture",
            "--test-threads",
            "1",
        ])
        .env(CHILD, "1")
        .output()
        .expect("run the child");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "child failed:\n{stdout}\n{stderr}");
    if let Some(line) = stdout.lines().find(|l| l.starts_with("skipped:")) {
        println!("{line}");
        return;
    }
    let logged = stderr
        .lines()
        .filter(|l| l.contains("[host] native lane:") && l.contains("outside"))
        .count();
    assert_eq!(logged, 1, "one log line for two refusals:\n{stderr}");
}

fn ppn_outside_memory_child() {
    let Some(mut r) = rig() else { return };
    let len = r.k.mem_len() as u64;
    // A user leaf whose page starts at the end of memory.
    r.k.set_pte(DATA, (len >> 12) << pte::PPN_SHIFT | pte::V | pte::USER_RW);
    let mut code = a64::mov64(1, DATA).to_vec();
    code.extend([a64::ldr_x(0, 1, 0), a64::svc(0)]);
    r.start(CODE, &code);
    for _ in 0..2 {
        r.expect_fault(AccessKind::Read, DATA);
    }
    let s = r.lane.stats();
    assert_eq!(s.bad_tables, 2, "{s:?}");
}

#[test]
fn wfi_and_wfe_do_not_exit() {
    let Some(mut r) = rig() else { return };
    r.start(
        CODE,
        &[
            a64::wfi(),
            a64::wfe(),
            a64::wfe(),
            a64::wfe(),
            a64::wfi(),
            a64::svc(0),
        ],
    );
    let before = r.lane.stats();
    r.syscall();
    assert_eq!(r.k.regs_mut().pc, CODE + 24);
    let d = delta(&r.lane.stats(), &before);
    assert_eq!(
        d.exits,
        d.exits_fill + 1,
        "only fills and the SVC exit: {d:?}"
    );
}

#[test]
fn a_second_open_in_the_process_is_vm_taken() {
    let Some(r) = rig() else { return };
    let other = MiniKernel::new(4);
    // SAFETY: `other` outlives both calls; the second never maps it.
    let second = unsafe { Lane::open(other.base(), other.mem_len(), 1, LaneOptions::default()) };
    assert_eq!(second.err(), Some(Off::VmTaken));
    let Rig { cpu, lane, k, _g } = r;
    drop(cpu);
    drop(lane);
    drop(k);
    // SAFETY: `other` outlives the Lane, dropped at the end of this block.
    let again = unsafe { Lane::open(other.base(), other.mem_len(), 1, LaneOptions::default()) };
    assert!(again.is_ok(), "the slot is free again: {:?}", again.err());
}

#[test]
fn a_flushed_page_faults_again() {
    let Some(mut r) = rig() else { return };
    r.k.map(DATA, pte::USER_RW);
    // read; munmap(DATA, 4096); read again
    let mut code = a64::mov64(1, DATA).to_vec();
    code.extend([a64::ldr_x(0, 1, 0), a64::svc(0)]);
    r.start(CODE, &code);
    r.syscall();
    let r0 = r.k.regs_mut();
    r0.x[8] = 215;
    r0.x[0] = DATA;
    r0.x[1] = PAGE;
    assert_eq!(r.k.serve(SYSCALL), Served::Continue);
    assert_eq!(r.k.regs_mut().x[0], 0, "munmap");
    r.forward_flushes();
    // The same load again: the stale TLB entry must be gone.
    let r1 = r.k.regs_mut();
    r1.pc = CODE + 16;
    r1.x[1] = DATA;
    r.expect_fault(AccessKind::Read, DATA);
    assert!(r.lane.stats().tlbi >= 1);
}

#[test]
fn set_pgd_drops_every_translation() {
    let Some(mut r) = rig() else { return };
    r.k.map(DATA, pte::USER_RW);
    let mut code = a64::mov64(1, DATA).to_vec();
    code.extend([a64::ldr_x(0, 1, 0), a64::svc(0)]);
    r.start(CODE, &code);
    r.syscall();
    // An empty address space: the code page is gone too.
    let root = r.k.alloc_page();
    r.k.cpu_mut().pgd = root;
    r.cpu.set_pgd(r.k.cpu_addr(), root);
    r.k.regs_mut().pc = CODE + 16;
    r.expect_fault(AccessKind::Exec, CODE + 16);
}

#[test]
fn remap_maps_new_memory_in_place_of_the_old() {
    let Some(r) = rig() else { return };
    let Rig { cpu, lane, k, _g } = r;
    drop(cpu);
    let mut k2 = MiniKernel::new(8);
    k2.load_code(CODE, &[a64::movz(0, 42, 0), a64::svc(0)]);
    k2.regs_mut().pc = CODE;
    // SAFETY: no vCPU exists; `k2` outlives the Lane, dropped first below.
    unsafe { lane.remap(k2.base(), k2.mem_len()) };
    let mut cpu = LaneCpu::new(lane.clone(), 0);
    // SAFETY: the Lane now maps `k2`'s memory, which holds both structs.
    let ev = unsafe { cpu.run(k2.cpu_addr(), k2.regs_addr()) };
    assert_eq!(ev, SYSCALL, "fatal {:?}", cpu.fatal());
    assert_eq!(k2.regs_mut().x[0], 42);
    drop(cpu);
    drop(lane);
    drop((k, k2));
}

#[test]
fn select_takes_version_1_only() {
    let Some(mut r) = rig() else { return };
    assert_eq!(r.cpu.select(1, 0x3ff), 0);
    assert_eq!(r.cpu.select(2, 0), -22);
    assert_eq!(r.cpu.select(0, 0), -22);
}

#[test]
fn the_spike_numbers_hold() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::movz(8, 173, 0), a64::svc(0), a64::b(-8)]);
    for _ in 0..1000 {
        r.syscall();
        r.k.serve(SYSCALL);
    }
    let mut ns = Vec::with_capacity(100_000);
    while ns.len() < 100_000 {
        let t = Instant::now();
        let ev = r.run();
        r.k.serve(ev);
        let took = t.elapsed().as_nanos() as u64;
        if ev == SYSCALL {
            ns.push(took);
        } else {
            assert_eq!(ev, BUDGET, "{}", r.describe(ev));
        }
    }
    ns.sort_unstable();
    let median = ns[ns.len() / 2];
    println!(
        "getppid round trip over 10^5 calls: median {median} ns, p10 {} ns, p90 {} ns, p99 {} ns",
        ns[ns.len() / 10],
        ns[ns.len() * 9 / 10],
        ns[ns.len() * 99 / 100]
    );
    assert!(median < 2000, "median {median} ns");
}
