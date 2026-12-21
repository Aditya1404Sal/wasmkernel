// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The engine on MiniKernel: user code at EL0, events in kwemu's format, shadow fills between.
//! Only on arm64 macOS, the lane's one backend; one Lane at a time, and no usable hypervisor skips.
#![cfg(all(target_arch = "aarch64", target_os = "macos"))]

mod common;

use std::cell::Cell;
use std::env;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use common::a64::{self, sr};
use common::minikernel::{KW_SLICE, KwCpu, KwRegs, MiniKernel, PAGE, Served, pte};
use wasmkernel_lane::contract::{AccessKind, EMULATE, Event};
use wasmkernel_lane::{HostCpu, Lane, LaneCpu, LaneOptions, Off, RingMode, Stats};

static LOCK: Mutex<()> = Mutex::new(());

thread_local! {
    /// On while `check_mode_is_clean_over_the_engine_tests` reruns guests on this thread.
    static SWEEP: Cell<bool> = const { Cell::new(false) };
    /// Runs the sweep checked.
    static SWEEP_RUNS: Cell<u64> = const { Cell::new(0) };
}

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
/// Set in a child of this binary (`run_child`): the test runs its scenario.
const CHILD: &str = "WK_LANE_ENGINE_CHILD";

/// A MiniKernel, its Lane and CPU 0. Fields drop in order: the vCPU, the VM, then the memory.
struct Rig {
    cpu: LaneCpu,
    lane: Arc<Lane>,
    k: MiniKernel,
    /// In the check-mode sweep: every run must leave no confirmed mismatch.
    strict: bool,
    _g: MutexGuard<'static, ()>,
}

/// A Rig in the environment's ring mode (`test_rings`).
fn rig() -> Option<Rig> {
    rig_with(LaneOptions {
        rings: test_rings(),
        ..LaneOptions::default()
    })
}

/// The engine tests' ring mode: `WASMKERNEL_TEST_LANE_RINGS` (auto, off or on), else exits only
/// (the default), so the suite runs in each mode.
fn test_rings() -> RingMode {
    match env::var("WASMKERNEL_TEST_LANE_RINGS").as_deref() {
        Ok("on") => RingMode::On,
        Ok("auto") => RingMode::Auto,
        Ok("off") | Err(_) => RingMode::Off,
        Ok(v) => panic!("WASMKERNEL_TEST_LANE_RINGS={v}: auto, off or on"),
    }
}

/// The default is exits only: a CPU takes a ring only when asked.
#[test]
fn the_default_ring_mode_is_exits_only() {
    assert_eq!(RingMode::default(), RingMode::Off);
    assert_eq!(LaneOptions::default().rings, RingMode::Off);
}

/// Exit mode whatever the environment says: for tests of exits themselves.
fn exits_only() -> LaneOptions {
    LaneOptions {
        rings: RingMode::Off,
        ..LaneOptions::default()
    }
}

/// A Rig with options; the check-mode sweep turns check mode on.
fn rig_with(mut o: LaneOptions) -> Option<Rig> {
    let g = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let strict = SWEEP.get();
    o.check |= strict;
    let k = MiniKernel::new(MEM_MIB);
    // SAFETY: the memory lives in `k`, which the Rig drops after the Lane.
    match unsafe { Lane::open(k.base(), k.mem_len(), 1, o) } {
        Ok(lane) => Some(Rig {
            cpu: LaneCpu::new(lane.clone(), 0),
            lane,
            k,
            strict,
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
        let ev = unsafe { self.cpu.run(self.k.cpu_addr(), self.k.regs_addr()) };
        if self.strict {
            SWEEP_RUNS.set(SWEEP_RUNS.get() + 1);
            let n = self.lane.stats().check_mismatches;
            assert_eq!(
                n,
                0,
                "check mode confirmed a mismatch: {}",
                self.describe(ev)
            );
        }
        ev
    }

    /// One run with a slice long enough that only the guest's own event ends it.
    fn run_alone(&mut self) -> u32 {
        self.k.cpu_mut().budget = 1_000_000_000;
        self.run()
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
        relevels: after.relevels - before.relevels,
        flushes: after.flushes - before.flushes,
        tlbi: after.tlbi - before.tlbi,
        icache_pages: after.icache_pages - before.icache_pages,
        guest_ns: after.guest_ns - before.guest_ns,
        exit_ns: after.exit_ns - before.exit_ns,
        bad_tables: after.bad_tables - before.bad_tables,
        check_mismatches: after.check_mismatches - before.check_mismatches,
        check_stale: after.check_stale - before.check_stale,
        ring_on: after.ring_on - before.ring_on,
        ring_off: after.ring_off - before.ring_off,
        events_ring: after.events_ring - before.events_ring,
        events_exit: after.events_exit - before.events_exit,
        withdrawn: after.withdrawn - before.withdrawn,
        ring_thread_ns: after.ring_thread_ns - before.ring_thread_ns,
    }
}

/// `n` events came back, each by one exit or through the ring, and no other exit (a deadline, a
/// kick) happened: in exit mode, `exits == n`.
fn assert_events(d: &Stats, n: u64, what: &str) {
    assert_eq!(
        (d.exits, d.events_exit + d.events_ring),
        (d.events_exit, n),
        "{what}: {d:?}"
    );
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

/// Every stub exit reaches the host, whatever EL0 left in its registers: HVF answers an
/// `hvc #0` whose w0 reads as an SMCCC CPU-service call (0xC1xxxxxx) itself, with no exit.
#[test]
fn every_user_stack_reaches_the_host() {
    let mut lost = Vec::new();
    let mut r = rig();
    for hi in [0, 0xffff_0000_0000u64] {
        for top in 0..=255u64 {
            let Some(rr) = &mut r else { return };
            let sp = hi | top << 24 | 0xe10;
            rr.start(CODE, &[a64::svc(0), a64::b(0)]);
            let regs = rr.k.regs_mut();
            (regs.sp, regs.x[0]) = (sp, sp);
            // The SVC's SYNC exit, then the deadline's PREEMPT exit.
            rr.k.cpu_mut().budget = 5_000_000;
            let first = rr.run();
            rr.k.cpu_mut().budget = 200_000;
            let second = if first == SYSCALL { rr.run() } else { first };
            if (first, second) != (SYSCALL, BUDGET) {
                lost.push(format!("sp {sp:#x}: {first:#x} then {second:#x}"));
                // A fatal ends the CPU: the next value gets a new one.
                drop(r.take());
                r = rig();
            }
        }
    }
    assert!(
        lost.is_empty(),
        "{} of 512 lost an exit: {lost:#?}",
        lost.len()
    );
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
    assert_events(&d, 1, "filled before entry, so only the SVC comes back");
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

/// EL0 PMU access traps to the hypervisor on this host; the engine hands it to the stub,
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
    // Aligned: runs. Across 16 bytes: MISALIGNED at the address.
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

/// Runs test `name` alone in a child of this binary with `CHILD` set, to read its stderr.
fn run_child(name: &str) -> Output {
    let _g = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    Command::new(env::current_exe().expect("test binary"))
        .args(["--exact", name, "--nocapture", "--test-threads", "1"])
        .env(CHILD, "1")
        .output()
        .expect("run the child")
}

#[test]
fn a_ppn_outside_memory_faults_and_logs_once() {
    if env::var_os(CHILD).is_some() {
        return ppn_outside_memory_child();
    }
    let out = run_child("a_ppn_outside_memory_faults_and_logs_once");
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
    assert_events(&d, d.exits_fill + 1, "only fills and the SVC come back");
}

#[test]
fn a_second_open_in_the_process_is_vm_taken() {
    let Some(r) = rig() else { return };
    let other = MiniKernel::new(4);
    // SAFETY: `other` outlives both calls; the second never maps it.
    let second = unsafe { Lane::open(other.base(), other.mem_len(), 1, LaneOptions::default()) };
    assert_eq!(second.err(), Some(Off::VmTaken));
    let Rig {
        cpu, lane, k, _g, ..
    } = r;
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

/// The same tables in a memory, the word `v` at DATA, and the CPU at a load of it.
fn word_reader(k: &mut MiniKernel, v: u64) {
    k.load_code(CODE, &[a64::ldr_x(0, 1, 0), a64::svc(0)]);
    k.map(DATA, pte::USER_R);
    assert!(k.write_user(DATA, &v.to_le_bytes()));
    let r = k.regs_mut();
    (r.pc, r.x[1]) = (CODE, DATA);
}

/// A page the guest read in the old memory reads the new memory's content after a remap: stage 2
/// maps the new memory, and no translation of the old one is left.
#[test]
fn remap_maps_new_memory_in_place_of_the_old() {
    let Some(mut r) = rig() else { return };
    word_reader(&mut r.k, 0x1111);
    assert_eq!(r.run_alone(), SYSCALL);
    assert_eq!(r.k.regs_mut().x[0], 0x1111);
    let Rig {
        cpu, lane, k, _g, ..
    } = r;
    drop(cpu);
    let mut k2 = MiniKernel::new(MEM_MIB);
    word_reader(&mut k2, 0x2222);
    assert_eq!(k2.pa_of(DATA), k.pa_of(DATA), "the same page in both");
    // SAFETY: no vCPU exists; `k2` outlives the Lane, dropped first below.
    unsafe { lane.remap(k2.base(), k2.mem_len()) };
    let mut cpu = LaneCpu::new(lane.clone(), 0);
    k2.cpu_mut().budget = 1_000_000_000;
    // SAFETY: the Lane now maps `k2`'s memory, which holds both structs.
    let ev = unsafe { cpu.run(k2.cpu_addr(), k2.regs_addr()) };
    assert_eq!(ev, SYSCALL, "fatal {:?}", cpu.fatal());
    assert_eq!(k2.regs_mut().x[0], 0x2222, "the new memory's word");
    assert_eq!(lane.stats().check_mismatches, 0);
    drop(cpu);
    drop(lane);
    drop((k, k2));
}

/// While CPU 1's vCPU lives, a re-made CPU 0 with a far later clock keeps the lane's offset; once
/// no vCPU lives, the next map sets a new one, and a clock behind the counter never steps it back.
#[test]
fn a_new_offset_waits_until_no_vcpu_of_the_lane_lives() {
    let _g = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let mut k = MiniKernel::new(MEM_MIB);
    // SAFETY: the memory lives in `k`, dropped after the Lane below.
    let lane = match unsafe { Lane::open(k.base(), k.mem_len(), 2, LaneOptions::default()) } {
        Ok(lane) => lane,
        Err(off) => {
            println!("skipped: no usable hypervisor ({off})");
            return;
        }
    };
    k.load_code(
        CODE,
        &[a64::isb(), a64::mrs(0, sr::CNTVCT_EL0), a64::svc(0)],
    );
    k.cpu_mut().budget = 1_000_000_000;
    let (cpu_at, regs_at) = (k.cpu_addr(), k.regs_addr());
    let ns = |cnt: u64| (u128::from(cnt) * 1_000_000_000 / u128::from(HZ)) as u64;
    let (early, late) = (machine_clock(1_000_000_000), machine_clock(FAR_AHEAD_NS));
    // One counter read on `cpu`: the guest's CNTVCT_EL0.
    let read = |cpu: &mut LaneCpu, k: &mut MiniKernel| {
        k.regs_mut().pc = CODE;
        // SAFETY: the Lane maps `k`'s memory, which holds both structs.
        let ev = unsafe { cpu.run(cpu_at, regs_at) };
        assert_eq!(ev, SYSCALL, "fatal {:?}", cpu.fatal());
        k.regs_mut().x[0]
    };
    thread::scope(|s| {
        // CPU 1 on its own thread (L1): `true` runs the reader once, `false` drops its LaneCpu.
        let (go, runs) = std::sync::mpsc::channel::<bool>();
        let (ran, done) = std::sync::mpsc::channel::<u32>();
        let one = lane.clone();
        let cpu1 = s.spawn(move || {
            let mut cpu1 = LaneCpu::new(one, 1);
            while runs.recv() == Ok(true) {
                // SAFETY: the Lane maps the test's memory, which outlives this scope; the main
                // thread leaves it alone until `ran` answers.
                let _ = ran.send(unsafe { cpu1.run(cpu_at, regs_at) });
            }
        });
        let on_cpu1 = |k: &mut MiniKernel| {
            k.regs_mut().pc = CODE;
            go.send(true).unwrap();
            assert_eq!(done.recv().unwrap(), SYSCALL);
            k.regs_mut().x[0]
        };
        let mut cpu0 = LaneCpu::new(lane.clone(), 0);
        assert_eq!(cpu0.time_map(MAP_PA, &early), 0);
        let first = read(&mut cpu0, &mut k);
        on_cpu1(&mut k);
        drop(cpu0);
        let mut cpu0 = LaneCpu::new(lane.clone(), 0);
        assert_eq!(cpu0.time_map(MAP_PA, &late), 0);
        let c0 = read(&mut cpu0, &mut k);
        let c1 = on_cpu1(&mut k);
        assert!(
            ns(c0).abs_diff(early()) < 1_000_000_000 && c0 <= c1,
            "CPU 1 alive: CPU 0 {c0}, CPU 1 {c1} (first {first}), the early clock {} ns",
            early()
        );
        go.send(false).unwrap();
        cpu1.join().expect("CPU 1's thread");
        drop(cpu0);
        let mut cpu0 = LaneCpu::new(lane.clone(), 0);
        assert_eq!(cpu0.time_map(MAP_PA, &late), 0);
        let moved = read(&mut cpu0, &mut k);
        assert!(
            ns(moved).abs_diff(late()) < 1_000_000_000,
            "no vCPU lived: {moved}, the late clock {} ns",
            late()
        );
        drop(cpu0);
        let mut cpu0 = LaneCpu::new(lane.clone(), 0);
        assert_eq!(cpu0.time_map(MAP_PA, &early), 0);
        let after = read(&mut cpu0, &mut k);
        assert!(after >= moved, "a clock behind: {after} after {moved}");
    });
    drop(lane);
    drop(k);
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

// Time, deadlines, kicks and the time map.

/// Free bytes between kw_regs and MiniKernel's first page: room for time maps.
const MAP_PA: u64 = 0x3000;
const EFAULT: i32 = -14;
/// CNTFRQ_EL0 on Apple Silicon.
const HZ: u64 = 24_000_000;
/// A machine clock far ahead of the host's uptime, so the vtimer offset wraps below zero.
const FAR_AHEAD_NS: u64 = 10_000_000_000_000_000;

/// A machine clock as wasmkernel's: the host's monotonic clock from now, plus `base`.
fn machine_clock(base: u64) -> impl Fn() -> u64 + Sync {
    let t0 = Instant::now();
    move || base + t0.elapsed().as_nanos() as u64
}

/// The 24 bytes `time_map` writes.
#[derive(Debug)]
struct TimeMap {
    counter: u64,
    ns: u64,
    mult: u32,
    shift: u32,
}

impl TimeMap {
    fn read(k: &MiniKernel, pa: u64) -> TimeMap {
        let ms = k.load_pa(pa + 16);
        TimeMap {
            counter: k.load_pa(pa),
            ns: k.load_pa(pa + 8),
            mult: ms as u32,
            shift: (ms >> 32) as u32,
        }
    }

    /// The vDSO's conversion (kernel patch 0003): a counter behind the map counts as no time.
    fn ns_at(&self, cnt: u64) -> u64 {
        let delta = u128::from(cnt.saturating_sub(self.counter));
        self.ns + ((delta * u128::from(self.mult)) >> self.shift) as u64
    }
}

/// The interrupt word as another thread sees it: by address, so the Rig stays borrowable.
fn word_at(k: &MiniKernel) -> usize {
    k.irq_word().as_ptr() as usize
}

fn word(addr: usize) -> &'static AtomicU32 {
    // SAFETY: the address of MiniKernel's interrupt word, whose memory outlives every scoped
    // thread that uses it; it is only accessed atomically.
    unsafe { AtomicU32::from_ptr(addr as *mut u32) }
}

/// Sets its flag when dropped, also while a failed assertion unwinds, so helper threads stop.
struct StopOnDrop<'a>(&'a AtomicBool);

impl Drop for StopOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::SeqCst);
    }
}

/// Spins until `ready()`; false if `stop` was set first.
fn wait_for(stop: &AtomicBool, ready: impl Fn() -> bool) -> bool {
    while !ready() {
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        std::hint::spin_loop();
    }
    true
}

/// Median, 99th percentile and maximum of `v`, sorted in place.
fn spread(v: &mut [u64]) -> (u64, u64, u64) {
    v.sort_unstable();
    (v[v.len() / 2], v[v.len() * 99 / 100], v[v.len() - 1])
}

#[test]
fn a_spinning_guest_returns_budget_within_a_slice() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::b(0)]);
    // The first slice also maps the code page.
    assert_eq!(r.run(), BUDGET, "{}", r.describe(BUDGET));
    let mut took = Vec::new();
    for i in 0..100 {
        let c = r.k.cpu_mut();
        c.budget = 200_000;
        let icount = c.icount;
        let t = Instant::now();
        let ev = r.run();
        let ns = t.elapsed().as_nanos() as u64;
        assert_eq!(ev, BUDGET, "slice {i}: {}", r.describe(ev));
        let c = r.k.cpu_mut();
        assert_eq!(c.budget, 0, "slice {i}");
        let charged = c.icount - icount;
        assert!(
            (200_000..=ns).contains(&charged),
            "slice {i}: icount raised by {charged} ns in {ns} ns"
        );
        assert!(
            (100_000..=300_000).contains(&ns),
            "slice {i}: BUDGET after {ns} ns"
        );
        assert_eq!(r.k.regs_mut().pc, CODE);
        took.push(ns);
    }
    let (median, p99, max) = spread(&mut took);
    println!(
        "slice of 200,000 ns over 100 slices: BUDGET after median {median} ns, p99 {p99} ns, max {max} ns, min {} ns",
        took[0]
    );
    assert!(r.lane.stats().exits_preempt >= 100);
}

#[test]
fn budget_zero_on_entry_returns_at_once() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::b(0)]);
    fill_regs(&mut r.k, 5);
    r.k.regs_mut().pc = CODE;
    let regs = *r.k.regs_mut();
    let c = r.k.cpu_mut();
    c.budget = 0;
    c.icount = 77;
    let before = r.lane.stats();
    assert_eq!(r.run(), BUDGET);
    assert_eq!(delta(&r.lane.stats(), &before).exits, 0, "no entry");
    let c = r.k.cpu_mut();
    assert_eq!((c.budget, c.icount, c.ev_kind), (0, 77, BUDGET));
    same_regs(r.k.regs_mut(), &regs, "budget 0");
    assert_eq!(r.k.regs_mut().pc, CODE);
}

#[test]
fn an_irq_word_set_before_run_returns_interrupt() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::b(0)]);
    r.k.irq_word().store(1 << 3, Ordering::SeqCst);
    let before = r.lane.stats();
    assert_eq!(r.run(), INTERRUPT);
    assert_eq!(delta(&r.lane.stats(), &before).exits, 0, "no entry");
    let c = r.k.cpu_mut();
    assert_eq!((c.budget, c.ev_kind), (KW_SLICE, INTERRUPT));
    assert_eq!(r.k.regs_mut().pc, CODE);
    assert_eq!(
        r.k.irq_word().load(Ordering::SeqCst),
        1 << 3,
        "the host never clears the word"
    );
}

#[test]
fn a_kick_from_another_thread_returns_interrupt() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::b(0)]);
    // The vCPU is made and the code page mapped first: a process's first vCPU can take ms.
    r.k.cpu_mut().budget = 1_000_000;
    assert_eq!(r.run(), BUDGET);
    let kicker = r.lane.kicker();
    let addr = word_at(&r.k);
    let entered = AtomicU64::new(0);
    let kicked_at = Mutex::new(None);
    let stop = AtomicBool::new(false);
    let mut latency = Vec::new();
    thread::scope(|s| {
        s.spawn(|| {
            for round in 1..=100 {
                if !wait_for(&stop, || entered.load(Ordering::Acquire) == round) {
                    return;
                }
                // The guest spins at EL0 by now.
                thread::sleep(Duration::from_millis(2));
                *kicked_at.lock().unwrap() = Some(Instant::now());
                word(addr).fetch_or(1, Ordering::SeqCst);
                kicker.kick(0);
            }
        });
        let _stop = StopOnDrop(&stop);
        for round in 1..=100 {
            r.k.cpu_mut().budget = 1_000_000_000;
            entered.store(round, Ordering::Release);
            let ev = r.run();
            let back = Instant::now();
            assert_eq!(ev, INTERRUPT, "round {round}: {}", r.describe(ev));
            let at = kicked_at
                .lock()
                .unwrap()
                .take()
                .expect("a kick before the return");
            let ns = back.duration_since(at).as_nanos() as u64;
            assert!(
                ns < 1_000_000,
                "round {round}: INTERRUPT {ns} ns after the kick"
            );
            assert_eq!(r.k.regs_mut().pc, CODE);
            latency.push(ns);
            word(addr).store(0, Ordering::SeqCst);
        }
    });
    let (median, p99, max) = spread(&mut latency);
    println!("kick to INTERRUPT over 100 kicks: median {median} ns, p99 {p99} ns, max {max} ns");
    assert!(r.lane.stats().exits_kick >= 100);
}

/// The Dekker pair of runner and kicker: a lost kick shows as a round that lasts its whole 20 ms
/// slice. The kicker aims at the runner's way in, so rounds gather where the two halves meet.
#[test]
fn a_kick_never_loses_the_word() {
    const ROUNDS: u64 = 100_000;
    let Some(mut r) = rig_with(exits_only()) else {
        return;
    };
    r.start(CODE, &[a64::b(0)]);
    // The code page is mapped before the rounds start.
    r.k.cpu_mut().budget = 1_000_000;
    assert_eq!(r.run(), BUDGET);
    assert_eq!(r.lane.stats().exits_fill, 1);
    let kicker = r.lane.kicker();
    let addr = word_at(&r.k);
    let (go, done, sooner) = (AtomicU64::new(0), AtomicU64::new(0), AtomicBool::new(false));
    let stop = AtomicBool::new(false);
    let (mut before_entry, mut by_kick) = (0u64, 0u64);
    thread::scope(|s| {
        s.spawn(|| {
            let mut rng = 0x2545_f491_4f6c_dd1du64;
            let mut wait = 0u64;
            for round in 1..=ROUNDS {
                if !wait_for(&stop, || go.load(Ordering::Acquire) == round) {
                    return;
                }
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                for _ in 0..wait + rng % 8 {
                    std::hint::spin_loop();
                }
                word(addr).fetch_or(1, Ordering::SeqCst);
                kicker.kick(0);
                done.store(round, Ordering::Release);
                if round == ROUNDS || !wait_for(&stop, || go.load(Ordering::Acquire) != round) {
                    return;
                }
                wait = if sooner.load(Ordering::Acquire) {
                    wait.saturating_sub(1)
                } else {
                    (wait + 1).min(4096)
                };
            }
        });
        let _stop = StopOnDrop(&stop);
        for round in 1..=ROUNDS {
            r.k.cpu_mut().budget = 20_000_000;
            let before = r.lane.stats();
            go.store(round, Ordering::Release);
            let t = Instant::now();
            let ev = r.run();
            let took = t.elapsed();
            let d = delta(&r.lane.stats(), &before);
            assert!(
                ev == INTERRUPT && took < Duration::from_millis(10),
                "round {round}: the kick was lost: event {ev:#x} after {took:?}, {d:?}"
            );
            // Entered with the word clear, so the kicker saw IN: a kick exit must end it.
            assert!(
                d.exits == 0 || d.exits_kick > 0,
                "round {round}: entered and left without a kick exit after {took:?}: {d:?}"
            );
            if d.exits == 0 {
                before_entry += 1;
            } else {
                by_kick += 1;
            }
            assert!(wait_for(&stop, || done.load(Ordering::Acquire) == round));
            word(addr).store(0, Ordering::SeqCst);
            // A round the kick ended asks for an earlier word next time.
            sooner.store(d.exits != 0, Ordering::Release);
        }
    });
    println!(
        "{ROUNDS} rounds: INTERRUPT before entering {before_entry}, through a kick exit {by_kick}"
    );
    assert!(
        by_kick > ROUNDS / 10 && before_entry > ROUNDS / 10,
        "the rounds gather where the runner enters"
    );
}

/// x0 counts; every slice ends wherever the guest is, and only x0 and the pc may differ.
#[test]
fn preemption_keeps_exact_registers() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &[a64::add_imm(0, 0, 1), a64::b(-4)]);
    fill_regs(&mut r.k, 11);
    let regs = r.k.regs_mut();
    regs.pc = CODE;
    regs.x[0] = 0;
    let want = *regs;
    let mut last = 0;
    for i in 0..100 {
        let ev = r.run();
        assert_eq!(ev, BUDGET, "slice {i}: {}", r.describe(ev));
        let got = *r.k.regs_mut();
        assert!(
            got.pc == CODE || got.pc == CODE + 4,
            "slice {i}: pc 0x{:x}",
            got.pc
        );
        assert!(got.x[0] > last, "slice {i}: x0 {} after {last}", got.x[0]);
        last = got.x[0];
        let mut cmp = got;
        cmp.x[0] = 0;
        same_regs(&cmp, &want, &format!("slice {i}"));
        assert_eq!(r.k.serve(BUDGET), Served::Continue);
    }
    assert!(r.lane.stats().exits_preempt >= 100);
}

#[test]
fn the_counter_reads_with_no_trap_and_tracks_the_clock() {
    let Some(mut r) = rig() else { return };
    let clock = machine_clock(FAR_AHEAD_NS);
    // The first map, before any vCPU, puts the counter on the machine clock.
    assert_eq!(r.cpu.time_map(MAP_PA, &clock), 0);
    let mut code = vec![a64::movz(3, 10_000, 0)];
    code.extend([
        a64::mrs(0, sr::CNTVCT_EL0),
        a64::mrs(1, sr::CNTFRQ_EL0),
        a64::sub_imm(3, 3, 1),
        a64::cbnz(3, -12),
        a64::svc(0),
        a64::b(-24),
    ]);
    r.start(CODE, &code);
    let mut gaps = Vec::new();
    for round in 0..20 {
        r.k.cpu_mut().budget = 50_000_000;
        let before = r.lane.stats();
        let t0 = clock();
        let ev = r.run();
        let now = clock();
        assert_eq!(ev, SYSCALL, "round {round}: {}", r.describe(ev));
        let d = delta(&r.lane.stats(), &before);
        assert_events(
            &d,
            d.exits_fill + 1,
            &format!("round {round}: 10^4 counter reads, no exit"),
        );
        let regs = r.k.regs_mut();
        let (cnt, frq) = (regs.x[0], regs.x[1]);
        assert_eq!(frq, HZ, "Apple Silicon's 24 MHz counter");
        let ns = (u128::from(cnt) * 1_000_000_000 / u128::from(frq)) as u64;
        // The last read lies inside the run, give or take one counter tick.
        assert!(
            t0 <= ns + 42 && ns <= now + 42,
            "round {round}: {t0} <= {ns} <= {now}"
        );
        gaps.push(now - ns.min(now));
        assert_eq!(r.k.serve(SYSCALL), Served::Continue);
    }
    // From the guest's last read to the host's clock read is the exit path, no more.
    let first = gaps[0];
    let (median, p99, max) = spread(&mut gaps);
    println!(
        "clock minus the guest's last counter read: first {first} ns, then median {median} ns, p99 {p99} ns, max {max} ns"
    );
    assert!(median <= 2_000, "median {median} ns");
}

/// The second map is a later reading of the counter and the clock at one instant.
#[test]
fn the_time_map_converts_a_later_counter() {
    let Some(mut r) = rig() else { return };
    let clock = machine_clock(5_000_000_000);
    assert_eq!(r.cpu.time_map(MAP_PA, &clock), 0);
    thread::sleep(Duration::from_millis(1));
    assert_eq!(r.cpu.time_map(MAP_PA + 24, &clock), 0);
    let (a, b) = (
        TimeMap::read(&r.k, MAP_PA),
        TimeMap::read(&r.k, MAP_PA + 24),
    );
    assert_eq!((a.mult, a.shift), (b.mult, b.shift));
    // mult / 2^shift never overestimates 10^9 / HZ ns per tick, and is the closest below it.
    let one_s = 1_000_000_000u128 << a.shift;
    assert!(u128::from(a.mult) * u128::from(HZ) <= one_s, "{a:?}");
    assert!((u128::from(a.mult) + 1) * u128::from(HZ) > one_s, "{a:?}");
    assert!(b.counter - a.counter >= HZ / 1000, "{a:?} {b:?}");
    let got = a.ns_at(b.counter);
    println!("1 ms later: map {} ns, clock {} ns", got, b.ns);
    assert!(got.abs_diff(b.ns) <= 100, "{a:?} {b:?}: {got} ns");
}

#[test]
fn time_map_refuses_dst_outside_memory() {
    let Some(mut r) = rig() else { return };
    let clock = machine_clock(0);
    let len = r.k.mem_len() as u64;
    let tail = len - 24;
    let before: Vec<u64> = (0..3).map(|i| r.k.load_pa(tail + 8 * i)).collect();
    for dst in [len - 23, len - 8, len, len + 4096, u64::MAX - 23, u64::MAX] {
        assert_eq!(r.cpu.time_map(dst, &clock), EFAULT, "dst 0x{dst:x}");
    }
    let after: Vec<u64> = (0..3).map(|i| r.k.load_pa(tail + 8 * i)).collect();
    assert_eq!(before, after, "nothing written");
    assert_eq!(r.cpu.time_map(tail, &clock), 0, "the last 24 bytes");
    assert_ne!(r.k.load_pa(tail + 16), 0, "mult and shift written");
}

/// CPU 1's thread maps the time, before and after CPU 0's vCPU exists; its maps convert CPU 0's
/// counter.
#[test]
fn the_time_map_works_on_every_cpu() {
    let _g = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let mut k = MiniKernel::new(MEM_MIB);
    // SAFETY: the memory lives in `k`, dropped after the Lane below.
    let lane = match unsafe { Lane::open(k.base(), k.mem_len(), 2, LaneOptions::default()) } {
        Ok(lane) => lane,
        Err(off) => {
            println!("skipped: no usable hypervisor ({off})");
            return;
        }
    };
    let clock = machine_clock(7_000_000_000);
    let map_on_cpu1 = |dst: u64| {
        thread::scope(|s| {
            s.spawn(|| LaneCpu::new(lane.clone(), 1).time_map(dst, &clock))
                .join()
                .expect("CPU 1's thread")
        })
    };
    let mut cpu0 = LaneCpu::new(lane.clone(), 0);
    assert_eq!(cpu0.time_map(MAP_PA, &clock), 0);
    assert_eq!(map_on_cpu1(MAP_PA + 24), 0);
    k.load_code(
        CODE,
        &[a64::isb(), a64::mrs(0, sr::CNTVCT_EL0), a64::svc(0)],
    );
    k.regs_mut().pc = CODE;
    let t0 = clock();
    // SAFETY: the Lane maps `k`'s memory, which holds both structs.
    let ev = unsafe { cpu0.run(k.cpu_addr(), k.regs_addr()) };
    let now = clock();
    assert_eq!(ev, SYSCALL, "fatal {:?}", cpu0.fatal());
    let cnt = k.regs_mut().x[0];
    assert_eq!(map_on_cpu1(MAP_PA + 48), 0, "with CPU 0's vCPU alive");
    let m = [0, 24, 48].map(|o| TimeMap::read(&k, MAP_PA + o));
    for later in &m[1..] {
        let got = m[0].ns_at(later.counter);
        assert!(got.abs_diff(later.ns) <= 100, "{:?} {later:?}: {got}", m[0]);
    }
    // CPU 0's read, through CPU 1's map, lies inside the run (one tick of slack).
    let at = m[1].ns_at(cnt);
    assert!(t0 <= at + 42 && at <= now + 42, "{t0} <= {at} <= {now}");
    drop(cpu0);
    drop(lane);
    drop(k);
}

/// A kick with no bits set (late, or a reused vCPU id) costs one more entry, never an event.
#[test]
fn a_kick_without_bits_only_runs_again() {
    let Some(mut r) = rig() else { return };
    r.start(CODE, &getppid_loop());
    let kicker = r.lane.kicker();
    let stop = AtomicBool::new(false);
    thread::scope(|s| {
        s.spawn(|| {
            while !stop.load(Ordering::Relaxed) {
                kicker.kick(0);
                for _ in 0..200 {
                    std::hint::spin_loop();
                }
            }
        });
        let _stop = StopOnDrop(&stop);
        for i in 0..3000 {
            // No slice ends here: every return must be the guest's own SVC.
            r.k.cpu_mut().budget = 1_000_000_000;
            let ev = r.run();
            assert_eq!(ev, SYSCALL, "call {i}: {}", r.describe(ev));
            assert_eq!(r.k.serve(SYSCALL), Served::Continue);
        }
    });
    let s = r.lane.stats();
    assert!(s.exits_kick > 0 && s.exits_preempt > 0, "{s:?}");
}

/// EL0 must not reach the virtual timer that holds the slice deadline (CNTKCTL_EL1.EL0VTEN = 0).
#[test]
fn el0_cannot_touch_the_slice_timer() {
    let Some(mut r) = rig() else { return };
    let insns = [
        a64::msr(sr::CNTV_CTL_EL0, 31),
        a64::msr(sr::CNTV_CVAL_EL0, 0),
        a64::mrs(0, sr::CNTV_CTL_EL0),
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

/// After a system call longer than the slice's rest, the old deadline must not end the new entry.
#[test]
fn an_entry_after_a_long_syscall_costs_one_exit() {
    let Some(mut r) = rig_with(exits_only()) else {
        return;
    };
    r.start(CODE, &[a64::svc(0), a64::b(-4)]);
    r.syscall();
    for i in 0..20 {
        thread::sleep(Duration::from_micros(500));
        r.k.cpu_mut().budget = KW_SLICE;
        let before = r.lane.stats();
        assert_eq!(r.run(), SYSCALL, "entry {i}");
        let d = delta(&r.lane.stats(), &before);
        assert_eq!((d.exits, d.exits_preempt), (1, 0), "entry {i}: {d:?}");
    }
}

/// After the CPU is dropped and made again (the host's reset), no vCPU lives, so the next map puts
/// the counter on the clock again: here one far ahead.
#[test]
fn after_reset_the_counter_follows_the_clock_again() {
    let Some(mut r) = rig() else { return };
    r.start(
        CODE,
        &[
            a64::isb(),
            a64::mrs(0, sr::CNTVCT_EL0),
            a64::svc(0),
            a64::b(-12),
        ],
    );
    for base in [1_000_000_000, 900_000_000_000_000] {
        let clock = machine_clock(base);
        assert_eq!(r.cpu.time_map(MAP_PA, &clock), 0);
        let t0 = clock();
        r.syscall();
        let now = clock();
        let ns = (u128::from(r.k.regs_mut().x[0]) * 1_000_000_000 / u128::from(HZ)) as u64;
        assert!(
            t0 <= ns + 42 && ns <= now + 42,
            "base {base}: {t0} <= {ns} <= {now}"
        );
        // CPU 0 goes, its vCPU and claim, before it is made again (an index outside claims nothing).
        r.cpu = LaneCpu::new(r.lane.clone(), u32::MAX);
        r.cpu = LaneCpu::new(r.lane.clone(), 0);
        r.k.regs_mut().pc = CODE;
    }
}

// Code-generating guests, the CPU user code sees, and check mode.

/// A page of generated code, apart from CODE's pages.
const JIT: u64 = 0x60_0000;
/// CTR_EL0's IDC and DIC bits.
const CTR_IDC: u64 = 1 << 28;
const CTR_DIC: u64 = 1 << 29;
/// kwemu's CTR_EL0.
const KWEMU_CTR: u64 = 0x8444_c004;
/// DCZID_EL0.DZP: DC ZVA prohibited.
const DZP: u64 = 1 << 4;

/// `movz x0, #n; ret`: the generated function.
fn returns(n: u16) -> [u32; 2] {
    [a64::movz(0, n, 0), a64::ret()]
}

/// This host's CPU, or None with a `skipped:` line.
fn host_cpu() -> Option<HostCpu> {
    HostCpu::of_this_host()
        .inspect_err(|off| println!("skipped: no usable hypervisor ({off})"))
        .ok()
}

fn with_host(h: HostCpu) -> LaneOptions {
    LaneOptions {
        test_host_cpu: Some(h),
        rings: test_rings(),
        ..LaneOptions::default()
    }
}

/// The kernel writes code, maps it X, the guest runs it; then 300 times the kernel rewrites it in
/// place and flushes the page, and the guest must run the new code.
#[test]
fn an_exec_fill_cleans_the_icache() {
    let Some(real) = host_cpu() else { return };
    // This host, then kwemu's IDC = 0: the stub also cleans the data side, which this Mac skips.
    for h in [
        real,
        HostCpu {
            ctr: real.ctr & !CTR_IDC,
            ..real
        },
    ] {
        let Some(mut r) = rig_with(with_host(h)) else {
            return;
        };
        let mut code = a64::mov64(1, JIT).to_vec();
        code.extend([a64::blr(1), a64::svc(0), a64::b(-8)]);
        r.start(CODE, &code);
        r.k.load_code(JIT, &returns(0));
        r.syscall();
        let before = r.lane.stats();
        for i in 1..=300 {
            // The kernel's store, through the data side, as file data, COW copies or ptrace's.
            r.k.load_code(JIT, &returns(i));
            r.cpu.flush(r.k.cpu_addr(), JIT, JIT + PAGE);
            let ev = r.run_alone();
            assert_eq!(ev, SYSCALL, "rewrite {i}: {}", r.describe(ev));
            assert_eq!(
                r.k.regs_mut().x[0],
                u64::from(i),
                "rewrite {i} (ctr {:#x})",
                h.ctr
            );
        }
        let d = delta(&r.lane.stats(), &before);
        if h.ctr & (CTR_IDC | CTR_DIC) != CTR_IDC | CTR_DIC {
            assert!(d.icache_pages >= 300, "ctr {:#x}: {d:?}", h.ctr);
        }
    }
}

/// A JIT's own DC CVAU, IC IVAU, DSB and ISB run at EL0 without leaving the guest (SCTLR.UCI).
#[test]
fn el0_cache_maintenance_runs_without_exits() {
    let Some(mut r) = rig() else { return };
    r.k.map(JIT, pte::USER_RW | pte::X);
    // Store the new function, make it visible to fetches, call it, SVC; again.
    let mut code = a64::mov64(1, JIT).to_vec();
    code.extend([
        a64::str_x(2, 1, 0),
        a64::dc_cvau(1),
        a64::dsb_ish(),
        a64::ic_ivau(1),
        a64::dsb_ish(),
        a64::isb(),
        a64::blr(1),
        a64::svc(0),
        a64::b(-32),
    ]);
    r.start(CODE, &code);
    let pair = |n: u16| {
        let [lo, hi] = returns(n);
        u64::from(lo) | u64::from(hi) << 32
    };
    r.k.regs_mut().x[2] = pair(0);
    r.syscall();
    for n in 1..=100 {
        r.k.regs_mut().x[2] = pair(n);
        let before = r.lane.stats();
        let ev = r.run_alone();
        assert_eq!(ev, SYSCALL, "round {n}: {}", r.describe(ev));
        let d = delta(&r.lane.stats(), &before);
        assert_events(&d, 1, &format!("round {n}: only the SVC comes back"));
        assert_eq!(
            r.k.regs_mut().x[0],
            u64::from(n),
            "round {n}: the new code ran"
        );
    }
}

/// x0, x17, x30 and xzr read CTR_EL0, then SVC: the stub answers each with no exit, and no other
/// register changes. Returns the three values.
fn ctr_reads(r: &mut Rig) -> [u64; 3] {
    let dst = [0, 17, 30, 31];
    let mut code: Vec<u32> = dst.iter().map(|&d| a64::mrs(d, sr::CTR_EL0)).collect();
    code.push(a64::svc(0));
    r.start(CODE, &code);
    fill_regs(&mut r.k, 9);
    r.k.regs_mut().pc = CODE;
    let want = *r.k.regs_mut();
    let before = r.lane.stats();
    let ev = r.run_alone();
    assert_eq!(ev, SYSCALL, "{}", r.describe(ev));
    let d = delta(&r.lane.stats(), &before);
    assert_events(&d, d.exits_fill + 1, "the stub answers");
    let got = *r.k.regs_mut();
    let mut rest = got;
    for d in [0, 17, 30] {
        rest.x[d] = want.x[d];
    }
    same_regs(&rest, &want, "only the destinations change");
    [got.x[0], got.x[17], got.x[30]]
}

#[test]
fn ctr_el0_reads_kwemu_value_with_lowered_lines() {
    let Some(real) = host_cpu() else { return };
    if let Some(mut r) = rig() {
        assert_eq!(
            ctr_reads(&mut r),
            [KWEMU_CTR; 3],
            "this Mac's lines are kwemu's"
        );
    }
    // Smaller lines on the host (IminLine 32 bytes, DminLine 16): user code sees them, else its
    // maintenance loops would skip lines.
    let small = real.ctr & !0xf_000f | 2 << 16 | 3;
    let Some(mut r) = rig_with(with_host(HostCpu { ctr: small, ..real })) else {
        return;
    };
    assert_eq!(ctr_reads(&mut r), [0x8442_c003; 3]);
}

/// `mrs x0, dczid_el0; dc zva, x1; svc` over 192 bytes of 0xa5 with x1 at the second 64.
fn dc_zva_guest(r: &mut Rig) -> (u32, Vec<u8>) {
    r.k.map(DATA, pte::USER_RW);
    assert!(r.k.write_user(DATA, &[0xa5; 192]));
    r.start(
        CODE,
        &[a64::mrs(0, sr::DCZID_EL0), a64::dc_zva(1), a64::svc(0)],
    );
    r.k.regs_mut().x[1] = DATA + 64;
    let ev = r.run_alone();
    (ev, r.k.read_user(DATA, 192).expect("the data page"))
}

#[test]
fn dczid_follows_the_real_block() {
    let Some(real) = host_cpu() else { return };
    assert_eq!(real.dczid, 4, "64-byte blocks on this Mac");
    if let Some(mut r) = rig() {
        let before = r.lane.stats();
        let (ev, mem) = dc_zva_guest(&mut r);
        assert_eq!(ev, SYSCALL, "{}", r.describe(ev));
        let d = delta(&r.lane.stats(), &before);
        assert_eq!(d.exits_emulate, 0, "DC ZVA ran natively: {d:?}");
        assert_eq!(r.k.regs_mut().x[0], 4, "DCZID_EL0 as kwemu's");
        assert_eq!(mem[..64], [0xa5; 64]);
        assert_eq!(mem[64..128], [0; 64], "one 64-byte block zeroed");
        assert_eq!(mem[128..], [0xa5; 64]);
    }
    // A 128-byte block: DZE = 0, so DCZID_EL0 reads the real value with DZP set and DC ZVA traps.
    let Some(mut r) = rig_with(with_host(HostCpu { dczid: 5, ..real })) else {
        return;
    };
    let (ev, mem) = dc_zva_guest(&mut r);
    assert_eq!(ev, EMULATE, "{}", r.describe(ev));
    assert_eq!(r.k.regs_mut().pc, CODE + 4, "pc at the DC ZVA");
    assert_eq!(r.k.regs_mut().x[0], real.dczid | DZP);
    assert_eq!(mem, [0xa5; 192], "nothing zeroed");
}

/// Each instruction at `at + 4` (after a NOP), then SVC: EMULATE with the pc at it and every
/// register as before.
fn expect_emulate(r: &mut Rig, insns: &[u32]) {
    let mut at = CODE;
    for (n, &insn) in insns.iter().enumerate() {
        r.start(at, &[a64::nop(), insn, a64::svc(0)]);
        fill_regs(&mut r.k, n as u64 + 21);
        r.k.regs_mut().pc = at;
        let mut want = *r.k.regs_mut();
        let ev = r.run_alone();
        assert_eq!(ev, EMULATE, "{insn:#010x}: {}", r.describe(ev));
        assert_eq!(r.k.regs_mut().pc, at + 4, "{insn:#010x}: pc at it");
        assert_eq!(r.k.cpu_mut().ev_addr, at + 4);
        want.pc = at + 4;
        same_regs(r.k.regs_mut(), &want, &format!("{insn:#010x}"));
        at += PAGE;
    }
}

/// kwemu answers the ID registers, so EL0's MRS of them traps.
#[test]
fn mrs_midr_returns_emulate() {
    let Some(mut r) = rig() else { return };
    let regs = [
        sr::MIDR_EL1,
        sr::MPIDR_EL1,
        sr::REVIDR_EL1,
        sr::ID_AA64PFR0_EL1,
        sr::ID_AA64ISAR0_EL1,
        sr::ID_AA64MMFR0_EL1,
    ];
    let insns: Vec<u32> = regs.iter().map(|&s| a64::mrs(3, s)).collect();
    expect_emulate(&mut r, &insns);
}

/// SVE and SME stay off (CPACR_EL1.ZEN = SMEN = 0): kwemu raises SIGILL for them.
#[test]
fn sve_returns_emulate() {
    let Some(mut r) = rig() else { return };
    expect_emulate(
        &mut r,
        &[
            a64::rdvl(0, 1),
            a64::ptrue_b(0),
            a64::rdsvl(0, 1),
            a64::smstart(),
        ],
    );
}

#[test]
fn a_host_without_lse_turns_the_lane_off() {
    let Some(real) = host_cpu() else { return };
    let _g = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let k = MiniKernel::new(4);
    let o = with_host(HostCpu { lse: false, ..real });
    // SAFETY: `k` outlives both Lanes.
    let off = unsafe { Lane::open(k.base(), k.mem_len(), 1, o) }.err();
    assert_eq!(off, Some(Off::NoLse));
    assert_eq!(Off::NoLse.to_string(), "host CPU lacks LSE");
    // Refused before any VM was made: the process's slot is free.
    // SAFETY: as above.
    let lane = unsafe { Lane::open(k.base(), k.mem_len(), 1, LaneOptions::default()) };
    assert!(lane.is_ok(), "{:?}", lane.err());
    drop(lane);
    drop(k);
}

/// kwemu advertises no DIT (no HWCAP): MSR DIT runs natively here, holds inside one run, and a
/// kernel round trip drops it (PSTATE comes back from kw_regs' NZCV). A known difference, pinned.
#[test]
fn pstate_dit_is_not_kept_across_a_kernel_round_trip() {
    let Some(mut r) = rig() else { return };
    r.k.map(DATA, pte::USER_RW);
    // Set DIT, touch DATA (a fill exit inside the run), read DIT; SVC; read DIT; SVC.
    let mut code = a64::mov64(0, 1 << 24).to_vec();
    code.extend(a64::mov64(4, DATA));
    code.extend([
        a64::msr(sr::DIT, 0),
        a64::ldr_x(3, 4, 0),
        a64::mrs(1, sr::DIT),
        a64::svc(0),
        a64::mrs(2, sr::DIT),
        a64::svc(0),
    ]);
    r.start(CODE, &code);
    let before = r.lane.stats();
    let ev = r.run_alone();
    assert_eq!(ev, SYSCALL, "{}", r.describe(ev));
    assert!(delta(&r.lane.stats(), &before).exits_fill >= 1);
    assert_eq!(
        r.k.regs_mut().x[1],
        1 << 24,
        "set natively, kept across the fill"
    );
    let ev = r.run_alone();
    assert_eq!(ev, SYSCALL, "{}", r.describe(ev));
    assert_eq!(r.k.regs_mut().x[2], 0, "gone after the round trip");
}

/// Check mode: a fill wider than its PTE is confirmed at once, counted and logged once while
/// it stays, and again if it comes back.
#[test]
fn a_too_wide_fill_is_confirmed_at_once() {
    if env::var_os(CHILD).is_some() {
        return too_wide_fill_child();
    }
    let out = run_child("a_too_wide_fill_is_confirmed_at_once");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "child failed:\n{stdout}\n{stderr}");
    if let Some(line) = stdout.lines().find(|l| l.starts_with("skipped:")) {
        println!("{line}");
        return;
    }
    let lines: Vec<&str> = stderr
        .lines()
        .filter(|l| l.starts_with("[host] native lane: check: "))
        .collect();
    assert_eq!(lines.len(), 2, "one line per mismatch:\n{stderr}");
    for l in lines {
        assert!(l.contains(&format!("va 0x{DATA:x}")), "{l}");
    }
}

fn check_on() -> LaneOptions {
    LaneOptions {
        check: true,
        rings: test_rings(),
        ..LaneOptions::default()
    }
}

/// `load_loop`'s SVC.
const LOAD_SVC: u64 = CODE + 20;

/// `x1 = DATA; ldr x0, [x1]; svc; b back to the load`.
fn load_loop() -> Vec<u32> {
    let mut code = a64::mov64(1, DATA).to_vec();
    code.extend([a64::ldr_x(0, 1, 0), a64::svc(0), a64::b(-8)]);
    code
}

fn too_wide_fill_child() {
    let Some(mut r) = rig_with(check_on()) else {
        return;
    };
    r.k.map(DATA, pte::USER_R);
    r.start(CODE, &load_loop());
    r.syscall();
    assert_eq!(
        r.lane.stats().check_mismatches,
        0,
        "the code and DATA fills"
    );
    for (round, want) in [(0, 1), (1, 2)] {
        // The kernel's flush drops DATA's leaf; its next fill is too wide.
        r.cpu.flush(r.k.cpu_addr(), DATA, DATA + PAGE);
        r.cpu.test_widen_next_fill();
        for entry in 0..5 {
            let ev = r.run_alone();
            assert_eq!(ev, SYSCALL, "{}", r.describe(ev));
            assert_eq!(
                r.lane.stats().check_mismatches,
                want,
                "round {round}, entry {entry}"
            );
        }
    }
}

/// Linux clears PTEs first and flushes later (mmu_gather, fork): a leaf wider than its PTE until
/// the covering flush is a suspect, as a TLB entry may be, not a mismatch.
#[test]
fn a_deferred_flush_is_not_a_mismatch() {
    let Some(mut r) = rig_with(check_on()) else {
        return;
    };
    r.k.map(DATA, pte::USER_RW);
    r.start(CODE, &load_loop());
    r.syscall();
    // munmap's first half: the PTE goes, the flush comes later.
    r.k.set_pte(DATA, 0);
    for entry in 0..3 {
        let ev = r.run_alone();
        assert_eq!(ev, SYSCALL, "entry {entry}: the stale leaf still serves");
        let s = r.lane.stats();
        assert_eq!(s.check_mismatches, 0, "entry {entry}: {s:?}");
        assert_eq!(r.cpu.test_check_suspects(), 1, "entry {entry}");
    }
    r.cpu.flush(r.k.cpu_addr(), DATA, DATA + PAGE);
    r.expect_fault(AccessKind::Read, DATA);
    assert_eq!(r.lane.stats().check_mismatches, 0);
    assert_eq!(r.cpu.test_check_suspects(), 0, "the leaf is gone");
}

/// A leaf still there after this shadow applied a flush covering it is a lane bug: confirmed.
#[test]
fn a_leaf_that_survives_a_covering_flush_is_confirmed() {
    let Some(mut r) = rig_with(check_on()) else {
        return;
    };
    r.k.map(DATA, pte::USER_RW);
    r.start(CODE, &load_loop());
    r.syscall();
    r.cpu.test_keep_through_flush(DATA);
    r.k.set_pte(DATA, 0);
    r.cpu.flush(r.k.cpu_addr(), DATA, DATA + PAGE);
    for entry in 0..3 {
        let ev = r.run_alone();
        assert_eq!(ev, SYSCALL, "entry {entry}: the kept leaf still serves");
        let s = r.lane.stats();
        assert_eq!(s.check_mismatches, 1, "entry {entry}: {s:?}");
        assert_eq!(s.check_stale, 0);
    }
}

/// Check mode never changes what a run returns: a broken interrupt pointer with budget 0 is
/// BUDGET with check mode on, as without.
#[test]
fn check_mode_keeps_the_event_of_a_broken_kernel() {
    for o in [LaneOptions::default(), check_on()] {
        let check = o.check;
        let Some(mut r) = rig_with(o) else { return };
        r.start(CODE, &[a64::svc(0)]);
        let c = r.k.cpu_mut();
        c.irq_pending = u64::MAX - 7;
        c.budget = 0;
        let ev = r.run();
        assert_eq!(ev, BUDGET, "check {check}: {}", r.describe(ev));
    }
}

/// A permission fault that finds the PTE grown (D set by another CPU, no flush here) upgrades
/// the leaf in place; when that leaf executes, the page is cleaned before the next entry.
#[test]
fn an_upgrade_fill_of_an_exec_page_queues_the_clean() {
    let Some(mut r) = rig() else { return };
    // The generated function returns; D clear, so the first fill maps it read-only.
    r.k.load_code(JIT, &[a64::ret()]);
    r.k.set_flags(JIT, pte::R | pte::W | pte::X | pte::U | pte::A);
    let mut code = a64::mov64(1, JIT).to_vec();
    code.extend([a64::blr(1), a64::svc(0), a64::str_x(0, 1, 8), a64::svc(0)]);
    r.start(CODE, &code);
    r.syscall();
    r.k.set_flags(JIT, pte::USER_RW | pte::X);
    r.k.regs_mut().x[0] = 0x77;
    let before = r.lane.stats();
    let ev = r.run_alone();
    assert_eq!(ev, SYSCALL, "{}", r.describe(ev));
    let d = delta(&r.lane.stats(), &before);
    assert_eq!((d.exits_fill, d.fills), (1, 1), "one upgrade: {d:?}");
    assert_eq!(
        d.icache_pages, 1,
        "the upgraded exec page is cleaned: {d:?}"
    );
    assert_eq!(
        r.k.read_user(JIT + 8, 8),
        Some(0x77u64.to_le_bytes().to_vec())
    );
}

/// The single-CPU guests again with check mode on: no run may confirm a mismatch. Left out: timing
/// only, two CPUs, no guest, and the planted mismatches (task report).
#[test]
fn check_mode_is_clean_over_the_engine_tests() {
    macro_rules! named {
        ($($f:ident),* $(,)?) => { [$((stringify!($f), $f as fn())),*] };
    }
    let guests = named![
        getppid_loop_returns_syscalls,
        first_touch_faults_then_fills,
        a_store_to_a_clean_page_faults_write,
        regs_survive_a_syscall_exactly,
        pmu_access_at_el0_returns_emulate,
        udf_returns_emulate_with_pc_at_it,
        brk_is_breakpoint_with_its_insn,
        an_unaligned_ldxr_is_misaligned,
        pc_top_byte_is_cleared_and_pc_at_2_pow_48_faults_exec,
        the_upper_half_and_unmapped_addresses_fault,
        hvc_smc_msr_el1_eret_at_el0_return_emulate,
        // The guest of a_ppn_outside_memory_faults_and_logs_once.
        ppn_outside_memory_child,
        wfi_and_wfe_do_not_exit,
        a_flushed_page_faults_again,
        set_pgd_drops_every_translation,
        remap_maps_new_memory_in_place_of_the_old,
        a_spinning_guest_returns_budget_within_a_slice,
        budget_zero_on_entry_returns_at_once,
        an_irq_word_set_before_run_returns_interrupt,
        a_kick_from_another_thread_returns_interrupt,
        a_kick_never_loses_the_word,
        preemption_keeps_exact_registers,
        the_counter_reads_with_no_trap_and_tracks_the_clock,
        a_kick_without_bits_only_runs_again,
        el0_cannot_touch_the_slice_timer,
        an_entry_after_a_long_syscall_costs_one_exit,
        after_reset_the_counter_follows_the_clock_again,
        an_exec_fill_cleans_the_icache,
        el0_cache_maintenance_runs_without_exits,
        ctr_el0_reads_kwemu_value_with_lowered_lines,
        dczid_follows_the_real_block,
        mrs_midr_returns_emulate,
        sve_returns_emulate,
        pstate_dit_is_not_kept_across_a_kernel_round_trip,
        a_deferred_flush_is_not_a_mismatch,
        an_upgrade_fill_of_an_exec_page_queues_the_clean,
    ];
    /// Turns the sweep off again, also when a guest's assertion unwinds.
    struct SweepOff;
    impl Drop for SweepOff {
        fn drop(&mut self) {
            SWEEP.set(false);
        }
    }
    SWEEP.set(true);
    let _off = SweepOff;
    for (name, guest) in guests {
        let before = SWEEP_RUNS.get();
        guest();
        println!("check mode: {name}: {} runs", SWEEP_RUNS.get() - before);
    }
    println!("check mode: {} runs in all, no mismatch", SWEEP_RUNS.get());
}

// Polled rings: a busy CPU's events through the state word in its data page.

/// Options with the rings in `mode`.
fn rings(mode: RingMode) -> LaneOptions {
    LaneOptions {
        rings: mode,
        ..LaneOptions::default()
    }
}

/// getppid 10^4 times with every CPU in ring mode: each SVC reaches the host as a post, with
/// (almost) no exit; only a deadline still exits.
#[test]
fn the_ring_answers_a_syscall_without_an_exit() {
    let Some(mut r) = rig_with(rings(RingMode::On)) else {
        return;
    };
    r.start(CODE, &getppid_loop());
    // The code page's fill and the ring vCPU's first run.
    r.syscall();
    r.k.serve(SYSCALL);
    let before = r.lane.stats();
    for i in 0..10_000 {
        r.syscall();
        assert_eq!(r.k.regs_mut().x[8], 173, "call {i}");
        assert_eq!(r.k.serve(SYSCALL), Served::Continue);
    }
    let d = delta(&r.lane.stats(), &before);
    println!("10^4 getppid with rings on: {d:?}");
    assert_eq!(d.exits_syscall, 10_000, "{d:?}");
    // A post withdrawn (this thread was away 200 µs) sends one event back by exit.
    assert_eq!(
        (d.events_exit, d.ring_off),
        (d.withdrawn, d.withdrawn),
        "{d:?}"
    );
    assert!(d.events_ring + d.events_exit >= 10_000, "{d:?}");
    assert!(
        d.exits * 100 <= d.events_ring,
        "exits are under 1% of the events: {d:?}"
    );
}

/// The getppid round trip (an answer to the next event, as `guest_ns` counts it) with every CPU
/// in ring mode against exit mode: a ring round trip costs about half an exit (about 435 ns
/// against 1,040 ns, means of 10 runs; ratio 0.42-0.49 in 10 runs alone, so the bound is 0.55).
/// One trip is about ten counter ticks, so a trip alone is too coarse: each batch of `BATCH`
/// trips is read with one pair of `guest_ns` reads, and the median of the batch means is the
/// figure. Prints ring ns, exit ns and the ratio. A timing test, so it wants a quiet machine.
#[test]
fn a_ring_round_trip_costs_about_half_an_exit() {
    const BATCH: usize = 2_000;
    const BATCHES: usize = 25;
    let mut medians = Vec::new();
    for mode in [RingMode::Off, RingMode::On] {
        let Some(mut r) = rig_with(rings(mode)) else {
            return;
        };
        r.start(CODE, &[a64::movz(8, 173, 0), a64::svc(0), a64::b(-8)]);
        for _ in 0..1000 {
            r.syscall();
            r.k.serve(SYSCALL);
        }
        let mut means = Vec::with_capacity(BATCHES);
        for _ in 0..BATCHES {
            let before = r.lane.stats().guest_ns;
            for _ in 0..BATCH {
                r.k.cpu_mut().budget = 1_000_000_000;
                let ev = r.run();
                assert_eq!(ev, SYSCALL, "{mode:?}: {}", r.describe(ev));
                r.k.serve(SYSCALL);
            }
            let spent = r.lane.stats().guest_ns - before;
            means.push(spent as f64 / BATCH as f64);
        }
        assert_eq!(r.cpu.test_in_ring_mode(), mode == RingMode::On);
        means.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let (median, worst) = (means[BATCHES / 2], means[BATCHES - 1]);
        println!(
            "getppid, {mode:?}: round trip median of {BATCHES} batch means over {BATCH} trips {median:.1} ns (worst batch {worst:.1})"
        );
        medians.push(median);
    }
    let [exit, ring] = medians[..] else { return };
    println!(
        "ring {ring:.1} ns against exit {exit:.1} ns: {:.3}",
        ring / exit
    );
    assert!(
        ring < 0.55 * exit,
        "ring {ring:.1} ns, exit {exit:.1} ns, ratio over 0.55"
    );
}

/// `x19` counts; each SVC posts it in x0, and the guest stops (BRK) unless the answer is x19 + 1.
fn counting_loop() -> Vec<u32> {
    vec![
        a64::add_imm(19, 19, 1),
        a64::add_imm(0, 19, 0),
        a64::movz(8, 500, 0),
        a64::svc(0),
        a64::add_imm(20, 19, 1),
        a64::eor(1, 0, 20),
        a64::cbnz(1, 8),
        a64::b(-28),
        a64::brk(7),
    ]
}

/// The answer and the stub's withdraw race: a spin budget of 5 µs against an answer that comes
/// 0 to 8 µs after the harness's own delay (10^6 events), then a budget of one counter tick, which
/// withdraws most posts before the CPU's thread sees them (10^5). Every event reaches the host
/// once and is answered once.
#[test]
fn the_withdraw_race_never_loses_or_doubles_an_event() {
    for (spin_ns, events, wait_ns) in [(5_000, 1_000_000u64, 8_000), (1, 100_000, 1_000)] {
        let o = LaneOptions {
            test_ring_spin_ns: Some(spin_ns),
            ..rings(RingMode::On)
        };
        let Some(mut r) = rig_with(o) else { return };
        r.start(CODE, &counting_loop());
        let mut rng = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = 1;
        while next <= events {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            let t = Instant::now();
            let wait = Duration::from_nanos(rng % wait_ns);
            while t.elapsed() < wait {
                std::hint::spin_loop();
            }
            r.k.cpu_mut().budget = 1_000_000_000;
            let ev = r.run();
            match ev {
                SYSCALL => {
                    let (nr, n) = (r.k.regs_mut().x[8], r.k.regs_mut().x[0]);
                    assert_eq!(nr, 500, "{}", r.describe(ev));
                    assert_eq!(n, next, "spin {spin_ns} ns, event {next}: lost or doubled");
                    r.k.regs_mut().x[0] = n + 1;
                    next += 1;
                }
                // A deadline: the guest's slice is long, so only a late one.
                BUDGET | INTERRUPT => {
                    r.k.serve(ev);
                }
                _ => panic!("spin {spin_ns} ns, event {next}: {}", r.describe(ev)),
            }
        }
        let s = r.lane.stats();
        println!("spin {spin_ns} ns, {events} events: {s:?}");
        assert_eq!(s.exits_syscall, events, "{s:?}");
        assert!(
            s.withdrawn > events / 100 && s.events_ring > events / 100,
            "both sides won often: {s:?}"
        );
    }
}

/// `auto`: 64 events within 1 ms of guest time switch a CPU to ring mode; a slice spent computing
/// (BUDGET after fewer than 4 events) and a long wait between runs each switch it back.
#[test]
fn auto_switches_on_for_a_busy_cpu_and_off_for_a_computing_one() {
    let Some(mut r) = rig_with(rings(RingMode::Auto)) else {
        return;
    };
    let spin = CODE + PAGE;
    r.start(CODE, &getppid_loop());
    r.k.load_code(spin, &[a64::b(0)]);
    let busy = |r: &mut Rig| {
        for _ in 0..200 {
            r.syscall();
            r.k.serve(SYSCALL);
        }
    };
    busy(&mut r);
    let s = r.lane.stats();
    assert!(r.cpu.test_in_ring_mode(), "busy: {s:?}");
    assert_eq!((s.ring_on, s.ring_off), (1, 0), "{s:?}");
    assert!(s.events_exit >= 64, "the rule counted exits first: {s:?}");
    // Computing: the first slice still holds SVCs, the second none, and the third run starts in
    // exit mode.
    r.k.regs_mut().pc = spin;
    for _ in 0..3 {
        r.k.cpu_mut().budget = KW_SLICE;
        assert_eq!(r.run(), BUDGET, "{}", r.describe(BUDGET));
    }
    let s = r.lane.stats();
    assert!(!r.cpu.test_in_ring_mode(), "computing: {s:?}");
    assert_eq!((s.ring_on, s.ring_off), (1, 1), "{s:?}");
    // Busy again, then a wait of 1 ms between runs.
    r.k.regs_mut().pc = CODE;
    busy(&mut r);
    assert!(r.cpu.test_in_ring_mode());
    thread::sleep(Duration::from_millis(1));
    r.syscall();
    let s = r.lane.stats();
    assert!(!r.cpu.test_in_ring_mode(), "after a wait: {s:?}");
    assert_eq!((s.ring_on, s.ring_off), (2, 2), "{s:?}");
}

/// Two busy CPUs under a cap of 1: one runs in ring mode, the other stays in exit mode and its
/// events come back by exit.
#[test]
fn the_cap_keeps_extra_cpus_in_exit_mode() {
    const CALLS: usize = 20_000;
    let _g = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let mut k = MiniKernel::new(MEM_MIB);
    let o = LaneOptions {
        test_ring_cap: Some(1),
        ..rings(RingMode::Auto)
    };
    // SAFETY: the memory lives in `k`, dropped after the Lane below.
    let lane = match unsafe { Lane::open(k.base(), k.mem_len(), 2, o) } {
        Ok(lane) => lane,
        Err(off) => {
            println!("skipped: no usable hypervisor ({off})");
            return;
        }
    };
    k.load_code(CODE, &getppid_loop());
    k.regs_mut().pc = CODE;
    // CPU 1's kw_cpu and kw_regs: a page of their own, the same tables and code, no word.
    let page = k.alloc_page();
    let (cpu1, regs1) = (page, page + 0x800);
    let (pgd, base) = (k.cpu_mut().pgd, k.base() as usize);
    // SAFETY: a free page of `k`'s memory, written before any CPU runs; both structs fit in it.
    unsafe {
        let c = (base as *mut u8).add(cpu1 as usize).cast::<KwCpu>();
        (*c).pgd = pgd;
        (*c).budget = KW_SLICE;
        (*(base as *mut u8).add(regs1 as usize).cast::<KwRegs>()).pc = CODE;
    }
    let mut cpu0 = LaneCpu::new(lane.clone(), 0);
    let in_ring = thread::scope(|s| {
        let other = s.spawn(|| {
            let mut cpu = LaneCpu::new(lane.clone(), 1);
            for i in 0..CALLS {
                // SAFETY: the Lane maps `k`'s memory, which holds CPU 1's structs.
                let ev = unsafe { cpu.run(cpu1, regs1) };
                // SAFETY: CPU 1's structs, which only this thread touches, between its runs.
                unsafe {
                    let c = (base as *mut u8).add(cpu1 as usize).cast::<KwCpu>();
                    let regs = (base as *mut u8).add(regs1 as usize).cast::<KwRegs>();
                    match ev {
                        SYSCALL => (*regs).x[0] = 1,
                        BUDGET => (*c).budget = KW_SLICE,
                        _ => panic!("CPU 1, call {i}: event {ev:#x}: {:?}", cpu.fatal()),
                    }
                }
            }
            cpu.test_in_ring_mode()
        });
        let mut n = 0;
        while n < CALLS {
            // SAFETY: the Lane maps `k`'s memory, which holds CPU 0's structs.
            let ev = unsafe { cpu0.run(k.cpu_addr(), k.regs_addr()) };
            assert!(
                ev == SYSCALL || ev == BUDGET,
                "CPU 0: {ev:#x}: {:?}",
                cpu0.fatal()
            );
            n += usize::from(ev == SYSCALL);
            k.serve(ev);
        }
        [
            cpu0.test_in_ring_mode(),
            other.join().expect("CPU 1's thread"),
        ]
    });
    let s = lane.stats();
    println!("two busy CPUs, cap 1: in ring mode {in_ring:?}: {s:?}");
    assert_eq!(in_ring.iter().filter(|&&r| r).count(), 1, "{s:?}");
    assert!(
        s.events_exit > CALLS as u64 / 2 && s.events_ring > CALLS as u64 / 2,
        "one CPU's events by exit, the other's by ring: {s:?}"
    );
    drop(cpu0);
    drop(lane);
    drop(k);
}

/// `x1 = DATA; ldr x0, [x1]; svc` with modes flipping every slice: each switch costs one local
/// ASID flush that the newly active vCPU ran (counted in `tlbi`); then the kernel points DATA at a
/// new page with a new value at each slice's end (the next run switches vCPUs) and every 50
/// calls, and the guest never reads through a mapping removed while the other vCPU was active.
#[test]
fn the_two_vcpus_flush_their_asid_on_switch() {
    let o = LaneOptions {
        test_flip_every_slices: Some(1),
        ..rings(RingMode::On)
    };
    let Some(mut r) = rig_with(o) else { return };
    r.start(CODE, &load_loop());
    r.k.map(DATA, pte::USER_RW);
    r.k.write_user(DATA, &1u64.to_le_bytes());
    r.syscall();
    r.k.serve(SYSCALL);
    // Switches alone: one TLBI each. A run that switches and ends on an empty budget before it
    // enters leaves its flush owed, and the next switch's flush covers both.
    let before = r.lane.stats();
    let (mut last, mut owed, mut flushes) = (r.lane.stats(), false, 0);
    for _ in 0..400_000 {
        let ev = r.run();
        assert!(matches!(ev, SYSCALL | BUDGET), "{}", r.describe(ev));
        r.k.serve(ev);
        let now = r.lane.stats();
        let step = delta(&now, &last);
        owed |= step.ring_on + step.ring_off > 0;
        if owed && step.events_ring + step.events_exit > 0 {
            owed = false;
            flushes += 1;
        }
        last = now;
        let d = delta(&last, &before);
        if d.ring_on + d.ring_off >= 200 && !owed {
            break;
        }
    }
    let d = delta(&last, &before);
    println!("switches only: {flushes} flushes wanted, {d:?}");
    let switches = d.ring_on + d.ring_off;
    assert!(switches >= 200, "{d:?}");
    assert!((flushes..=switches).contains(&d.tlbi), "{flushes}: {d:?}");
    // Remaps at switch points and between them.
    let (mut want, mut calls, mut remaps) = (1u64, 0u64, 0u64);
    let remap = |r: &mut Rig, want: &mut u64| {
        *want += 1;
        let old = r.k.pte(DATA);
        r.k.map(DATA, pte::USER_RW);
        r.k.write_user(DATA, &want.to_le_bytes());
        assert_ne!(r.k.pte(DATA), old);
        r.cpu.flush(r.k.cpu_addr(), DATA, DATA + PAGE);
    };
    let before = r.lane.stats();
    while remaps < 1000 {
        let ev = r.run();
        match ev {
            SYSCALL => {
                let got = r.k.regs_mut().x[0];
                let s = r.lane.stats();
                assert_eq!(got, want, "call {calls}: a removed mapping was used: {s:?}");
                calls += 1;
                r.k.serve(SYSCALL);
                if calls.is_multiple_of(50) {
                    remap(&mut r, &mut want);
                    remaps += 1;
                }
            }
            // Unless the slice ended between the load and the SVC, which then brings the value
            // loaded before.
            BUDGET => {
                r.k.serve(BUDGET);
                if r.k.regs_mut().pc != LOAD_SVC {
                    remap(&mut r, &mut want);
                    remaps += 1;
                }
            }
            _ => panic!("{}", r.describe(ev)),
        }
    }
    let d = delta(&r.lane.stats(), &before);
    println!("{remaps} remaps over {calls} calls: {d:?}");
    assert!(d.ring_on > 50 && d.ring_off > 50, "{d:?}");
}

/// TCR_EL1.EPD0: no TTBR0 walks.
const EPD0: u64 = 1 << 7;

/// A new CPU owes a flush of the whole VM: its first entry goes by exit with TTBR0 walks off
/// (EPD0 read back before the entry), and the stub turns them on after the flush, so EL0 runs.
#[test]
fn an_entry_owing_a_vm_flush_starts_with_ttbr0_walks_off() {
    for mode in [RingMode::Off, RingMode::On] {
        let Some(mut r) = rig_with(rings(mode)) else {
            return;
        };
        r.start(CODE, &getppid_loop());
        r.syscall();
        let p = r.cpu.test_vm_flush_probe();
        assert_eq!(
            (
                p.exit_entries,
                p.walks_off,
                p.ring_entries,
                p.fills_owing_vm
            ),
            (1, 1, 0, 0),
            "{mode:?}: {p:?}"
        );
        let tcr = r.cpu.test_tcr().expect("the exit vCPU");
        assert_eq!(tcr & EPD0, 0, "{mode:?}: TCR_EL1 0x{tcr:x}");
        for _ in 0..100 {
            r.k.serve(SYSCALL);
            r.syscall();
        }
        assert_eq!(
            r.cpu.test_vm_flush_probe(),
            p,
            "{mode:?}: later entries owe none"
        );
    }
}

/// `ldr x0, [x1]; svc` with a pool of six pages: loads from three 2 MiB regions beside the code's,
/// then one in the next 1 GiB, which drops the tree and makes the code's fill re-level the pool.
/// Under rings `on` the ring vCPU stops before that re-level, and the entry after it goes by exit
/// with TTBR0 walks off; every load reads its page's value.
#[test]
fn a_re_level_under_rings_waits_for_the_ring_vcpu_to_stop() {
    let o = LaneOptions {
        pool_bytes: 6 * PAGE as usize,
        ..rings(RingMode::On)
    };
    let Some(mut r) = rig_with(o) else { return };
    r.start(CODE, &[a64::ldr_x(0, 1, 0), a64::svc(0), a64::b(-8)]);
    let pages = [CODE + (2 << 20), CODE + (4 << 20), 1 << 30];
    for (i, &va) in pages.iter().enumerate() {
        r.k.map(va, pte::USER_R);
        r.k.write_user(va, &(100 + i as u64).to_le_bytes());
    }
    let load = |r: &mut Rig, i: usize| {
        r.k.regs_mut().x[1] = pages[i];
        r.syscall();
        assert_eq!(r.k.regs_mut().x[0], 100 + i as u64, "page {i}");
        r.k.serve(SYSCALL);
    };
    load(&mut r, 0);
    load(&mut r, 1);
    let (p, before) = (r.cpu.test_vm_flush_probe(), r.lane.stats());
    assert_eq!(p.relevels, 0, "{p:?}");
    load(&mut r, 2);
    let (q, d) = (r.cpu.test_vm_flush_probe(), delta(&r.lane.stats(), &before));
    println!("re-level under rings: {q:?}, {d:?}");
    assert_eq!((q.relevels, q.relevels_ring_live), (1, 0), "{q:?}");
    assert_eq!((q.fills_owing_vm, d.relevels), (0, 1), "{q:?}, {d:?}");
    assert_eq!(
        (q.exit_entries - p.exit_entries, q.walks_off - p.walks_off),
        (1, 1),
        "{q:?}"
    );
    assert_eq!((q.ring_entries, d.ring_off), (0, 1), "{q:?}, {d:?}");
    // Back in ring mode, with the code and the far page both mapped.
    let before = r.lane.stats();
    for _ in 0..10 {
        load(&mut r, 2);
    }
    let d = delta(&r.lane.stats(), &before);
    assert_eq!(r.cpu.test_vm_flush_probe(), q, "{d:?}");
    assert!(r.cpu.test_in_ring_mode(), "{d:?}");
}

/// The same loads with rings off: the fill that re-levels maps nothing, the entry after it runs
/// the VM flush, and EL0's second fault maps the page. No fill maps while the flush is owed.
#[test]
fn an_exit_mode_re_level_maps_only_after_the_vm_flush() {
    let o = LaneOptions {
        pool_bytes: 6 * PAGE as usize,
        ..rings(RingMode::Off)
    };
    let Some(mut r) = rig_with(o) else { return };
    r.start(CODE, &[a64::ldr_x(0, 1, 0), a64::svc(0), a64::b(-8)]);
    let pages = [CODE + (2 << 20), CODE + (4 << 20), 1 << 30];
    for (i, &va) in pages.iter().enumerate() {
        r.k.map(va, pte::USER_R);
        r.k.write_user(va, &(100 + i as u64).to_le_bytes());
    }
    let load = |r: &mut Rig, i: usize| {
        r.k.regs_mut().x[1] = pages[i];
        r.syscall();
        assert_eq!(r.k.regs_mut().x[0], 100 + i as u64, "page {i}");
        r.k.serve(SYSCALL);
    };
    load(&mut r, 0);
    load(&mut r, 1);
    let (p, before) = (r.cpu.test_vm_flush_probe(), r.lane.stats());
    load(&mut r, 2);
    let (q, d) = (r.cpu.test_vm_flush_probe(), delta(&r.lane.stats(), &before));
    assert_eq!((q.relevels, q.fills_owing_vm), (1, 0), "{q:?}");
    assert_eq!(d.relevels, 1, "{d:?}");
    assert_eq!(
        (q.exit_entries - p.exit_entries, q.walks_off - p.walks_off),
        (1, 1),
        "{q:?}"
    );
}
