// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The facts probe: measures on this Mac what the lane's design takes as given (sections 3, 5, 6.3-6.9).
//! It prints one markdown row per fact and asserts only that every probe ran.
#![cfg(all(target_arch = "aarch64", target_os = "macos"))]

mod common;

use std::ffi::c_void;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::{Duration, Instant};
use std::{env, fs, ptr, thread};

use common::a64::{self, sr};
use wasmkernel_lane::hvf::{self, Exit, Hv, HvError, Vcpu, exit_reason, feature, reg, sys};

/// Hypervisor.framework allows one VM per process: every VM here is made and destroyed under it.
static VM_LOCK: Mutex<()> = Mutex::new(());

/// In the environment of the copies fact (h) runs: they only try `hv_vm_create`.
const CREATE_ONLY: &str = "WK_LANE_FACTS_CREATE_ONLY";

#[repr(C)]
#[derive(Default)]
struct Timebase {
    numer: u32,
    denom: u32,
}

unsafe extern "C" {
    fn mach_absolute_time() -> u64;
    fn mach_timebase_info(info: *mut Timebase) -> i32;
    fn sys_icache_invalidate(start: *mut c_void, len: usize);
}

/// The framework; every probe needs it.
fn hv() -> &'static Hv {
    hvf::hv().expect("Hypervisor.framework loads")
}

fn mach_now() -> u64 {
    // SAFETY: no arguments, no side effects.
    unsafe { mach_absolute_time() }
}

fn timebase() -> Timebase {
    let mut tb = Timebase::default();
    // SAFETY: a valid out-pointer.
    unsafe { mach_timebase_info(&mut tb) };
    tb
}

// Guest RAM: one host mapping at RAM_IPA, identity-mapped by the stage-1 tables at TABLES.
const RAM_IPA: u64 = 0x4000_0000;
const RAM_LEN: usize = 4 << 20;
const TABLES: usize = 0;
const EL1_CODE: usize = 0x1_0000; // the vectors, then EL1 code slots
const EL0_CODE: usize = 0x2_0000;
const EL0_DATA: usize = 0x3_0000;
const XONLY: usize = 0x3_8000;
const MADV: usize = 0x4_0000; // a 16 KiB host page of its own
const MADV_LEN: usize = 0x4000;
const UNMAPPED: u64 = RAM_IPA + 0x8_0000;
const SLOT: usize = 0x100;

// Stage-1 descriptor bits, 4 KiB granule.
const DESC: u64 = 0b11;
const AF: u64 = 1 << 10;
const SH_INNER: u64 = 3 << 8;
const AP_EL1_RW: u64 = 0;
const AP_EL0_RW: u64 = 1 << 6;
const AP_EL0_RO: u64 = 3 << 6;
const PXN: u64 = 1 << 53;
const UXN: u64 = 1 << 54;
const ADDR_MASK: u64 = 0x0000_ffff_ffff_f000;

const EL0T: u64 = 0;
const EL1H_MASKED: u64 = 0x3c5;
const PSTATE_PAN: u64 = 1 << 22;

// Vector n at VBAR_EL1 + n * 0x80 runs `hvc #(VEC + n)`.
const VEC: u16 = 0x100;
const VEC_EL1_SYNC: u16 = 4;
const VEC_EL0_SYNC: u16 = 8;
const VEC_EL0_IRQ: u16 = 9;

// SCTLR_EL1: RES1 bits, M, C, I, DZE, UCI; UCT, nTWI and nTWE stay 0 as in 6.3.
const SCTLR: u64 = 0x30d0_0800 | 1 | (1 << 2) | (1 << 12) | (1 << 14) | (1 << 26);
// TCR_EL1: T0SZ 16, 4 KiB granule, inner shareable write-back walks, TTBR1 walks off, IPS 36 bits.
const TCR: u64 =
    16 | (16 << 16) | (1 << 8) | (1 << 10) | (3 << 12) | (1 << 23) | (2 << 30) | (1 << 32);
const CPACR_FP: u64 = 3 << 20;
const CNTKCTL_EL0VCTEN: u64 = 1 << 1;

// Instructions the encoder does not cover, from the assembler.
const RDVL_X0: u32 = 0x04bf_5020;
const RDSVL_X0: u32 = 0x04bf_5820;
const FMOV_D0_XZR: u32 = 0x9e67_03e0;

fn ipa(off: usize) -> u64 {
    RAM_IPA + off as u64
}

fn ec(esr: u64) -> u64 {
    (esr >> 26) & 0x3f
}

#[derive(Default)]
struct Table {
    rows: Vec<(&'static str, String)>,
}

/// A row's verdict: the measurement matches the design, contradicts it, or could not show it.
enum Verdict {
    Same,
    Differs,
    NotShown,
}

impl From<bool> for Verdict {
    fn from(same: bool) -> Verdict {
        if same {
            Verdict::Same
        } else {
            Verdict::Differs
        }
    }
}

impl Table {
    fn row(
        &mut self,
        id: &'static str,
        cells: [&str; 3],
        measured: String,
        verdict: impl Into<Verdict>,
    ) {
        let [fact, design, expected] = cells;
        let verdict = match verdict.into() {
            Verdict::Same => "same",
            Verdict::Differs => "differs",
            Verdict::NotShown => "not shown",
        };
        let line = format!("| ({id}) {fact} | {design} | {expected} | {measured} | {verdict} |");
        println!("{line}");
        self.rows.push((id, line));
    }
}

struct Ran {
    exit: Result<Exit, HvError>,
    took: Duration,
    kicked: bool,
}

impl Ran {
    fn reason(&self) -> Option<u32> {
        self.exit.as_ref().ok().map(|e| e.reason)
    }

    /// The immediate of an `hvc` that left the guest.
    fn hvc(&self) -> Option<u16> {
        let e = self.exit.as_ref().ok()?;
        (e.reason == exit_reason::EXCEPTION && ec(e.syndrome) == 0x16).then_some(e.syndrome as u16)
    }

    /// The vector of ours the guest's exception reached.
    fn vector(&self) -> Option<u16> {
        self.hvc()?.checked_sub(VEC).filter(|n| *n < 16)
    }

    fn canceled(&self) -> bool {
        self.reason() == Some(exit_reason::CANCELED)
    }

    fn describe(&self) -> String {
        match &self.exit {
            Err(e) => format!("run failed: {e}"),
            Ok(x) => match x.reason {
                exit_reason::EXCEPTION => format!(
                    "exit EXCEPTION, syndrome 0x{:08x} (EC 0x{:02x})",
                    x.syndrome,
                    ec(x.syndrome)
                ),
                exit_reason::CANCELED if self.kicked => {
                    format!("no exit until the kick after {} ms", self.took.as_millis())
                }
                exit_reason::CANCELED => format!("CANCELED after {} µs", self.took.as_micros()),
                exit_reason::VTIMER_ACTIVATED => {
                    format!("VTIMER_ACTIVATED after {} µs", self.took.as_micros())
                }
                r => format!("exit reason {r}"),
            },
        }
    }
}

/// Runs the vCPU; another thread forces it out after `limit`.
fn run_for(v: &mut Vcpu, limit: Duration) -> Ran {
    let id = v.id();
    let state = Arc::new((Mutex::new(false), Condvar::new()));
    let kicked = Arc::new(AtomicBool::new(false));
    let watchdog = {
        let (state, kicked) = (state.clone(), kicked.clone());
        thread::spawn(move || {
            let (done, cv) = &*state;
            let guard = done.lock().unwrap_or_else(PoisonError::into_inner);
            let (guard, _) = cv
                .wait_timeout_while(guard, limit, |d| !*d)
                .unwrap_or_else(PoisonError::into_inner);
            if !*guard {
                kicked.store(true, Ordering::SeqCst);
                let _ = hv().vcpus_exit(&[id]);
            }
        })
    };
    let start = Instant::now();
    let exit = v.run();
    let took = start.elapsed();
    *state.0.lock().unwrap_or_else(PoisonError::into_inner) = true;
    state.1.notify_all();
    watchdog.join().expect("watchdog thread");
    Ran {
        exit,
        took,
        kicked: kicked.load(Ordering::SeqCst),
    }
}

struct Trap {
    vector: u16,
    esr: u64,
    elr: u64,
    far: u64,
}

impl Trap {
    fn text(&self, pc: u64) -> String {
        format!(
            "EC 0x{:02x} (ESR 0x{:08x}), ELR = pc{:+}",
            ec(self.esr),
            self.esr,
            self.elr.wrapping_sub(pc) as i64
        )
    }
}

/// Guest RAM: a host mapping holding the stage-1 tables, the vectors and the probes' code.
struct Ram {
    host: *mut u8,
    next_table: usize,
    next_el1: usize,
    next_el0: usize,
}

impl Ram {
    fn new() -> Ram {
        // SAFETY: an anonymous private mapping, checked below.
        let p = unsafe {
            libc::mmap(
                ptr::null_mut(),
                RAM_LEN,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_ANON | libc::MAP_PRIVATE,
                -1,
                0,
            )
        };
        assert_ne!(p, libc::MAP_FAILED, "guest RAM");
        Ram {
            host: p.cast(),
            next_table: TABLES + 0x1000,
            next_el1: EL1_CODE + 0x800,
            next_el0: EL0_CODE,
        }
    }

    fn ptr(&self, off: usize) -> *mut u8 {
        assert!(off < RAM_LEN);
        // SAFETY: inside the mapping.
        unsafe { self.host.add(off) }
    }

    fn read_u64(&self, off: usize) -> u64 {
        assert!(off.is_multiple_of(8));
        // SAFETY: inside the mapping and aligned; volatile because the guest writes it.
        unsafe { ptr::read_volatile(self.ptr(off).cast()) }
    }

    fn write_u64(&self, off: usize, v: u64) {
        assert!(off.is_multiple_of(8));
        // SAFETY: inside the mapping and aligned; volatile because the guest reads it.
        unsafe { ptr::write_volatile(self.ptr(off).cast(), v) }
    }

    fn put_code(&self, off: usize, code: &[u32]) {
        assert!(off.is_multiple_of(4) && off + code.len() * 4 <= RAM_LEN);
        for (i, w) in code.iter().enumerate() {
            // SAFETY: inside the mapping (checked above) and 4-aligned.
            unsafe { ptr::write_volatile(self.ptr(off + i * 4).cast::<u32>(), *w) };
        }
        // SAFETY: the range is inside the mapping; this cleans and invalidates it for fetches.
        unsafe { sys_icache_invalidate(self.ptr(off).cast(), code.len() * 4) };
    }

    /// Code in a fresh EL1 slot, so no fetch can see an older probe's words.
    fn el1(&mut self, code: &[u32]) -> u64 {
        assert!(code.len() * 4 <= SLOT && self.next_el1 + SLOT <= EL0_CODE);
        let off = self.next_el1;
        self.next_el1 += SLOT;
        self.put_code(off, code);
        ipa(off)
    }

    fn el0(&mut self, code: &[u32]) -> u64 {
        assert!(code.len() * 4 <= SLOT && self.next_el0 + SLOT <= EL0_DATA);
        let off = self.next_el0;
        self.next_el0 += SLOT;
        self.put_code(off, code);
        ipa(off)
    }

    /// Identity-maps the page at `off` with stage-1 `attrs` (4 levels, T0SZ 16).
    fn map_page(&mut self, off: usize, attrs: u64) {
        let va = ipa(off);
        let mut table = TABLES;
        for shift in [39, 30, 21] {
            let slot = table + ((va >> shift) & 511) as usize * 8;
            let e = self.read_u64(slot);
            table = if e & 1 == 0 {
                let t = self.next_table;
                self.next_table += 0x1000;
                assert!(self.next_table <= EL1_CODE, "out of table pages");
                self.write_u64(slot, ipa(t) | DESC);
                t
            } else {
                ((e & ADDR_MASK) - RAM_IPA) as usize
            };
        }
        let slot = table + ((va >> 12) & 511) as usize * 8;
        self.write_u64(slot, va | attrs | AF | SH_INNER | DESC);
    }

    fn build(&mut self) {
        for p in 0..16 {
            self.map_page(EL1_CODE + p * 0x1000, AP_EL1_RW | UXN);
            self.map_page(EL0_CODE + p * 0x1000, AP_EL0_RO | PXN);
        }
        for p in 0..8 {
            self.map_page(EL0_DATA + p * 0x1000, AP_EL0_RW | PXN | UXN);
        }
        self.map_page(XONLY, AP_EL1_RW | PXN);
        for p in 0..MADV_LEN / 0x1000 {
            self.map_page(MADV + p * 0x1000, AP_EL1_RW | PXN | UXN);
        }
        for n in 0..16u16 {
            self.put_code(
                EL1_CODE + n as usize * 0x80,
                &[a64::hvc(VEC + n), a64::b(0)],
            );
        }
    }
}

impl Drop for Ram {
    fn drop(&mut self) {
        // SAFETY: the mapping made in `new`, unmapped once.
        unsafe { libc::munmap(self.host.cast(), RAM_LEN) };
    }
}

/// The VM's RAM and one vCPU on this thread. Dropping it unmaps the RAM first.
struct Lab {
    v: Vcpu,
    ram: Ram,
}

impl Lab {
    fn new() -> Lab {
        let mut ram = Ram::new();
        ram.build();
        let flags = hvf::MEMORY_READ | hvf::MEMORY_WRITE | hvf::MEMORY_EXEC;
        // SAFETY: the RAM outlives the mapping: Lab's Drop unmaps it before the field drops.
        unsafe { hv().vm_map(ram.host, RAM_IPA, RAM_LEN, flags) }.expect("hv_vm_map of the RAM");
        let mut v = hv().vcpu_create().expect("hv_vcpu_create");
        for (r, val) in [
            (sys::MAIR_EL1, 0xff),
            (sys::TCR_EL1, TCR),
            (sys::TTBR0_EL1, ipa(TABLES)),
            (sys::VBAR_EL1, ipa(EL1_CODE)),
            (sys::CPACR_EL1, CPACR_FP),
            (sys::CNTKCTL_EL1, CNTKCTL_EL0VCTEN),
            (sys::SP_EL0, ipa(EL0_DATA + 0x7000)),
            (sys::SCTLR_EL1, SCTLR),
        ] {
            v.set_sys_reg(r, val).expect("vCPU set-up");
        }
        Lab { v, ram }
    }

    fn enter(&mut self, pc: u64, pstate: u64, xs: &[(u32, u64)]) {
        self.v.set_reg(reg::PC, pc).expect("set pc");
        self.v.set_reg(reg::CPSR, pstate).expect("set cpsr");
        for &(n, val) in xs {
            self.v.set_reg(reg::x(n), val).expect("set x");
        }
    }

    fn run(&mut self, limit: Duration) -> Ran {
        run_for(&mut self.v, limit)
    }

    fn el0(&mut self, code: &[u32], xs: &[(u32, u64)]) -> (u64, Ran) {
        let pc = self.ram.el0(code);
        self.enter(pc, EL0T, xs);
        (pc, self.run(Duration::from_secs(2)))
    }

    fn el1(&mut self, code: &[u32], pstate: u64, xs: &[(u32, u64)]) -> (u64, Ran) {
        let pc = self.ram.el1(code);
        self.enter(pc, pstate, xs);
        (pc, self.run(Duration::from_secs(2)))
    }

    fn trap(&self, ran: &Ran) -> Option<Trap> {
        Some(Trap {
            vector: ran.vector()?,
            esr: self.v.sys_reg(sys::ESR_EL1).ok()?,
            elr: self.v.sys_reg(sys::ELR_EL1).ok()?,
            far: self.v.sys_reg(sys::FAR_EL1).ok()?,
        })
    }

    fn x(&self, n: u32) -> u64 {
        self.v.reg(reg::x(n)).expect("get x")
    }

    /// An EL0 program that must trap to EL1 at once: the trap, or what happened instead.
    fn el0_trap(&mut self, code: &[u32], xs: &[(u32, u64)]) -> (u64, Result<Trap, String>) {
        let (pc, ran) = self.el0(code, xs);
        let t = self
            .trap(&ran)
            .filter(|t| t.vector == VEC_EL0_SYNC)
            .ok_or_else(|| ran.describe());
        (pc, t)
    }
}

impl Drop for Lab {
    fn drop(&mut self) {
        let _ = hv().vm_unmap(RAM_IPA, RAM_LEN);
    }
}

fn create_only() {
    let hv = match hvf::hv() {
        Ok(hv) => hv,
        Err(off) => return println!("create-only: {off}"),
    };
    // SAFETY: the facts probe never makes an Hvf; the VM made here is destroyed here.
    match unsafe { hv.vm_create(None) } {
        Ok(()) => {
            println!("create-only: ok");
            // SAFETY: as above.
            let _ = unsafe { hv.vm_destroy() };
        }
        Err(e) => println!("create-only: {e}"),
    }
}

#[test]
fn facts() {
    if env::var_os(CREATE_ONLY).is_some() {
        create_only();
        return;
    }
    let _vm = VM_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let mut t = Table::default();
    println!("| fact | design ref | expected | measured | verdict |");
    println!("|---|---|---|---|---|");
    let ipa_bits = (hv().default_ipa_bits(), hv().max_ipa_bits());
    let max_before_vm = hv().max_vcpu_count();

    // SAFETY: the facts probe never makes an Hvf; this VM is destroyed below.
    unsafe { hv().vm_create(None) }
        .expect("the first hv_vm_create (is the binary signed with the entitlement?)");
    fact_a(&mut t);
    fact_g(&mut t);
    fact_o(&mut t, max_before_vm);
    {
        let mut lab = Lab::new();
        fact_i(&mut lab, &mut t);
        fact_j(&mut lab, &mut t);
        fact_j2(&mut lab, &mut t);
        fact_j3(&mut lab, &mut t);
        fact_k(&mut lab, &mut t);
        fact_l(&mut lab, &mut t);
        fact_m(&mut lab, &mut t);
        fact_n(&mut lab, &mut t);
        fact_p(&mut lab, &mut t);
        fact_e(&mut lab, &mut t);
        fact_d(&mut lab, &mut t);
        fact_c(&mut lab, &mut t);
        fact_b(&mut lab, &mut t);
    }
    // SAFETY: the VM made above, with its vCPUs gone with the Lab.
    unsafe { hv().vm_destroy() }.expect("hv_vm_destroy");
    fact_f(&mut t, ipa_bits);
    fact_q(&mut t);
    fact_h(&mut t);

    t.rows.sort_by(|a, b| a.0.cmp(b.0));
    println!("\n--- facts table, by fact ---");
    println!("| fact | design ref | expected | measured | verdict |");
    println!("|---|---|---|---|---|");
    for (_, line) in &t.rows {
        println!("{line}");
    }
    let ran: Vec<&str> = t.rows.iter().map(|r| r.0).collect();
    for id in [
        "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q",
    ] {
        assert!(ran.contains(&id), "probe ({id}) did not run");
    }
}

fn fact_a(t: &mut Table) {
    // SAFETY: the facts probe never makes an Hvf; a second VM cannot exist (that is the fact).
    let r = unsafe { hv().vm_create(None) };
    let measured = match r {
        Ok(()) => "a second VM was created".to_string(),
        Err(e) => format!("second `hv_vm_create`: {e}"),
    };
    t.row(
        "a",
        [
            "a second `hv_vm_create` in the process",
            "3 (C6); 6.3 owner slot",
            "fails: one VM per process",
        ],
        measured,
        r.is_err(),
    );
}

fn fact_g(t: &mut Table) {
    const LEN: usize = 64 << 10;
    // SAFETY: an anonymous private mapping, checked below.
    let buf = unsafe {
        libc::mmap(
            ptr::null_mut(),
            LEN,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_ANON | libc::MAP_PRIVATE,
            -1,
            0,
        )
    };
    assert_ne!(buf, libc::MAP_FAILED);
    let buf = buf.cast::<u8>();
    let at = 0x8000_0000_u64;
    let try_map = |off: usize, ipa: u64, len: usize| {
        // SAFETY: inside `buf`, which outlives the mapping (unmapped at once below).
        let r =
            unsafe { hv().vm_map(buf.add(off), ipa, len, hvf::MEMORY_READ | hvf::MEMORY_WRITE) };
        if r.is_ok() {
            let _ = hv().vm_unmap(ipa, len);
        }
        r
    };
    let show = |r: Result<(), HvError>| match r {
        Ok(()) => "ok".to_string(),
        Err(e) => e.to_string(),
    };
    let r4 = try_map(0x1000, at, 0x4000);
    let r16 = try_map(0, at, 0x4000);
    let small = try_map(0, at, 0x1000);
    let ipa4 = try_map(0, at + 0x1000, 0x4000);
    // SAFETY: the mapping made above, no longer mapped in the VM.
    unsafe { libc::munmap(buf.cast(), LEN) };
    t.row(
        "g",
        [
            "`hv_vm_map` of a 4 KiB-aligned and a 16 KiB-aligned host range",
            "6.3 sizes",
            "16 KiB host alignment: 4 KiB-aligned fails, 16 KiB maps",
        ],
        format!(
            "host 4 KiB-aligned (16 KiB long): {}; host 16 KiB-aligned: {}; also 16 KiB-aligned host with a 4 KiB length: {}; 4 KiB-aligned IPA: {}",
            show(r4),
            show(r16),
            show(small),
            show(ipa4)
        ),
        r4.is_err() && r16.is_ok(),
    );
}

fn fact_o(t: &mut Table, before: Result<u32, HvError>) {
    let with_vm = hv().max_vcpu_count();
    let show = |r: Result<u32, HvError>| match r {
        Ok(n) => n.to_string(),
        Err(e) => e.to_string(),
    };
    t.row(
        "o",
        [
            "max vCPUs per VM",
            "6.4, 6.14 (ring vCPUs); 16 CPUs",
            "at least 16 CPU vCPUs + 8 ring vCPUs (cap max(1, 18/2 - 1)) = 24",
        ],
        format!(
            "`hv_vm_get_max_vcpu_count`: {} (before any VM: {})",
            show(with_vm),
            show(before)
        ),
        with_vm.is_ok_and(|n| n >= 24),
    );
}

fn fact_i(lab: &mut Lab, t: &mut Table) {
    let (pc, trap) = lab.el0_trap(&[a64::svc(0)], &[]);
    let (measured, same) = match trap {
        Ok(tr) => (tr.text(pc), ec(tr.esr) == 0x15 && tr.elr == pc + 4),
        Err(e) => (format!("no EL0 trap: {e}"), false),
    };
    t.row(
        "i",
        [
            "ELR after SVC at EL0",
            "6.4 table (SVC row); F2",
            "EC 0x15; ELR = pc + 4 (past the SVC)",
        ],
        measured,
        same,
    );
}

fn fact_j(lab: &mut Lab, t: &mut Table) {
    let pfr0 = lab.v.sys_reg(sys::ID_AA64PFR0_EL1).unwrap_or(0);
    let cases: [(&str, u32, &[u64]); 4] = [
        ("UDF", a64::udf(0), &[0x00]),
        ("HVC at EL0", a64::hvc(0), &[0x00]),
        (
            "MRS MIDR_EL1 at EL0",
            a64::mrs(0, sr::MIDR_EL1),
            &[0x18, 0x00],
        ),
        ("SVE RDVL with CPACR_EL1.ZEN = 0", RDVL_X0, &[0x19, 0x00]),
    ];
    let mut parts = Vec::new();
    let mut same = true;
    for (name, insn, accepted) in cases {
        let (pc, trap) = lab.el0_trap(&[insn], &[]);
        match trap {
            Ok(tr) => {
                same &= accepted.contains(&ec(tr.esr)) && tr.elr == pc;
                parts.push(format!("{name}: {}", tr.text(pc)));
            }
            Err(e) => {
                same = false;
                parts.push(format!("{name}: {e}"));
            }
        }
    }
    parts.push(format!("ID_AA64PFR0_EL1.SVE = {}", (pfr0 >> 32) & 0xf));
    t.row(
        "j",
        [
            "ESR classes at EL0: UDF, HVC, MRS MIDR_EL1, SVE trapped by CPACR",
            "6.4 table (EMULATE row); 6.8",
            "each traps to EL1 with pc at it; UDF and HVC 0x00, MRS 0x18 (or 0x00), SVE 0x19 (or 0x00 without SVE): the classes the lane hands kwemu as EMULATE",
        ],
        parts.join("; "),
        same,
    );
}

/// What a trap must show for one of (j2)'s cases.
struct Want {
    ec: &'static [u64],
    iss: Option<(u64, u64)>,
    elr: Elr,
}

enum Elr {
    AtPc,
    /// WFE completes without a trap when the event register is set, so the second one may trap.
    AtPcOrNext,
    At(u64),
    PcPlus2,
}

/// A (j2) case: name, code, x registers, a CPACR_EL1 for the run, what the trap must show.
type Case = (&'static str, Vec<u32>, Vec<(u32, u64)>, Option<u64>, Want);

fn fact_j2(lab: &mut Lab, t: &mut Table) {
    const DFSC: u64 = 0x3f;
    const WNR: u64 = 1 << 6;
    const CM: u64 = 1 << 8;
    let ro_page = ipa(EL0_CODE + 0xf000);
    let cases: Vec<Case> = vec![
        (
            "BRK #5",
            vec![a64::brk(5)],
            vec![],
            None,
            Want {
                ec: &[0x3c],
                iss: Some((0xffff, 5)),
                elr: Elr::AtPc,
            },
        ),
        (
            "WFI, nTWI = 0",
            vec![a64::wfi()],
            vec![],
            None,
            Want {
                ec: &[0x01],
                iss: Some((1, 0)),
                elr: Elr::AtPc,
            },
        ),
        (
            "two WFEs, nTWE = 0",
            vec![a64::wfe(), a64::wfe()],
            vec![],
            None,
            Want {
                ec: &[0x01],
                iss: Some((1, 1)),
                elr: Elr::AtPcOrNext,
            },
        ),
        (
            "MRS CTR_EL0, UCT = 0",
            vec![a64::mrs(0, sr::CTR_EL0)],
            vec![],
            None,
            Want {
                ec: &[0x18],
                iss: None,
                elr: Elr::AtPc,
            },
        ),
        (
            "SME RDSVL, SMEN = 0",
            vec![RDSVL_X0],
            vec![],
            None,
            Want {
                ec: &[0x1d, 0x00],
                iss: None,
                elr: Elr::AtPc,
            },
        ),
        (
            "FMOV, FPEN = 0",
            vec![FMOV_D0_XZR],
            vec![],
            Some(0),
            Want {
                ec: &[0x07],
                iss: None,
                elr: Elr::AtPc,
            },
        ),
        (
            "MSR TPIDR_EL1 at EL0",
            vec![a64::msr(sr::TPIDR_EL1, 0)],
            vec![],
            None,
            Want {
                ec: &[0x00, 0x18],
                iss: None,
                elr: Elr::AtPc,
            },
        ),
        (
            "ERET at EL0",
            vec![a64::eret()],
            vec![],
            None,
            Want {
                ec: &[0x00],
                iss: None,
                elr: Elr::AtPc,
            },
        ),
        (
            "SMC at EL0",
            vec![a64::smc(0)],
            vec![],
            None,
            Want {
                ec: &[0x00],
                iss: None,
                elr: Elr::AtPc,
            },
        ),
        (
            "store, no L3 entry",
            vec![a64::str_x(1, 0, 0)],
            vec![(0, UNMAPPED)],
            None,
            Want {
                ec: &[0x24],
                iss: Some((DFSC | WNR | CM, 0x07 | WNR)),
                elr: Elr::AtPc,
            },
        ),
        (
            "store to an EL0 read-only page",
            vec![a64::str_x(1, 0, 0)],
            vec![(0, ro_page)],
            None,
            Want {
                ec: &[0x24],
                iss: Some((DFSC | WNR | CM, 0x0f | WNR)),
                elr: Elr::AtPc,
            },
        ),
        (
            "DC CVAU at EL0, no L3 entry",
            vec![a64::dc_cvau(0)],
            vec![(0, UNMAPPED)],
            None,
            Want {
                ec: &[0x24],
                iss: Some((CM, CM)),
                elr: Elr::AtPc,
            },
        ),
        (
            "branch to a page with no L3 entry",
            vec![a64::br(0)],
            vec![(0, UNMAPPED)],
            None,
            Want {
                ec: &[0x20],
                iss: Some((DFSC, 0x07)),
                elr: Elr::At(UNMAPPED),
            },
        ),
        (
            "branch to pc + 2",
            vec![a64::br(0)],
            vec![],
            None,
            Want {
                ec: &[0x22],
                iss: None,
                elr: Elr::PcPlus2,
            },
        ),
    ];
    let mut parts = Vec::new();
    let mut same = true;
    for (name, code, mut xs, cpacr, want) in cases {
        let pc_next = ipa(lab.ram.next_el0);
        if matches!(want.elr, Elr::PcPlus2) {
            xs.push((0, pc_next + 2));
        }
        if let Some(c) = cpacr {
            lab.v.set_sys_reg(sys::CPACR_EL1, c).expect("cpacr");
        }
        let (pc, trap) = lab.el0_trap(&code, &xs);
        assert_eq!(pc, pc_next);
        if cpacr.is_some() {
            lab.v.set_sys_reg(sys::CPACR_EL1, CPACR_FP).expect("cpacr");
        }
        match trap {
            Ok(tr) => {
                let elr_ok = match want.elr {
                    Elr::AtPc => tr.elr == pc,
                    Elr::AtPcOrNext => tr.elr == pc || tr.elr == pc + 4,
                    Elr::At(a) => tr.elr == a,
                    Elr::PcPlus2 => tr.elr == pc + 2,
                };
                let iss_ok = want.iss.is_none_or(|(mask, val)| tr.esr & mask == val);
                same &= want.ec.contains(&ec(tr.esr)) && iss_ok && elr_ok;
                let far = if matches!(ec(tr.esr), 0x20 | 0x22 | 0x24) {
                    format!(", FAR 0x{:x}", tr.far)
                } else {
                    String::new()
                };
                parts.push(format!("{name}: {}{far}", tr.text(pc)));
            }
            Err(e) => {
                same = false;
                parts.push(format!("{name}: {e}"));
            }
        }
    }
    t.row(
        "j2",
        [
            "ESR values for the rest of the exits the stub decodes, and its own cases",
            "6.4 table and stub (WFI/WFE, CTR_EL0)",
            "BRK 0x3C imm; WFI/WFE 0x01; CTR 0x18; SME 0x1D/0x00; FP 0x07; MSR EL1 0x00/0x18; ERET, SMC 0x00; DA 0x24 (L3 translation 0x07, permission 0x0F, WnR on stores, CM on DC); IA 0x20; PC alignment 0x22",
        ],
        parts.join("; "),
        same,
    );
}

fn fact_j3(lab: &mut Lab, t: &mut Table) {
    // Words from the assembler (-march=armv8.4-a); x0 = the address, svc #0 follows each.
    const LDXR_W: u32 = 0x885f_7c01;
    const LDAXR: u32 = 0xc85f_fc01;
    const STXR: u32 = 0xc803_7c01;
    const LDAR: u32 = 0xc8df_fc01;
    const STLR: u32 = 0xc89f_fc01;
    const CAS: u32 = 0xc8a1_7c02;
    const LDADD: u32 = 0xf821_0002;
    let base = ipa(EL0_DATA + 0x100);
    let cases = [
        ("LDXR X +1", a64::ldxr(1, 0), 1),
        ("LDXR X +12 (crosses 16 B)", a64::ldxr(1, 0), 12),
        ("LDXR X +60 (crosses 64 B)", a64::ldxr(1, 0), 60),
        ("LDXR W +2", LDXR_W, 2),
        ("LDAXR X +1", LDAXR, 1),
        ("STXR X +1", STXR, 1),
        ("LDAR X +1", LDAR, 1),
        ("LDAR X +12 (crosses 16 B)", LDAR, 12),
        ("STLR X +12 (crosses 16 B)", STLR, 12),
        ("CAS X +1", CAS, 1),
        ("LDADD X +1", LDADD, 1),
        ("LDADD X +12 (crosses 16 B)", LDADD, 12),
        ("LDR X +60 (plain)", a64::ldr_x(1, 0, 0), 60),
    ];
    let mut parts = Vec::new();
    let mut faults = std::collections::HashMap::new();
    for (name, insn, off) in cases {
        let (pc, trap) = lab.el0_trap(&[insn, a64::svc(0)], &[(0, base + off)]);
        let text = match trap {
            Ok(tr) if ec(tr.esr) == 0x15 && tr.elr == pc + 8 => {
                faults.insert(name, false);
                "no fault".to_string()
            }
            Ok(tr) if ec(tr.esr) == 0x24 && tr.elr == pc => {
                faults.insert(name, tr.esr & 0x3f == 0x21);
                format!(
                    "faults, ESR 0x{:08x} (DFSC 0x{:02x}), FAR = x0{:+}",
                    tr.esr,
                    tr.esr & 0x3f,
                    tr.far.wrapping_sub(base + off) as i64
                )
            }
            Ok(tr) => tr.text(pc),
            Err(e) => e,
        };
        parts.push(format!("{name}: {text}"));
    }
    let fault = |n: &str| faults.get(n).copied().unwrap_or(false);
    let exclusives = [
        "LDXR X +1",
        "LDXR X +12 (crosses 16 B)",
        "LDXR X +60 (crosses 64 B)",
        "LDXR W +2",
        "LDAXR X +1",
        "STXR X +1",
    ]
    .iter()
    .all(|n| fault(n));
    let crossing_acq_rel = fault("LDAR X +12 (crosses 16 B)") && fault("STLR X +12 (crosses 16 B)");
    t.row(
        "j3",
        [
            "unaligned exclusive, acquire/release and LSE atomic accesses at EL0 (SCTLR_EL1.A = 0, nAA = 0)",
            "F2 (MISALIGNED); 6.3 SCTLR nAA; 6.4 alignment row; 6.12; tests/engine.rs `an_unaligned_ldxr_is_misaligned`",
            "exclusives fault when unaligned (alignment DFSC 0x21, as kwemu's MISALIGNED); acquire/release fault when crossing 16 B (nAA = 0); inside 16 B and LSE atomics may not fault (a known difference from kwemu)",
        ],
        parts.join("; "),
        exclusives && crossing_acq_rel,
    );
}

fn fact_k(lab: &mut Lab, t: &mut Table) {
    let code = [
        a64::mrs(0, sr::CNTFRQ_EL0),
        a64::mrs(1, sr::CNTVCT_EL0),
        a64::svc(0),
    ];
    let (pc, trap) = lab.el0_trap(&code, &[]);
    let (measured, same) = match trap {
        Ok(tr) if ec(tr.esr) == 0x15 && tr.elr == pc + 12 => {
            let frq = lab.x(0);
            (
                format!(
                    "CNTFRQ_EL0 = {frq} Hz and CNTVCT_EL0 = {} read at EL0 with no trap (the SVC after them was the first exception)",
                    lab.x(1)
                ),
                frq == 24_000_000,
            )
        }
        Ok(tr) => (format!("trapped before the SVC: {}", tr.text(pc)), false),
        Err(e) => (e, false),
    };
    t.row(
        "k",
        [
            "CNTFRQ_EL0 at EL0 with CNTKCTL_EL1.EL0VCTEN = 1",
            "6.9; F26; 6.8 table",
            "24 MHz, no trap",
        ],
        measured,
        same,
    );
}

fn field(v: u64, lsb: u32) -> u64 {
    (v >> lsb) & 0xf
}

fn fact_l(lab: &mut Lab, t: &mut Table) {
    let f = |r| hv().feature_reg(r).unwrap_or(u64::MAX);
    let isar0 = f(feature::ID_AA64ISAR0_EL1);
    let mmfr0 = f(feature::ID_AA64MMFR0_EL1);
    let mmfr1 = f(feature::ID_AA64MMFR1_EL1);
    let mmfr2 = f(feature::ID_AA64MMFR2_EL1);
    let ctr_f = f(feature::CTR_EL0);
    let dczid_f = f(feature::DCZID_EL0);
    let vcpu_view = [
        (sys::ID_AA64ISAR0_EL1, isar0),
        (sys::ID_AA64MMFR0_EL1, mmfr0),
        (sys::ID_AA64MMFR1_EL1, mmfr1),
        (sys::ID_AA64MMFR2_EL1, mmfr2),
    ]
    .iter()
    .all(|&(r, want)| lab.v.sys_reg(r) == Ok(want));
    let (_, ran) = lab.el1(
        &[
            a64::mrs(0, sr::CTR_EL0),
            a64::mrs(1, sr::DCZID_EL0),
            a64::hvc(2),
        ],
        EL1H_MASKED,
        &[],
    );
    let (ctr, dczid) = if ran.hvc() == Some(2) {
        (lab.x(0), lab.x(1))
    } else {
        (u64::MAX, u64::MAX)
    };

    let atomic = field(isar0, 20);
    let asid = field(mmfr0, 4);
    let tgran4 = field(mmfr0, 28);
    let pan = field(mmfr1, 20);
    let e0pd = field(mmfr2, 60);
    let at = field(mmfr2, 32);
    let line = |log2_words: u64| 4u64 << log2_words;
    let (imin, dmin) = (line(ctr & 0xf), line((ctr >> 16) & 0xf));
    let (idc, dic) = ((ctr >> 28) & 1, (ctr >> 29) & 1);
    let zva = line(dczid & 0xf);
    let dzp = (dczid >> 4) & 1;
    let measured = format!(
        "ISAR0.Atomic {atomic} (LSE {}); MMFR0.TGran4 {tgran4} ({}), ASIDBits {asid} ({} bits); MMFR1.PAN {pan}; MMFR2.E0PD {e0pd}, AT {at} (LSE2 {}); CTR_EL0 0x{ctr:x} (IminLine {imin} B, DminLine {dmin} B, IDC {idc}, DIC {dic}; kwemu 0x8444c004); DCZID_EL0 0x{dczid:x} ({zva} B, DZP {dzp}); feature-reg API agrees: CTR {}, DCZID {}, the vCPU's ID registers {}",
        if atomic >= 2 { "yes" } else { "no" },
        if tgran4 == 0 || tgran4 == 1 {
            "4 KiB granule"
        } else {
            "no 4 KiB granule"
        },
        if asid == 2 { 16 } else { 8 },
        if at >= 1 { "yes" } else { "no" },
        ctr_f == ctr,
        dczid_f == dczid,
        vcpu_view,
    );
    let same = atomic >= 2
        && (tgran4 == 0 || tgran4 == 1)
        && pan >= 1
        && zva == 64
        && dzp == 0
        && imin >= 64
        && dmin >= 64;
    t.row(
        "l",
        [
            "CPU features: LSE, 4 KiB granule, ASID bits, PAN, E0PD, LSE2, CTR_EL0, DCZID_EL0",
            "C9; F23; 6.3 registers; 6.7 DC ZVA; 6.8 CTR; risk 11",
            "LSE and a 4 KiB granule (needed); PAN (SPAN); 16-bit ASIDs, E0PD, LSE2 used if present; lines >= kwemu's 64 B; DC ZVA block 64 B",
        ],
        measured,
        same,
    );
}

fn fact_m(lab: &mut Lab, t: &mut Table) {
    lab.ram.put_code(
        XONLY,
        &[a64::movz(0, 1, 0), a64::ldr_x(1, 2, 0), a64::svc(0)],
    );
    let pc = ipa(XONLY);
    lab.enter(pc, EL0T, &[(0, 0), (2, pc)]);
    let ran = lab.run(Duration::from_secs(2));
    let (measured, same) = match lab.trap(&ran).filter(|t| t.vector == VEC_EL0_SYNC) {
        Some(tr) => {
            let x0 = lab.x(0);
            let dfsc = tr.esr & 0x3f;
            (
                format!(
                    "EL0 ran the first instruction (x0 = {x0}); then {}, FAR 0x{:x}",
                    tr.text(pc),
                    tr.far
                ),
                x0 == 1 && ec(tr.esr) == 0x24 && (0x0c..=0x0f).contains(&dfsc) && tr.elr == pc + 4,
            )
        }
        None => (ran.describe(), false),
    };
    t.row(
        "m",
        [
            "AP = EL1-only with UXN = 0: EL0 executes, a load faults",
            "6.6 rights table (X only)",
            "execute-only at EL0: code runs, its load is a permission fault (EC 0x24)",
        ],
        measured,
        same,
    );
}

fn fact_n(lab: &mut Lab, t: &mut Table) {
    let user = [(0, ipa(EL0_DATA)), (1, ipa(EL0_CODE))];
    let code = [
        a64::dc_cvau(0),
        a64::ic_ivau(0),
        a64::dc_cvau(1),
        a64::ic_ivau(1),
        a64::dsb_ish(),
        a64::isb(),
        a64::hvc(2),
    ];
    let pc = lab.ram.el1(&code);
    lab.enter(pc, EL1H_MASKED | PSTATE_PAN, &user);
    let pan_set = lab.v.reg(reg::CPSR).is_ok_and(|p| p & PSTATE_PAN != 0);
    let ran = lab.run(Duration::from_secs(2));
    let maint = match (ran.hvc(), lab.trap(&ran)) {
        (Some(2), _) => Ok(()),
        (_, Some(tr)) => Err(format!("fault: {}", tr.text(pc))),
        _ => Err(ran.describe()),
    };
    let load = [a64::ldr_x(2, 0, 0), a64::hvc(3)];
    let (lpc, with_pan) = lab.el1(&load, EL1H_MASKED | PSTATE_PAN, &user);
    let load_faults = lab
        .trap(&with_pan)
        .filter(|t| t.vector == VEC_EL1_SYNC)
        .map(|t| t.text(lpc));
    let (_, without_pan) = lab.el1(&load, EL1H_MASKED, &user);
    let load_ok_without = without_pan.hvc() == Some(3);
    let measured = format!(
        "PSTATE.PAN reads back {}; DC CVAU + IC IVAU on an EL0 data and an EL0 code page: {}; check: an EL1 load of the EL0 page with PAN: {}, without PAN: {}",
        pan_set as u8,
        match &maint {
            Ok(()) => "no fault".to_string(),
            Err(e) => e.clone(),
        },
        load_faults.as_deref().unwrap_or("no fault"),
        if load_ok_without {
            "no fault"
        } else {
            "faults"
        },
    );
    t.row(
        "n",
        [
            "DC CVAU and IC IVAU at EL1 on a user page with PAN set",
            "6.7 code the kernel writes",
            "no fault",
        ],
        measured,
        pan_set && maint.is_ok() && load_faults.is_some() && load_ok_without,
    );
}

fn fact_p(lab: &mut Lab, t: &mut Table) {
    const P1: u64 = 0x1111_2222_3333_4444;
    const P2: u64 = 0x5555_6666_7777_8888;
    const P3: u64 = 0x9999_aaaa_bbbb_cccc;
    let at = [(0, ipa(MADV))];
    let guest_read = |lab: &mut Lab| {
        let (_, ran) = lab.el1(&[a64::ldr_x(1, 0, 0), a64::hvc(3)], EL1H_MASKED, &at);
        if ran.hvc() == Some(3) {
            Ok(lab.x(1))
        } else {
            Err(ran.describe())
        }
    };
    let show = |r: &Result<u64, String>| match r {
        Ok(v) => format!("0x{v:x}"),
        Err(e) => e.clone(),
    };
    lab.ram.write_u64(MADV, P1);
    let g0 = guest_read(lab);
    // SAFETY: a whole 16 KiB host page inside the RAM mapping.
    let rc = unsafe { libc::madvise(lab.ram.ptr(MADV).cast(), MADV_LEN, libc::MADV_DONTNEED) };
    let h1 = lab.ram.read_u64(MADV);
    let g1 = guest_read(lab);
    lab.ram.write_u64(MADV, P2);
    let g2 = guest_read(lab);
    let (_, w) = lab.el1(
        &[a64::str_x(1, 0, 0), a64::dsb_ish(), a64::hvc(4)],
        EL1H_MASKED,
        &[(0, ipa(MADV)), (1, P3)],
    );
    let h3 = lab.ram.read_u64(MADV);
    let measured = format!(
        "guest read before: {}; madvise rc {rc}; after it the host reads 0x{h1:x} and the guest {}; host writes 0x{P2:x}, guest reads {}; guest writes 0x{P3:x} ({}), host reads 0x{h3:x}{}",
        show(&g0),
        show(&g1),
        show(&g2),
        if w.hvc() == Some(4) {
            "ok".to_string()
        } else {
            w.describe()
        },
        if h1 == P1 {
            " (the host kept the old value, so macOS did not drop the page: no replaced page was seen, and risk 9 stays open until a JIT reset's remap is tested on the lane)"
        } else {
            ""
        },
    );
    let agree = g0 == Ok(P1) && rc == 0 && g1 == Ok(h1) && g2 == Ok(P2) && h3 == P3;
    t.row(
        "p",
        [
            "`madvise(MADV_DONTNEED)` on a mapped host page: what the guest reads next",
            "risk 9",
            "the guest sees what the host sees, both ways, also after the host drops the page (HVF follows it)",
        ],
        measured,
        match (agree, h1 == P1) {
            (false, _) => Verdict::Differs,
            (true, true) => Verdict::NotShown,
            (true, false) => Verdict::Same,
        },
    );
}

fn fact_e(lab: &mut Lab, t: &mut Table) {
    let spin = lab.ram.el0(&[a64::b(0)]);
    let short = Duration::from_millis(100);
    let irq_taken = |lab: &Lab, ran: &Ran| lab.trap(ran).is_some_and(|t| t.vector == VEC_EL0_IRQ);

    lab.v.set_pending_irq(true).expect("set irq");
    lab.enter(spin, EL0T, &[]);
    let r1 = lab.run(Duration::from_millis(300));
    let taken1 = irq_taken(lab, &r1);
    let back = lab.v.pending_irq();

    lab.enter(spin, EL0T, &[]);
    let r2 = lab.run(short);
    let taken2 = irq_taken(lab, &r2);

    lab.v.set_pending_irq(true).expect("set irq");
    let (_, masked) = lab.el1(&[a64::hvc(5)], EL1H_MASKED, &[]);
    lab.enter(spin, EL0T, &[]);
    let r3 = lab.run(short);
    let taken3 = irq_taken(lab, &r3);

    lab.v.set_pending_irq(true).expect("set irq");
    lab.v.set_pending_irq(false).expect("clear irq");
    lab.enter(spin, EL0T, &[]);
    let r4 = lab.run(short);
    let taken4 = irq_taken(lab, &r4);

    let said = |taken: bool, ran: &Ran| {
        if taken {
            "taken".to_string()
        } else {
            format!("not taken ({})", ran.describe())
        }
    };
    let measured = format!(
        "set, then a run: {} in {} µs; read back after that run: {}; the next run without setting it: {}; set, a run that leaves by HVC with IRQs masked ({}), then a run: {}; set then cleared: {}",
        if taken1 { "taken at EL0" } else { "not taken" },
        r1.took.as_micros(),
        match back {
            Ok(b) => b.to_string(),
            Err(e) => e.to_string(),
        },
        said(taken2, &r2),
        if masked.hvc() == Some(5) {
            "hvc 5"
        } else {
            "unexpected exit"
        },
        said(taken3, &r3),
        said(taken4, &r4),
    );
    t.row(
        "e",
        [
            "`hv_vcpu_set_pending_interrupt`: one run or until cleared",
            "6.4 asynchronous exits, PREEMPT row ('the host deasserts it'); risk 1",
            "asserted until the host clears it",
        ],
        measured,
        taken1 && taken2 && !taken4,
    );
}

fn fact_d(lab: &mut Lab, t: &mut Table) {
    let tb = timebase();
    let ticks_per_ms = 1_000_000 * u64::from(tb.denom) / u64::from(tb.numer);
    let spin = lab.ram.el0(&[a64::b(0)]);
    let offset = lab.v.vtimer_offset().unwrap_or(0);
    let mask0 = lab.v.vtimer_masked();
    lab.v.set_vtimer_mask(false).expect("unmask");
    let cval = mach_now() - offset + ticks_per_ms;
    lab.v.set_sys_reg(sys::CNTV_CVAL_EL0, cval).expect("cval");
    lab.v.set_sys_reg(sys::CNTV_CTL_EL0, 1).expect("ctl");

    lab.enter(spin, EL0T, &[]);
    let r1 = lab.run(Duration::from_millis(500));
    let masked = lab.v.vtimer_masked();
    let ctl = lab.v.sys_reg(sys::CNTV_CTL_EL0).unwrap_or(u64::MAX);

    lab.enter(spin, EL0T, &[]);
    let r2 = lab.run(Duration::from_millis(100));

    lab.v.set_vtimer_mask(false).expect("unmask");
    lab.enter(spin, EL0T, &[]);
    let r3 = lab.run(Duration::from_millis(500));

    lab.v.set_sys_reg(sys::CNTV_CTL_EL0, 0).expect("ctl");
    lab.v.set_vtimer_mask(false).expect("unmask");
    lab.enter(spin, EL0T, &[]);
    let r4 = lab.run(Duration::from_millis(100));

    let vt = |r: &Ran| r.reason() == Some(exit_reason::VTIMER_ACTIVATED);
    let measured = format!(
        "vtimer offset {offset}, mask before {}; deadline 1 ms: {}; masked after it: {}; CNTV_CTL_EL0 0x{ctl:x}; the next run, timer still due: {}; after unmasking: {}; timer disabled and unmasked: {}",
        match mask0 {
            Ok(m) => m.to_string(),
            Err(e) => e.to_string(),
        },
        r1.describe(),
        match masked {
            Ok(m) => m.to_string(),
            Err(e) => e.to_string(),
        },
        r2.describe(),
        r3.describe(),
        r4.describe(),
    );
    t.row(
        "d",
        [
            "an armed CNTV_CVAL: exit reason; masked until unmasked",
            "6.5 the deadline; risk 1",
            "HV_EXIT_REASON_VTIMER_ACTIVATED; the timer stays masked until the host unmasks it",
        ],
        measured,
        vt(&r1) && masked == Ok(true) && r2.canceled() && r2.kicked && vt(&r3) && r4.canceled(),
    );
}

fn fact_c(lab: &mut Lab, t: &mut Table) {
    let (_, drain) = lab.el1(&[a64::hvc(6)], EL1H_MASKED, &[]);
    let clean = drain.hvc() == Some(6);
    let spin = lab.ram.el1(&[a64::b(0)]);
    let pre = hv().vcpus_exit(&[lab.v.id()]);
    lab.enter(spin, EL1H_MASKED, &[]);
    let r1 = lab.run(Duration::from_millis(300));
    lab.enter(spin, EL1H_MASKED, &[]);
    let r2 = lab.run(Duration::from_millis(100));
    let kept = r1.canceled() && !r1.kicked && r1.took < Duration::from_millis(50);
    let measured = format!(
        "no stale exit before: {clean}; `hv_vcpus_exit` while not running: {}; the next run: {}; the run after it: {}",
        match pre {
            Ok(()) => "ok".to_string(),
            Err(e) => e.to_string(),
        },
        r1.describe(),
        r2.describe(),
    );
    t.row(
        "c",
        [
            "`hv_vcpus_exit` before the run: kept or not",
            "6.5 kicks; risk 1",
            "kept for the next run (else kicks wait for the slice bound)",
        ],
        measured,
        clean && pre.is_ok() && kept && r2.kicked,
    );
}

fn fact_b(lab: &mut Lab, t: &mut Table) {
    let pc = lab.ram.el1(&[a64::hvc(7)]);
    lab.enter(pc, EL1H_MASKED, &[]);
    let id = lab.v.id();
    let foreign = thread::scope(|s| {
        // SAFETY: this thread waits in `join` and does not touch the vCPU meanwhile.
        s.spawn(move || unsafe { hv().run_on_any_thread(id) })
            .join()
            .expect("foreign thread")
    });
    let after = match foreign {
        Ok(()) => format!(" (exit: {:?})", lab.v.exit()),
        Err(_) => String::new(),
    };
    let (_, own) = lab.el1(&[a64::hvc(8)], EL1H_MASKED, &[]);
    let measured = format!(
        "`hv_vcpu_run` from another thread: {}{after}; the owner's next run: {}",
        match foreign {
            Ok(()) => "ran".to_string(),
            Err(e) => e.to_string(),
        },
        if own.hvc() == Some(8) {
            "runs".to_string()
        } else {
            own.describe()
        },
    );
    t.row(
        "b",
        [
            "`hv_vcpu_run` from another thread",
            "3 thread rule; 6.4 L1; 6.14 ring vCPUs",
            "fails: a vCPU runs only on the thread that made it",
        ],
        measured,
        foreign.is_err(),
    );
}

fn fact_f(t: &mut Table, before: (Result<u32, HvError>, Result<u32, HvError>)) {
    // SAFETY: the facts probe never makes an Hvf; the VM made here is destroyed here.
    let create36 = unsafe { hv().vm_create(Some(36)) };
    if create36.is_ok() {
        // SAFETY: as above.
        let _ = unsafe { hv().vm_destroy() };
    }
    let show = |r: Result<u32, HvError>| match r {
        Ok(n) => format!("{n} bits"),
        Err(e) => e.to_string(),
    };
    t.row(
        "f",
        [
            "default and max IPA size",
            "6.3 sizes",
            "default 36 bits; a 36-bit VM (host region at IPA 4 GiB) can be made",
        ],
        format!(
            "default {}, max {}; a VM with 36 bits: {}",
            show(before.0),
            show(before.1),
            match create36 {
                Ok(()) => "ok".to_string(),
                Err(e) => e.to_string(),
            }
        ),
        before.0 == Ok(36) && create36.is_ok(),
    );
}

fn fact_q(t: &mut Table) {
    let tb = timebase();
    let ns = |ticks: u64| (u128::from(ticks) * u128::from(tb.numer) / u128::from(tb.denom)) as i128;
    for _ in 0..1000 {
        std::hint::black_box((Instant::now(), mach_now()));
    }
    let m0a = mach_now();
    let i0 = Instant::now();
    let m0b = mach_now();
    thread::sleep(Duration::from_secs(1));
    for _ in 0..1000 {
        std::hint::black_box((Instant::now(), mach_now()));
    }
    let m1a = mach_now();
    let i1 = Instant::now();
    let m1b = mach_now();
    let inst = i1.duration_since(i0).as_nanos() as i128;
    let (lo, hi) = (ns(m1a - m0b), ns(m1b - m0a));
    let diff = inst - (lo + hi) / 2;
    t.row(
        "q",
        [
            "Rust `Instant` deltas against `mach_absolute_time` deltas over 1 s",
            "6.9 the time map; F26",
            "equal within 1 µs: one source",
        ],
        format!(
            "timebase {}/{} ({} Hz); over {inst} ns, Instant minus mach = {diff} ns (read window {} ns)",
            tb.numer,
            tb.denom,
            1_000_000_000 * u64::from(tb.denom) / u64::from(tb.numer),
            hi - lo
        ),
        lo - 1000 <= inst && inst <= hi + 1000,
    );
}

/// Copies this test binary to `dst` and re-signs the copy with `codesign args`.
fn copy_signed(src: &Path, dst: &Path, args: &[&str]) -> Result<(), String> {
    fs::copy(src, dst).map_err(|e| format!("copy: {e}"))?;
    let out = Command::new("codesign")
        .args(args)
        .arg(dst)
        .output()
        .map_err(|e| format!("codesign: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "codesign: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ))
    }
}

/// Runs a copy in create-only mode: the code it printed, or how it ended.
fn create_in(path: &Path) -> Result<String, String> {
    let out = Command::new(path)
        .args(["facts", "--exact", "--nocapture", "--test-threads", "1"])
        .env(CREATE_ONLY, "1")
        .output()
        .map_err(|e| format!("could not start: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    // libtest prints "test facts ... " on the same line first.
    if let Some((_, code)) = stdout.lines().find_map(|l| l.split_once("create-only: ")) {
        return Ok(code.to_string());
    }
    Err(match out.status.signal() {
        Some(sig) => format!("killed by signal {sig} before the test ran"),
        None => format!("exit {:?} with no create line", out.status.code()),
    })
}

fn fact_h(t: &mut Table) {
    let exe = env::current_exe().expect("test binary path");
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("facts-h");
    fs::create_dir_all(&dir).expect("scratch folder");
    let has_ent = Command::new("codesign")
        .args(["-d", "--entitlements", "-"])
        .arg(&exe)
        .output()
        .is_ok_and(|o| {
            String::from_utf8_lossy(&o.stdout).contains("com.apple.security.hypervisor")
                || String::from_utf8_lossy(&o.stderr).contains("com.apple.security.hypervisor")
        });
    let run = |name: &str, args: &[&str]| {
        let dst = dir.join(name);
        copy_signed(&exe, &dst, args).and_then(|()| create_in(&dst))
    };
    let unsigned = run("facts-unsigned", &["--remove-signature"]);
    let adhoc = run("facts-adhoc", &["--force", "-s", "-"]);
    let show = |r: &Result<String, String>| match r {
        Ok(s) => format!("`hv_vm_create` {s}"),
        Err(e) => e.clone(),
    };
    t.row(
        "h",
        [
            "the create probe from an unsigned copy (`codesign --remove-signature`)",
            "3 entitlement and signing; 6.11; tests/cli.rs (a copy without the entitlement)",
            "create fails; the lane is off with `no hypervisor entitlement`",
        ],
        format!(
            "signature removed: {}; this test binary has the entitlement: {has_ent}",
            show(&unsigned)
        ),
        unsigned.as_ref().is_ok_and(|s| s != "ok"),
    );
    t.row(
        "h2",
        [
            "the create probe from an ad hoc signed copy without the entitlement",
            "3 entitlement and signing; 6.11",
            "create fails; the lane is off with `no hypervisor entitlement`",
        ],
        format!("ad hoc signature, no entitlements: {}", show(&adhoc)),
        adhoc.as_ref().is_ok_and(|s| s != "ok"),
    );
}
