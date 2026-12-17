// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The native lane in the machine (design 6.11): selection, fallback and kernel set R on the
//! lane. Hypervisor.framework gives a process one VM, so a test that can open one holds `LANE`.

use std::sync::{Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel_lane::{Off, Stats};

use crate::console::{Control, Exit};
use crate::machine::tests::{
    EXIT_PROBE, PROBE, Run, START_1, Sink, real_smp_options, run, run_real_smp_with, run_wasm,
    smp_kernel, tiny, wat,
};
use crate::machine::{self, CpuEngine};
use crate::testdir::TempDir;

/// One VM per process: every test that may open the lane holds this.
static LANE: Mutex<()> = Mutex::new(());

fn lane_lock() -> MutexGuard<'static, ()> {
    LANE.lock().unwrap_or_else(PoisonError::into_inner)
}

const KWTEST: &str = "console=hvc0 rdinit=/usr/bin/kwtest";
const ON_1: &str = "[host] native lane: on (Hypervisor.framework, 1 CPU)";
const KERNEL_ON: &str = "wkcpu: native lane on (version 1)";

/// kwtest's rows that failed: `FAIL name: text`.
fn failed_rows(out: &str) -> Vec<&str> {
    out.lines()
        .filter_map(|l| l.trim_end().strip_prefix("FAIL "))
        .collect()
}

/// Set R's `smp.wasm` on one CPU with `engine`, stopped after `secs`.
fn real(engine: CpuEngine, cpio: &str, append: &str, secs: u64, stats: bool) -> Option<Run> {
    run_real_smp_with(1, cpio, append, secs, "the test gave up", |o| {
        o.cpu_engine = engine;
        o.stats = stats;
    })
}

#[test]
fn off_reasons_read_as_the_design() {
    let offs = [
        (Off::NotAarch64, "x86_64 host"),
        (Off::NoLse, "host CPU lacks LSE"),
        (Off::NoEntitlement, "no hypervisor entitlement"),
        (
            Off::NoKvm("ENOENT".into()),
            "/dev/kvm missing or not writable",
        ),
        (
            Off::VmTaken,
            "another machine in this process holds the macOS VM",
        ),
        (Off::NoLaneKernel, "this kernel has no lane support"),
        (Off::NotShared, "not a shared memory"),
        (Off::IsaMasked, "kw.isa= masks features"),
        (
            Off::Failed("hv_vm_map: HV_BAD_ARGUMENT".into()),
            "hv_vm_map: HV_BAD_ARGUMENT",
        ),
    ];
    for (off, why) in offs {
        assert_eq!(
            machine::lane_off_line(&off),
            format!("[host] native lane: off ({why}); kwemu runs user code")
        );
        assert_eq!(machine::lane_refused(&off), format!("native lane: {why}"));
    }
    assert_eq!(machine::lane_on_line(1), ON_1);
    assert_eq!(
        machine::lane_on_line(4),
        "[host] native lane: on (Hypervisor.framework, 4 CPUs)"
    );
}

/// A kernel without the probe, or one whose memory is not shared, is known before it runs.
#[test]
fn a_kernel_the_lane_cannot_run_is_known_before_the_boot() {
    let shared = |k: String| k.replace("(memory 1 65536)", "(memory 1 65536 shared)");
    let cases = [
        (
            shared(tiny("", "(call $exit (i32.const 7))")),
            Off::NoLaneKernel,
        ),
        (tiny(PROBE, EXIT_PROBE), Off::NotShared),
    ];
    for (k, off) in cases {
        let r = run_wasm(&wat(&k), |o| o.cpu_engine = CpuEngine::Native);
        let why = machine::lane_refused(&off);
        assert_eq!((r.exit.code, &r.exit.reason), (1, &why), "{r:?}");
        let r = run_wasm(&wat(&k), |o| o.cpu_engine = CpuEngine::Auto);
        assert!(r.log.contains(&machine::lane_off_line(&off)), "{r:?}");
        // The kernel runs on kwemu: a probe there is told why.
        let want = if off == Off::NotShared {
            -off.errno()
        } else {
            7
        };
        assert_eq!(r.exit.code, want, "{r:?}");
    }
}

#[test]
fn the_probe_is_enosys_on_another_cpu() {
    let k = smp_kernel(&format!("{START_1} (call $idle0)"), EXIT_PROBE)
        .replace("(table (export", &format!("{PROBE}\n(table (export"));
    let r = run_wasm(&wat(&k), |o| {
        o.cpus = 2;
        o.cpu_engine = CpuEngine::Native;
    });
    assert_eq!(r.exit.code, 38, "{r:?}");
}

#[test]
fn the_stats_line_has_lane_counters() {
    let s = Stats {
        exits: 30,
        exits_syscall: 10,
        exits_fault: 2,
        exits_fill: 9,
        exits_emulate: 3,
        exits_preempt: 4,
        exits_kick: 1,
        exits_other: 1,
        fills: 40,
        batch_filled: 500,
        flushes: 6,
        tlbi: 7,
        icache_pages: 8,
        guest_ns: 1_234_400_000,
        exit_ns: 2_000_000,
        bad_tables: 0,
        check_mismatches: 0,
        check_stale: 0,
    };
    let want = "[host] lane: exits 30 (syscall 10, fault 2, fill 9, emulate 3, preempt 4, kick 1, \
                other 1), fills 40, batch-filled 500, flushes 6, TLBI 7, icache pages 8, guest \
                time 1.234 s, exit time 0.002 s";
    assert_eq!(machine::lane_line(&s, false), want);
    let s = Stats {
        check_mismatches: 1,
        check_stale: 2,
        ..s
    };
    assert_eq!(
        machine::lane_line(&s, true),
        format!("{want}, check: 1 mismatches, 2 stale")
    );

    let _lane = lane_lock();
    // The shell's output, never the command line the console echoes, has the product.
    let say = r#"console=hvc0 rdinit=/bin/sh -- -c "echo lane-$((6*7)); poweroff -f""#;
    let Some(r) = real(CpuEngine::Native, "base.cpio", say, 300, true) else {
        return;
    };
    assert!(r.out.contains("lane-42"), "{r:?}");
    let line = r.log.lines().find(|l| l.starts_with("[host] lane: exits "));
    let line = line.unwrap_or_else(|| panic!("no lane line: {r:?}"));
    let syscalls = line
        .split("(syscall ")
        .nth(1)
        .and_then(|t| t.split(',').next())
        .and_then(|n| n.parse::<u64>().ok());
    assert!(syscalls.is_some_and(|n| n > 0), "{line}");
    assert_eq!(r.exit.code, 0, "{r:?}");
}

#[test]
fn kwtest_passes_on_the_lane_on_one_cpu() {
    let _lane = lane_lock();
    let Some(r) = real(CpuEngine::Native, "base-test.cpio", KWTEST, 900, false) else {
        return;
    };
    assert!(r.out.contains(KERNEL_ON), "{r:?}");
    assert!(r.log.contains(ON_1), "{r:?}");
    let failed = failed_rows(&r.out);
    let other: Vec<_> = failed
        .iter()
        .filter(|row| !LANE_FAILS.iter().any(|known| row.starts_with(known)))
        .collect();
    assert!(other.is_empty(), "{other:#?}\n{r:?}");
    let summary = format!("kwtest: {} failure(s)", failed.len());
    assert!(r.out.contains(&summary), "{summary}\n{r:?}");
    assert_eq!(r.exit.code, i32::from(!failed.is_empty()), "{r:?}");
}

/// The rows kwtest may fail on the lane: FPCR keeps the hardware's bits (design 6.12); the vDSO
/// row fails on kwemu too when kwtest runs this soon after boot, and passes a second later.
const LANE_FAILS: [&str; 2] = [
    "fp: FPCR reads back",
    "vdso: clock_gettime through the vdso equals the syscall",
];

/// Review Focus 1: while one machine holds the process's VM another runs on kwemu with the line,
/// and once the first has ended the next one gets the lane.
#[test]
fn a_second_machine_falls_back_and_the_next_one_gets_the_lane() {
    let _lane = lane_lock();
    let dir = TempDir::new();
    let hold = r#"console=hvc0 rdinit=/bin/sh -- -c "echo first-$((6*7)); sleep 600""#;
    let Some(mut first) = real_smp_options(1, "base.cpio", hold, &dir) else {
        return;
    };
    first.cpu_engine = CpuEngine::Native;
    let control = Control::new();
    let (out, log) = (Sink::default(), Sink::default());
    let holder = {
        let (control, out, log) = (control.clone(), out.clone(), log.clone());
        thread::spawn(move || run(&first, control, Box::new(out), Box::new(log)))
    };
    let t = Instant::now();
    while !out.text().contains("first-42") {
        assert!(!holder.is_finished(), "{}\n{}", out.text(), log.text());
        assert!(t.elapsed() < Duration::from_secs(300), "{}", log.text());
        thread::sleep(Duration::from_millis(50));
    }
    assert!(log.text().contains(ON_1), "{}", log.text());

    let say = r#"console=hvc0 rdinit=/bin/sh -- -c "echo ran-$((6*7)); poweroff -f""#;
    let second = real(CpuEngine::Auto, "base.cpio", say, 300, false).unwrap();
    let off = machine::lane_off_line(&Off::VmTaken);
    assert!(second.log.contains(&off), "{second:?}");
    assert!(second.out.contains("wkcpu: native lane off"), "{second:?}");
    assert!(second.out.contains("ran-42"), "{second:?}");
    assert_eq!(second.exit.code, 0, "{second:?}");

    control.stop(Exit {
        code: 0,
        reason: "the test is done with it".into(),
    });
    let ended = holder.join().unwrap();
    assert_eq!(ended.code, 0, "{ended:?}\n{}", log.text());

    let third = real(CpuEngine::Native, "base.cpio", say, 300, false).unwrap();
    assert!(third.log.contains(ON_1), "{third:?}");
    assert!(third.out.contains(KERNEL_ON), "{third:?}");
    assert_eq!(third.exit.code, 0, "{third:?}");
}
