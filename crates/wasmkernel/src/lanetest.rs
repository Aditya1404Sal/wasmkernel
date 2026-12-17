// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The native lane in the machine (design 6.11): selection, fallback and kernel set R on the
//! lane. The checks that need no VM run on every host; `hvf` opens the lane on an arm64 Mac.

use wasmkernel_lane::{Lane, Off, Stats};

use crate::machine::tests::{EXIT_PROBE, PROBE, START_1, run_wasm, smp_kernel, tiny, wat};
use crate::machine::{self, CpuEngine};

fn shared(k: String) -> String {
    k.replace("(memory 1 65536)", "(memory 1 65536 shared)")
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
    let backend = if cfg!(target_os = "macos") {
        "Hypervisor.framework"
    } else {
        "KVM"
    };
    assert_eq!(
        machine::lane_on_line(1),
        format!("[host] native lane: on ({backend}, 1 CPU)")
    );
    assert_eq!(
        machine::lane_on_line(4),
        format!("[host] native lane: on ({backend}, 4 CPUs)")
    );
}

/// A kernel without the probe, one whose memory is not shared, and a `kw.isa=` that masks
/// features are known before the kernel runs; a host with no backend says so first.
#[test]
fn a_kernel_the_lane_cannot_run_is_known_before_the_boot() {
    let cases = [
        (
            shared(tiny("", "(call $exit (i32.const 7))")),
            "",
            Off::NoLaneKernel,
        ),
        (tiny(PROBE, EXIT_PROBE), "", Off::NotShared),
        (
            shared(tiny(PROBE, EXIT_PROBE)),
            "console=hvc0 kw.isa=-aes",
            Off::IsaMasked,
        ),
    ];
    for (k, append, off) in cases {
        let off = Lane::no_backend().unwrap_or(off);
        let tune = |o: &mut machine::Options, engine| {
            o.cpu_engine = engine;
            if !append.is_empty() {
                o.append = Some(append.into());
            }
        };
        let r = run_wasm(&wat(&k), |o| tune(o, CpuEngine::Native));
        let why = machine::lane_refused(&off);
        assert_eq!((r.exit.code, &r.exit.reason), (1, &why), "{r:?}");
        assert!(!r.log.contains("native lane: on"), "{r:?}");
        let r = run_wasm(&wat(&k), |o| tune(o, CpuEngine::Auto));
        assert!(r.log.contains(&machine::lane_off_line(&off)), "{r:?}");
        assert!(!r.log.contains("native lane: on"), "{r:?}");
        // The kernel runs on kwemu: a probe there is told why.
        let want = if k.contains(PROBE) { -off.errno() } else { 7 };
        assert_eq!(r.exit.code, want, "{r:?}");
    }
}

/// Only `armv8` and `-feat` can turn a feature off; `+feat` adds, and words after `--` are init's.
#[test]
fn a_kw_isa_that_only_adds_leaves_the_lane_on() {
    let masked = [
        "kw.isa=-aes",
        "console=hvc0 kw.isa=armv8,+crc32",
        "kw.isa=+aes kw.isa=-lse",
        "kw.isa=aes,-sha2 -- smp",
    ];
    for c in masked {
        assert!(machine::isa_masked(c), "{c}");
    }
    let kept = [
        "",
        "console=hvc0",
        "kw.isa=+aes",
        "kw.isa=aes,lse,+dotprod",
        "console=hvc0 -- kw.isa=-aes",
        "kw.isas=-aes",
    ];
    for c in kept {
        assert!(!machine::isa_masked(c), "{c}");
    }
}

#[test]
fn the_probe_is_enosys_on_another_cpu() {
    let k = smp_kernel(&format!("{START_1} (call $idle0)"), EXIT_PROBE)
        .replace("(table (export", &format!("{PROBE}\n(table (export"));
    // `Auto`, so a host with no backend runs the kernel too.
    let r = run_wasm(&wat(&k), |o| {
        o.cpus = 2;
        o.cpu_engine = CpuEngine::Auto;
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
}

/// The lane itself, on Hypervisor.framework. A process has one VM, so each test holds `LANE`.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod hvf {
    use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
    use std::thread::{self, JoinHandle};
    use std::time::{Duration, Instant};

    use wasmkernel_lane::Off;

    use crate::console::{Control, Exit};
    use crate::load;
    use crate::machine::tests::{Run, Sink, real_smp_options, run, run_real_smp_with};
    use crate::machine::{self, CpuEngine};
    use crate::testdir::TempDir;

    static LANE: Mutex<()> = Mutex::new(());

    fn lane_lock() -> MutexGuard<'static, ()> {
        LANE.lock().unwrap_or_else(PoisonError::into_inner)
    }

    const KWTEST: &str = "console=hvc0 rdinit=/usr/bin/kwtest";
    const ON_1: &str = "[host] native lane: on (Hypervisor.framework, 1 CPU)";
    const KERNEL_ON: &str = "wkcpu: native lane on (version 1)";

    /// The rows kwtest may fail on the lane: FPCR keeps the hardware's bits (design 6.12).
    const LANE_FAILS: [&str; 1] = ["fp: FPCR reads back"];

    /// kwtest's rows that failed: `FAIL name: text`.
    fn failed_rows(out: &str) -> Vec<&str> {
        out.lines()
            .filter_map(|l| l.trim_end().strip_prefix("FAIL "))
            .collect()
    }

    /// False, with a skip line, when the environment's SMP kernel has no lane support (set Q).
    fn set_r() -> bool {
        let Some(smp) = std::env::var_os("UNKERNEL_TEST_SMP_KERNEL") else {
            return true;
        };
        let lane = std::fs::read(&smp)
            .ok()
            .and_then(|b| load::kernel_kind(&b).ok())
            .is_some_and(|k| k.lane);
        if !lane {
            eprintln!(
                "skipped: set UNKERNEL_TEST_SMP_KERNEL (and UNKERNEL_TEST_KERNEL) to a set R kernel: {} has no lane support",
                std::path::Path::new(&smp).display()
            );
        }
        lane
    }

    /// Set R's `smp.wasm` on one CPU with `engine`, stopped after `secs`.
    fn real(engine: CpuEngine, cpio: &str, append: &str, secs: u64, stats: bool) -> Option<Run> {
        if !set_r() {
            return None;
        }
        run_real_smp_with(1, cpio, append, secs, "the test gave up", |o| {
            o.cpu_engine = engine;
            o.stats = stats;
        })
    }

    #[test]
    fn a_lane_run_prints_its_counters() {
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

    /// A machine on its own thread, stopped and joined when dropped: a failed assertion never
    /// leaves it holding the VM for the tests after it.
    struct Holder {
        control: Arc<Control>,
        thread: Option<JoinHandle<Exit>>,
    }

    impl Holder {
        fn running(&self) -> bool {
            self.thread.as_ref().is_some_and(|t| !t.is_finished())
        }

        fn end(&mut self) -> Option<Exit> {
            self.control.stop(Exit {
                code: 0,
                reason: "the test is done with it".into(),
            });
            self.thread.take()?.join().ok()
        }
    }

    impl Drop for Holder {
        fn drop(&mut self) {
            self.end();
        }
    }

    /// Review Focus 1: while one machine holds the process's VM another runs on kwemu with the
    /// line, and once the first has ended the next one gets the lane.
    #[test]
    fn a_second_machine_falls_back_and_the_next_one_gets_the_lane() {
        let _lane = lane_lock();
        if !set_r() {
            return;
        }
        let dir = TempDir::new();
        let hold = r#"console=hvc0 rdinit=/bin/sh -- -c "echo first-$((6*7)); sleep 600""#;
        let Some(mut first) = real_smp_options(1, "base.cpio", hold, &dir) else {
            return;
        };
        first.cpu_engine = CpuEngine::Native;
        let control = Control::new();
        let (out, log) = (Sink::default(), Sink::default());
        let mut holder = {
            let (c, out, log) = (control.clone(), out.clone(), log.clone());
            let thread = thread::spawn(move || run(&first, c, Box::new(out), Box::new(log)));
            Holder {
                control,
                thread: Some(thread),
            }
        };
        let t = Instant::now();
        while !out.text().contains("first-42") {
            assert!(holder.running(), "{}\n{}", out.text(), log.text());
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

        let ended = holder.end().expect("the holder's exit");
        assert_eq!(ended.code, 0, "{ended:?}\n{}", log.text());

        let third = real(CpuEngine::Native, "base.cpio", say, 300, false).unwrap();
        assert!(third.log.contains(ON_1), "{third:?}");
        assert!(third.out.contains(KERNEL_ON), "{third:?}");
        assert_eq!(third.exit.code, 0, "{third:?}");
    }
}
