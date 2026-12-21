// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The native lane in the machine: selection, fallback and kernel set R on the
//! lane. The checks that need no VM run on every host; `hvf` opens the lane on an arm64 Mac.

use std::path::PathBuf;

use wasmkernel_lane::{Lane, Off, Stats};

use crate::load;
use crate::machine::tests::{
    EXIT_PROBE, PROBE, Run, START_1, run_real_smp_with, run_wasm, smp_kernel, tiny, wat,
};
use crate::machine::{self, CpuEngine, Initrd};

fn shared(k: String) -> String {
    k.replace("(memory 1 65536)", "(memory 1 65536 shared)")
}

const KWTEST: &str = "console=hvc0 rdinit=/usr/bin/kwtest";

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

/// Kernel set Q's folder (`smp.wasm`, `initramfs/`) from `WASMKERNEL_TEST_SET_Q`; else the skip line.
fn set_q() -> Option<PathBuf> {
    let Some(q) = std::env::var_os("WASMKERNEL_TEST_SET_Q") else {
        eprintln!("skipped: set WASMKERNEL_TEST_SET_Q to kernel set Q's folder");
        return None;
    };
    Some(PathBuf::from(q))
}

/// A kwtest or abitest row: `ok   NAME: text` or `FAIL NAME: text` (NAME is the whole text
/// when it has no ": ").
#[derive(Debug)]
struct Row<'a> {
    ok: bool,
    name: &'a str,
    #[cfg_attr(
        not(all(target_arch = "aarch64", target_os = "macos")),
        allow(dead_code, reason = "only the hvf tests read it")
    )]
    text: &'a str,
}

fn rows(out: &str) -> Vec<Row<'_>> {
    out.lines()
        .filter_map(|l| {
            let l = l.trim_end();
            let (ok, text) = match l.strip_prefix("ok   ") {
                Some(t) => (true, t),
                None => (false, l.strip_prefix("FAIL ")?),
            };
            let name = text.split_once(": ").map_or(text, |(n, _)| n);
            Some(Row { ok, name, text })
        })
        .collect()
}

/// The rows' verdicts and names, in order.
fn verdicts<'a>(rows: &[Row<'a>]) -> Vec<(bool, &'a str)> {
    rows.iter().map(|r| (r.ok, r.name)).collect()
}

/// `prog`'s summary line agrees with its FAIL rows, and the exit with the summary: 0, or halt (1).
fn assert_summary(r: &Run, prog: &str, what: &str) {
    let failed = rows(&r.out).iter().filter(|x| !x.ok).count();
    let summary = format!("{prog}: {failed} failure(s)");
    assert!(r.out.contains(&summary), "{what}: no {summary:?}\n{r:?}");
    assert_eq!(r.exit.code, i32::from(failed > 0), "{what}: {r:?}");
}

/// Set R with the lane off runs kwtest row for row as set Q at 1, 2 and 4 CPUs, but for the vDSO
/// set Q lacks: set R's `vdso` row, and set Q's `clock_gettime without a vDSO` row name.
#[test]
fn set_r_with_the_lane_off_equals_set_q() {
    if !set_r() {
        return;
    }
    let Some(q) = set_q() else {
        return;
    };
    let (q_smp, q_cpio) = (
        q.join("smp.wasm"),
        q.join("initramfs").join("base-test.cpio"),
    );
    for cpus in [1, 2, 4] {
        let what = format!("{cpus} CPU(s)");
        let Some(r) = run_real_smp_with(cpus, "base-test.cpio", KWTEST, 900, "gave up", |_| {})
        else {
            return;
        };
        let on_q = |o: &mut machine::Options| {
            o.kernel = Some(q_smp.clone());
            o.initrd = Initrd::File(q_cpio.clone());
        };
        let set_q = run_real_smp_with(cpus, "base-test.cpio", KWTEST, 900, "gave up", on_q)
            .expect("set Q's run");
        assert!(r.out.contains("wkcpu: native lane off"), "{what}: {r:?}");
        assert!(
            !set_q.out.contains("wkcpu:"),
            "{what}: set Q has no shim: {set_q:?}"
        );
        let (mut r_rows, mut q_rows) = (rows(&r.out), rows(&set_q.out));
        let vdso = r_rows.iter().filter(|x| x.name == "vdso").count();
        assert_eq!(vdso, 1, "{what}: set R's vdso row: {r:?}");
        r_rows.retain(|x| x.name != "vdso");
        let clock = q_rows
            .iter_mut()
            .filter(|x| x.name == "clock_gettime without a vDSO")
            .map(|x| x.name = "clock_gettime")
            .count();
        assert_eq!(clock, 1, "{what}: set Q's clock_gettime row: {set_q:?}");
        assert_eq!(verdicts(&r_rows), verdicts(&q_rows), "{what}");
        assert!(r_rows.iter().all(|x| x.ok), "{what}: {r:?}");
        assert_summary(&r, "kwtest", &format!("set R, {what}"));
        assert_summary(&set_q, "kwtest", &format!("set Q, {what}"));
        assert_eq!(r.exit.code, 0, "{what}: {r:?}");
    }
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
        relevels: 5,
        flushes: 6,
        tlbi: 7,
        icache_pages: 8,
        guest_ns: 1_234_400_000,
        exit_ns: 2_000_000,
        bad_tables: 0,
        check_mismatches: 0,
        check_stale: 0,
        ring_on: 3,
        ring_off: 2,
        events_ring: 900,
        events_exit: 11,
        withdrawn: 1,
        ring_thread_ns: 1_200_000,
    };
    let want = "[host] lane: exits 30 (syscall 10, fault 2, fill 9, emulate 3, preempt 4, kick 1, \
                other 1), fills 40, batch-filled 500, re-levels 5, flushes 6, TLBI 7, icache pages 8, guest \
                time 1.234 s, exit time 0.002 s, ring on 3, ring off 2, ring events 900, exit \
                events 11, withdrawn 1, ring thread 0.001 s";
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
    use std::sync::mpsc::{self, RecvTimeoutError};
    use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
    use std::thread::{self, JoinHandle};
    use std::time::{Duration, Instant};

    use wasmkernel_lane::{Off, RingMode};

    use super::{KWTEST, Row, assert_summary, rows, set_r, verdicts};
    use crate::api::{Command, Machine};
    use crate::console::{Control, Exit};
    use crate::hostdir::HostDir;
    use crate::machine::tests::{Run, Sink, lookup, real_smp_options, run, run_real_smp_with};
    use crate::machine::{self, CpuEngine, Options};
    use crate::mounts::{MountOptions, MountSpec};
    use crate::testdir::TempDir;
    use crate::tty::{End, Output};
    use crate::vsock::Vsock;

    static LANE: Mutex<()> = Mutex::new(());

    fn lane_lock() -> MutexGuard<'static, ()> {
        LANE.lock().unwrap_or_else(PoisonError::into_inner)
    }

    const ON_1: &str = "[host] native lane: on (Hypervisor.framework, 1 CPU)";
    const KERNEL_ON: &str = "wkcpu: native lane on (version 1)";

    /// What may differ between kwemu and the lane because the lane runs on the real CPU, and why:
    /// a prefix of a kwtest or abitest row's text (after `ok   ` or `FAIL `) or of an output line.
    pub(crate) const EXCUSED: &[(&str, &str)] = &[
        (
            "fp: FPCR reads back",
            "FPCR keeps the bits the CPU implements (AFP, the trap enables, EBF, FZ16); kwemu clears them",
        ),
        (
            "cntfrq_el0",
            "CNTFRQ_EL0 is the hardware's (24 MHz here); kwemu's is 1 GHz",
        ),
        (
            STXR,
            "an STXR to another address in the LDXR's 64-byte granule is CONSTRAINED UNPREDICTABLE: \
             this CPU lets it pass (as arm64 Linux on it), kwemu fails it",
        ),
    ];

    const STXR: &str = "stxr status";

    /// Whether `lane` (and `kwemu`, given) differ only where the EXCUSED row `prefix` says.
    fn keeps(prefix: &str, kwemu: Option<&str>, lane: &str) -> bool {
        let fields = |t: &str| -> Vec<String> {
            t[prefix.len()..]
                .split_whitespace()
                .map(str::to_owned)
                .collect()
        };
        match prefix {
            // s1 s2 s3 s4 s5 mem[3] mem[4]: only the STXR to mem[4] (s4) and mem[4] differ.
            STXR => {
                let l = fields(lane);
                l.len() == 7
                    && (l[3].as_str(), l[6].as_str()) == ("0", "0000000000000063")
                    && kwemu.is_none_or(|k| {
                        let k = fields(k);
                        k.len() == 7
                            && (k[3].as_str(), k[6].as_str()) == ("1", "0000000000000000")
                            && [0, 1, 2, 4, 5].iter().all(|&i| k[i] == l[i])
                    })
            }
            _ => true,
        }
    }

    /// Why the lane's `lane` may differ from kwemu's `kwemu` (the same row or line), if it may:
    /// both must be the EXCUSED row, and the rest of the row must still hold.
    fn excused(kwemu: &str, lane: &str) -> Option<&'static str> {
        let &(prefix, why) = EXCUSED
            .iter()
            .find(|(p, _)| kwemu.starts_with(p) && lane.starts_with(p))?;
        keeps(prefix, Some(kwemu), lane).then_some(why)
    }

    /// `excused` for a lane run without a kwemu run beside it.
    fn excused_alone(lane: &str) -> Option<&'static str> {
        let &(prefix, why) = EXCUSED.iter().find(|(p, _)| lane.starts_with(p))?;
        keeps(prefix, None, lane).then_some(why)
    }

    #[test]
    fn an_excused_row_still_checks_what_its_reason_does_not_name() {
        // kwtest's jit row waits for its signals, so no count of them is excused.
        let jit = |bad: u32, sigs: u32| {
            format!(
                "jit: hot() and fphot() on 2 CPUs at once, at least 3 times each: {bad} bad; \
                 at least {sigs} signals per thread, 7 ms"
            )
        };
        let kw = jit(0, 20);
        for (bad, sigs) in [(0, 1), (0, 2), (1, 2), (0, 0)] {
            assert_eq!(excused(&kw, &jit(bad, sigs)), None, "{bad} bad, {sigs}");
            assert_eq!(excused_alone(&jit(bad, sigs)), None, "{bad} bad, {sigs}");
        }
        let stxr = |f: &str| format!("stxr status                      {f}");
        let kw = stxr("0 1 1 1 0 0000000000001234 0000000000000000");
        let lane = stxr("0 1 1 0 0 0000000000001234 0000000000000063");
        assert!(excused(&kw, &lane).is_some());
        for other in [
            "0 0 1 0 0 0000000000001234 0000000000000063",
            "1 1 1 0 0 0000000000001234 0000000000000063",
            "0 1 1 0 1 0000000000001234 0000000000000063",
            "0 1 1 0 0 0000000000001235 0000000000000063",
            "0 1 1 0 0 0000000000001234 0000000000000064",
            "0 1 1 1 0 0000000000001234 0000000000000063",
        ] {
            assert_eq!(excused(&kw, &stxr(other)), None, "{other}");
        }
        // Both lines must be the excused row.
        assert_eq!(excused("cntfrq_el0 1", "cntvct_el0 2"), None);
        assert_eq!(excused("cntvct_el0 2", "cntfrq_el0 1"), None);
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
        let other: Vec<_> = rows(&r.out)
            .into_iter()
            .filter(|row| !row.ok && excused_alone(row.text).is_none())
            .collect();
        assert!(other.is_empty(), "{other:#?}\n{r:?}");
        assert_summary(&r, "kwtest", "1 CPU");
    }

    /// Rows that fail on kwemu, or on the lane unless EXCUSED, or are not the same rows.
    fn disagreements(kwemu: &[Row], lane: &[Row]) -> Vec<String> {
        let (kn, ln) = (verdicts(kwemu), verdicts(lane));
        if kn.iter().map(|v| v.1).ne(ln.iter().map(|v| v.1)) {
            return vec![format!("other rows:\nkwemu {kn:?}\nlane  {ln:?}")];
        }
        let fails = |r: &Row| if r.ok { "ok  " } else { "FAIL" };
        kwemu
            .iter()
            .zip(lane)
            .filter(|(k, l)| !k.ok || (!l.ok && excused(k.text, l.text).is_none()))
            .map(|(k, l)| {
                format!(
                    "kwemu {} {}\nlane  {} {}",
                    fails(k),
                    k.text,
                    fails(l),
                    l.text
                )
            })
            .collect()
    }

    /// kwtest and abitest on set R give the same row names and verdicts (not text) on both engines
    /// at 1, 2 and 4 CPUs; a lane row may fail only as EXCUSED says, printed with its reason.
    #[test]
    fn kwtest_and_abitest_agree_on_both_engines() {
        let _lane = lane_lock();
        if !set_r() {
            return;
        }
        for cpus in [1, 2, 4] {
            for prog in ["kwtest", "abitest"] {
                let what = format!("{prog} on {cpus} CPU(s)");
                let append = format!("console=hvc0 rdinit=/usr/bin/{prog}");
                let ran = |engine| {
                    run_real_smp_with(cpus, "base-test.cpio", &append, 900, "gave up", |o| {
                        o.cpu_engine = engine;
                    })
                };
                let Some(kwemu) = ran(CpuEngine::Kwemu) else {
                    return;
                };
                let lane = ran(CpuEngine::Native).expect("the lane's run");
                assert!(lane.out.contains(KERNEL_ON), "{what}: {lane:?}");
                assert!(
                    lane.log.contains(&machine::lane_on_line(cpus)),
                    "{what}: {lane:?}"
                );
                let (k, l) = (rows(&kwemu.out), rows(&lane.out));
                assert!(k.len() > 5, "{what}: {kwemu:?}");
                let d = disagreements(&k, &l);
                assert!(d.is_empty(), "{what}:\n{}", d.join("\n"));
                assert_summary(&kwemu, prog, &format!("{what}, kwemu"));
                assert_summary(&lane, prog, &format!("{what}, lane"));
                for (a, b) in k.iter().zip(&l).filter(|(_, b)| !b.ok) {
                    let why = excused(a.text, b.text).unwrap_or_default();
                    eprintln!(
                        "{what}: excused: kwemu {:?}, lane {:?}: {why}",
                        a.text, b.text
                    );
                }
            }
        }
    }

    /// kwtest and abitest pass with every CPU in ring mode at 1, 2 and 4 CPUs (a row fails only
    /// as EXCUSED says), and most of their events came through the rings.
    #[test]
    fn kwtest_and_abitest_pass_with_rings_on() {
        let _lane = lane_lock();
        if !set_r() {
            return;
        }
        for cpus in [1, 2, 4] {
            for prog in ["kwtest", "abitest"] {
                let what = format!("{prog} on {cpus} CPU(s), rings on");
                let append = format!("console=hvc0 rdinit=/usr/bin/{prog}");
                let Some(r) =
                    run_real_smp_with(cpus, "base-test.cpio", &append, 900, "gave up", |o| {
                        o.cpu_engine = CpuEngine::Native;
                        o.lane_rings = RingMode::On;
                        o.stats = true;
                    })
                else {
                    return;
                };
                assert!(r.out.contains(KERNEL_ON), "{what}: {r:?}");
                let bad: Vec<_> = rows(&r.out)
                    .into_iter()
                    .filter(|row| !row.ok && excused_alone(row.text).is_none())
                    .collect();
                assert!(bad.is_empty(), "{what}: {bad:#?}\n{r:?}");
                assert_summary(&r, prog, &what);
                let (ring, exit) = (
                    lane_count(&r.log, "ring events"),
                    lane_count(&r.log, "exit events"),
                );
                eprintln!("{what}: {ring} events by ring, {exit} by exit");
                assert!(ring > exit, "{what}: {}", r.log);
            }
        }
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

    /// While one machine holds the process's VM another runs on kwemu with the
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

    // ---- Guests: small programs from `WASMKERNEL_TEST_LANE_GUESTS` (built from
    // tests/lane-guests by its build.sh), mounted read-only at /mnt/g. ----

    /// The guests' folder; without `WASMKERNEL_TEST_LANE_GUESTS`, None and the skip line.
    fn guest_dir() -> Option<std::path::PathBuf> {
        let Some(d) = std::env::var_os("WASMKERNEL_TEST_LANE_GUESTS") else {
            eprintln!("skipped: set WASMKERNEL_TEST_LANE_GUESTS to the lane's guest folder");
            return None;
        };
        Some(d.into())
    }

    /// The guests' folder `host`, read-only at /mnt/g.
    fn guests_mount(host: &std::path::Path) -> MountSpec {
        MountSpec {
            path: "/mnt/g".into(),
            fs: Arc::new(HostDir::new(host).expect("the guests' folder")),
            opts: MountOptions {
                read_only: true,
                ..MountOptions::default()
            },
        }
    }

    /// Set R on `cpus` CPUs with the shell's init (guest ASLR off), the guests at /mnt/g and
    /// `--stats`; stopped and joined when dropped, so a failed assertion never keeps the VM.
    struct Guests {
        m: Machine,
        control: Arc<Control>,
        log: Sink,
        what: String,
        _dir: TempDir,
    }

    impl Guests {
        fn start(cpus: u32, engine: CpuEngine, tune: impl FnOnce(&mut Options)) -> Option<Self> {
            if !set_r() {
                return None;
            }
            let host = guest_dir()?;
            let dir = TempDir::new();
            let append = "console=hvc0 rdinit=/init";
            let mut o = real_smp_options(cpus, "base-test.cpio", append, &dir)?;
            o.vsock = Some(Vsock {
                mounts: vec![guests_mount(&host)],
                ..Vsock::cli()
            });
            o.cpu_engine = engine;
            o.stats = true;
            tune(&mut o);
            let (control, out, log) = (Control::new(), Sink::default(), Sink::default());
            let (bo, bl) = (Box::new(out), Box::new(log.clone()));
            let m = Machine::start_in(o.clone(), lookup(&o), control.clone(), bo, bl)
                .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
            let g = Guests {
                m,
                control,
                log,
                what: format!("{engine:?} on {cpus} CPU(s)"),
                _dir: dir,
            };
            if engine != CpuEngine::Kwemu {
                // The probe runs before init: the line is there once a program can run.
                g.run("/bin/true", &[], 120);
                assert!(
                    g.log.text().contains(&machine::lane_on_line(cpus)),
                    "{}",
                    g.log()
                );
            }
            Some(g)
        }

        fn log(&self) -> String {
            self.log.text()
        }

        /// Runs `prog` with `args` to its end (SIGKILL after `secs`): its output.
        fn run(&self, prog: &str, args: &[&str], secs: u64) -> Output {
            let cmd = Command::new(prog)
                .args(args.iter().copied())
                .run_timeout(Duration::from_secs(secs));
            self.m
                .exec(&cmd)
                .unwrap_or_else(|e| panic!("{}: {prog} {args:?}: {e:?}\n{}", self.what, self.log()))
        }

        /// `/mnt/g/NAME args`, which must exit with `status`: its stdout.
        fn guest(&self, name: &str, args: &[&str], secs: u64, status: u8) -> String {
            let o = self.run(&format!("/mnt/g/{name}"), args, secs);
            let out = String::from_utf8_lossy(&o.stdout).into_owned();
            let err = String::from_utf8_lossy(&o.stderr);
            assert_eq!(
                o.status,
                End::Exited(status),
                "{}: {name} {args:?}:\n{out}\n{err}\n{}",
                self.what,
                self.log()
            );
            eprintln!("{}: {name} {args:?}:\n{out}", self.what);
            out
        }

        /// Stops the machine; the log with its `--stats` lines. The machine must not have ended
        /// on its own (a lane fatal is exit 255).
        fn end(self) -> String {
            let exit = self.m.stop(Exit {
                code: 0,
                reason: "the test is done with it".into(),
            });
            let log = self.log();
            assert_eq!(
                exit.reason, "the test is done with it",
                "{}: {log}",
                self.what
            );
            log
        }
    }

    impl Drop for Guests {
        fn drop(&mut self) {
            self.control.stop(Exit {
                code: 0,
                reason: "the test is done with it".into(),
            });
            let _ = self.m.wait_timeout(Duration::from_secs(30));
        }
    }

    /// The `[host] lane:` line's counter `name` (`emulate`, `fills`, `mismatches`, `stale`, ...).
    fn lane_count(log: &str, name: &str) -> u64 {
        let line = log
            .lines()
            .find(|l| l.starts_with("[host] lane: exits "))
            .unwrap_or_else(|| panic!("no lane line: {log}"));
        let after = |key: &str| line.split(key).nth(1);
        let n = match name {
            "mismatches" | "stale" => after("check: ").and_then(|t| {
                let (m, rest) = t.split_once(" mismatches, ")?;
                Some(if name == "mismatches" {
                    m
                } else {
                    rest.split(' ').next()?
                })
            }),
            _ => after(&format!("{name} ")).and_then(|t| t.split([',', ')']).next()),
        };
        n.and_then(|n| n.trim().parse().ok())
            .unwrap_or_else(|| panic!("no {name} in {line}"))
    }

    /// Check mode found no confirmed mismatch; stale suspects are printed, not failed.
    fn assert_no_mismatch(log: &str, what: &str) {
        let (m, stale) = (lane_count(log, "mismatches"), lane_count(log, "stale"));
        eprintln!("{what}: check mode: {m} confirmed mismatches, {stale} stale");
        assert_eq!(
            m, 0,
            "{what}: a confirmed check-mode mismatch (stop rule): {log}"
        );
    }

    /// The same guest on kwemu and on the lane, whose outputs agree line for line but for `skip`
    /// lines (each with its reason) and EXCUSED ones: the lane's output and log.
    fn on_both(
        name: &str,
        args: &[&str],
        status: u8,
        skip: &[(&str, &str)],
    ) -> Option<(String, String)> {
        let kwemu = Guests::start(1, CpuEngine::Kwemu, |_| {})?;
        let k = kwemu.guest(name, args, 600, status);
        kwemu.end();
        let lane = Guests::start(1, CpuEngine::Native, |_| {})?;
        let l = lane.guest(name, args, 600, status);
        let log = lane.end();
        let (kl, ll): (Vec<_>, Vec<_>) = (k.lines().collect(), l.lines().collect());
        assert_eq!(kl.len(), ll.len(), "{name} {args:?}: kwemu\n{k}\nlane\n{l}");
        for (a, b) in kl.iter().zip(&ll).filter(|(a, b)| a != b) {
            let why = skip
                .iter()
                .find(|(p, _)| a.starts_with(p) && b.starts_with(p))
                .map(|&(_, w)| w)
                .or_else(|| excused(a.trim_start(), b.trim_start()));
            let Some(why) = why else {
                panic!("{name} {args:?}: kwemu {a:?}, lane {b:?}\nkwemu\n{k}\nlane\n{l}");
            };
            eprintln!("{name}: excused: kwemu {a:?}, lane {b:?}: {why}");
        }
        Some((l, log))
    }

    /// Loads, stores and jumps to never-mapped user addresses, the upper half (the stub, its
    /// tables, a data page) and addresses at or above 2^48 are SIGSEGV.
    #[test]
    fn unmapped_upper_half_and_high_addresses_segfault() {
        let _lane = lane_lock();
        let Some((out, _)) = on_both("segv", &[], 0, &[]) else {
            return;
        };
        let cases = out.lines().filter(|l| l.contains(": signal 11 ")).count();
        assert_eq!(cases, 14 * 3, "{out}");
        assert!(out.contains("segv: 0 case(s) without SIGSEGV"), "{out}");
    }

    /// HVC, SMC, MSR and MRS of EL1 registers, ERET, DAIF access and EL1 system instructions are
    /// SIGILL at EL0, and so is EL0 PMU access (kwemu refuses it).
    #[test]
    fn el1_instructions_at_el0_sigill() {
        let _lane = lane_lock();
        let Some((out, _)) = on_both("sigill", &[], 0, &[]) else {
            return;
        };
        assert_eq!(
            out.lines().filter(|l| l.contains(" signal 4 ")).count(),
            23,
            "{out}"
        );
        assert_eq!(
            out.lines().filter(|l| l.starts_with("pmu: ")).count(),
            4,
            "{out}"
        );
        assert!(
            out.contains("sigill: 0 instruction(s) without SIGILL"),
            "{out}"
        );
    }

    /// A write to a read-only page, a jump into a page without exec, a read of an execute-only
    /// page and the rest of `prot` fault (or not) as the kernel says on kwemu.
    #[test]
    fn ro_nx_and_xo_pages_fault_as_the_kernel_says() {
        let _lane = lane_lock();
        let Some((out, _)) = on_both("prot", &[], 0, &[]) else {
            return;
        };
        let line = |what: &str| {
            out.lines()
                .find(|l| l.starts_with(what))
                .unwrap_or_else(|| panic!("no {what}: {out}"))[what.len()..]
                .trim()
                .to_string()
        };
        for what in [
            "read-only: write",
            "read-write, no exec: exec",
            "exec-only: read",
            "PROT_NONE: read",
            "mprotect to read-only: write",
            "mprotect exec to no exec: exec",
        ] {
            assert_eq!(line(what), "signal 11 code 2", "{what}: {out}");
        }
        assert_eq!(line("after munmap: read"), "signal 11 code 1", "{out}");
        assert_eq!(line("exec-only: exec"), "ok 0x2a", "{out}");
        assert_eq!(line("mprotect no exec to exec: exec"), "ok 0x2a", "{out}");
    }

    /// At 2 and 4 CPUs with check mode, no CPU reads a page after munmap returned (10,000 rounds),
    /// and after fork parent, child and a parent thread see only their own writes.
    #[test]
    fn a_munmapped_page_is_never_read_again() {
        let _lane = lane_lock();
        for cpus in [2, 4] {
            let check = |o: &mut Options| o.lane_check = true;
            let Some(g) = Guests::start(cpus, CpuEngine::Native, check) else {
                return;
            };
            let out = g.guest("munmap", &["munmap", "10000"], 900, 0);
            assert!(out.contains("10000 rounds"), "{out}");
            assert!(
                out.contains(": 0 read(s) after munmap returned, 0 wrong value(s)"),
                "{out}"
            );
            let out = g.guest("munmap", &["cow", "1000"], 900, 0);
            assert!(out.contains("cow: 1000 forks"), "{out}");
            assert!(
                out.contains("parent saw 0 foreign word(s), child 0, the reader 0 in "),
                "{out}"
            );
            let log = g.end();
            assert_no_mismatch(&log, &format!("{cpus} CPUs"));
            assert!(
                lane_count(&log, "kick") > 0,
                "{cpus} CPUs: shootdowns kick: {log}"
            );
        }
    }

    /// With `while (1);` on every CPU a stop, and a timeout (124, as `--timeout` stops), still
    /// end the machine within 2 s.
    #[test]
    fn spinning_cpus_still_stop_in_time() {
        let _lane = lane_lock();
        for cpus in [1, 2, 4] {
            for (code, reason) in [(124, "timeout"), (130, "stopped")] {
                let Some(g) = Guests::start(cpus, CpuEngine::Native, |_| {}) else {
                    return;
                };
                let mut p =
                    g.m.spawn(&Command::new("/mnt/g/spin"))
                        .expect("spin starts");
                // A spin that never prints still ends: its reader then sees the end.
                let (cancel, cancelled) = mpsc::channel::<()>();
                let watchdog = {
                    let control = g.control.clone();
                    thread::spawn(move || {
                        let wait = cancelled.recv_timeout(Duration::from_secs(300));
                        if wait == Err(RecvTimeoutError::Timeout) {
                            control.stop(Exit {
                                code: 124,
                                reason: "no spinning line".into(),
                            });
                        }
                    })
                };
                let mut out = p.stdout.take().expect("stdout");
                let mut seen = Vec::new();
                let want = format!("spinning on {cpus} CPUs");
                while !String::from_utf8_lossy(&seen).contains(&want) {
                    let mut b = [0; 256];
                    let n = std::io::Read::read(&mut out, &mut b).expect("spin's output");
                    assert!(n > 0, "spin ended: {:?}\n{}", seen, g.log());
                    seen.extend_from_slice(&b[..n]);
                }
                // Spinning for a while first: every CPU's slices run out with no syscall.
                thread::sleep(Duration::from_millis(500));
                let t = Instant::now();
                g.control.stop(Exit {
                    code,
                    reason: reason.into(),
                });
                let exit = g.m.wait_timeout(Duration::from_secs(10));
                let took = t.elapsed();
                eprintln!("{cpus} CPU(s), {reason}: ended {took:?} after the stop");
                let exit = exit.unwrap_or_else(|| panic!("no end in 10 s: {}", g.log()));
                assert_eq!(
                    (exit.code, exit.reason.as_str()),
                    (code, reason),
                    "{}",
                    g.log()
                );
                assert!(
                    took < Duration::from_secs(2),
                    "{cpus} CPU(s): {took:?}: {}",
                    g.log()
                );
                drop(cancel);
                watchdog.join().expect("the watchdog");
                drop(p);
            }
        }
    }

    /// 4 CPUs map, touch, unmap and read shared ranges beside fork storms, with check mode: no
    /// stale read, no mismatch. `WASMKERNEL_TEST_STRESS_SECS` shortens the 300 s.
    #[test]
    fn shootdown_stress_for_five_minutes() {
        let _lane = lane_lock();
        let secs: u64 = std::env::var("WASMKERNEL_TEST_STRESS_SECS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(300);
        let Some(g) = Guests::start(4, CpuEngine::Native, |o| o.lane_check = true) else {
            return;
        };
        let s = secs.to_string();
        let out = g.guest("stress", &[&s], secs + 300, 0);
        assert!(
            out.contains(&format!("stress: {secs} s on 4 CPUs")),
            "{out}"
        );
        assert!(
            out.contains("stale reads 0, reads in a gone window 0, bad children 0"),
            "{out}"
        );
        let log = g.end();
        assert_no_mismatch(&log, "4 CPUs");
    }

    /// The shootdown stress with check mode while every CPU flips between exit and ring mode
    /// every 3 slices: no stale read, no mismatch. `WASMKERNEL_TEST_STRESS_SECS` shortens it.
    #[test]
    fn shootdown_stress_while_modes_flip() {
        let _lane = lane_lock();
        let secs: u64 = std::env::var("WASMKERNEL_TEST_STRESS_SECS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(300);
        let flip = |o: &mut Options| {
            o.lane_check = true;
            o.lane_rings = RingMode::Auto;
            o.lane_flip_every_slices = Some(3);
        };
        let Some(g) = Guests::start(4, CpuEngine::Native, flip) else {
            return;
        };
        let s = secs.to_string();
        let out = g.guest("stress", &[&s], secs + 300, 0);
        assert!(
            out.contains(&format!("stress: {secs} s on 4 CPUs")),
            "{out}"
        );
        assert!(
            out.contains("stale reads 0, reads in a gone window 0, bad children 0"),
            "{out}"
        );
        let log = g.end();
        assert_no_mismatch(&log, "4 CPUs, modes flipping");
        let (on, off) = (lane_count(&log, "ring on"), lane_count(&log, "ring off"));
        eprintln!("4 CPUs, modes flipping: {on} switches on, {off} off");
        assert!(on > 100 && off > 100, "{log}");
    }

    /// A shell that sleeps 1 s ten times under `auto`: the ring threads hold a core for under 5%
    /// of the machine's time, since a ring thread parks once its post is withdrawn.
    #[test]
    fn a_sleeping_guest_parks_the_ring_thread() {
        let _lane = lane_lock();
        let sleeps = r#"console=hvc0 rdinit=/bin/sh -- -c "for i in 0 1 2 3 4 5 6 7 8 9; do sleep 1; done; poweroff -f""#;
        if !set_r() {
            return;
        }
        let t = Instant::now();
        let Some(r) = run_real_smp_with(1, "base.cpio", sleeps, 300, "gave up", |o| {
            o.cpu_engine = CpuEngine::Native;
            o.lane_rings = RingMode::Auto;
            o.stats = true;
        }) else {
            return;
        };
        let wall = t.elapsed();
        assert_eq!(r.exit.code, 0, "{r:?}");
        let line = r.log.lines().find(|l| l.starts_with("[host] lane: exits "));
        let line = line.unwrap_or_else(|| panic!("no lane line: {r:?}"));
        let ring_s: f64 = line
            .split("ring thread ")
            .nth(1)
            .and_then(|t| t.split(' ').next())
            .and_then(|n| n.parse().ok())
            .unwrap_or_else(|| panic!("no ring thread time: {line}"));
        let share = ring_s / wall.as_secs_f64();
        eprintln!(
            "10 sleeps: ring thread {ring_s} s of {:.3} s ({:.2}%): {line}",
            wall.as_secs_f64(),
            share * 100.0
        );
        assert!(wall >= Duration::from_secs(10), "{r:?}");
        assert!(share < 0.05, "{line}");
    }

    /// CPUs 1 and 2 run an instruction the lane gives to kwemu (mrs midr_el1) hot while CPU 0
    /// unmaps their data page, with check mode: nothing reads after munmap returned.
    #[test]
    fn a_hot_emulated_instruction_survives_a_remote_unmap() {
        let _lane = lane_lock();
        let Some(g) = Guests::start(4, CpuEngine::Native, |o| o.lane_check = true) else {
            return;
        };
        let out = g.guest("hotemu", &["20"], 300, 0);
        assert!(out.contains("(midr 0xf0000, 0 wrong)"), "{out}");
        assert!(
            out.contains(": 0 read(s) after munmap returned, 0 wrong value(s)"),
            "{out}"
        );
        let log = g.end();
        assert!(lane_count(&log, "emulate") > 100_000, "{log}");
        assert_no_mismatch(&log, "4 CPUs");
    }

    /// With a 1 MiB shadow pool (256 tables), pages one per 2 MiB (a table each) are written and
    /// checked twice: 4,096, whose tables fit the default pool but not this one, then 16,384.
    #[test]
    fn a_big_heap_outgrows_the_pool_and_stays_correct() {
        let _lane = lane_lock();
        let tune = |o: &mut Options| {
            o.lane_pool_bytes = Some(1 << 20);
            o.lane_check = true;
        };
        // The boot and /bin/true fill too (about 6,700): a machine that ran only those.
        let Some(base) = Guests::start(1, CpuEngine::Native, tune) else {
            return;
        };
        let base = lane_count(&base.end(), "fills");
        for pages in [4096_u64, 16_384] {
            let Some(g) = Guests::start(1, CpuEngine::Native, tune) else {
                return;
            };
            let out = g.guest("bigheap", &[&pages.to_string()], 600, 0);
            let mib = pages / 256;
            assert!(
                out.contains(&format!("bigheap: {pages} pages ({mib} MiB)")),
                "{out}"
            );
            assert!(out.contains("checked twice: 0 wrong byte(s)"), "{out}");
            let log = g.end();
            // Each of the three passes fills every page again; a pool that kept the tables
            // would fill them once.
            let fills = lane_count(&log, "fills").saturating_sub(base);
            eprintln!("bigheap {pages}: {fills} fills beyond the baseline's {base}");
            assert!(fills > 2 * pages, "{pages} pages, {fills} fills: {log}");
            assert_no_mismatch(&log, &format!("{pages} pages"));
        }
    }

    /// kwemu's A64 guests (unkernel's test/guest/a64 and kbench, a64-test.mjs's arguments) give
    /// the same output and status on both engines, EXCUSED lines aside.
    #[test]
    fn a64_guests_agree() {
        let _lane = lane_lock();
        let cases: [(&str, &[&str], u8); 12] = [
            ("hello", &["x", "y z"], 42),
            ("inttest", &[], 0),
            ("simdmovetest", &[], 0),
            ("cryptotest", &[], 0),
            ("atomictest", &[], 0),
            ("lsetest", &[], 0),
            ("simdtest", &[], 0),
            ("fptest", &[], 0),
            ("simdfptest", &[], 0),
            ("dottest", &[], 0),
            ("bench", &["200000", "2", "20"], 0),
            ("kbench", &["interp", "2"], 0),
        ];
        let mut outs = Vec::new();
        for engine in [CpuEngine::Kwemu, CpuEngine::Native] {
            let Some(g) = Guests::start(1, engine, |_| {}) else {
                return;
            };
            let each: Vec<String> = cases
                .iter()
                .map(|&(name, args, status)| g.guest(&format!("a64/{name}"), args, 900, status))
                .collect();
            g.end();
            outs.push(each);
        }
        for ((case, k), l) in cases.iter().zip(&outs[0]).zip(&outs[1]) {
            let name = case.0;
            let (kl, ll): (Vec<_>, Vec<_>) = (k.lines().collect(), l.lines().collect());
            assert_eq!(kl.len(), ll.len(), "{name}: kwemu\n{k}\nlane\n{l}");
            for (a, b) in kl.iter().zip(&ll).filter(|(a, b)| a != b) {
                let Some(why) = excused(a, b) else {
                    panic!("{name}: kwemu {a:?}, lane {b:?}");
                };
                eprintln!("{name}: excused: kwemu {a:?}, lane {b:?}: {why}");
            }
        }
    }

    /// A guest runs mrs midr_el1 (EMULATE) hot at X, rewrites X natively to mrs mpidr_el1 with
    /// DC CVAU, DSB, IC IVAU, DSB, ISB and runs X again: it gets MPIDR's value.
    #[test]
    fn an_emulate_after_a_native_rewrite_runs_the_new_instruction() {
        let _lane = lane_lock();
        let Some((out, _)) = on_both("rewrite", &[], 0, &[]) else {
            return;
        };
        assert!(out.contains("all right), after the rewrite 0x80000000, mpidr 0x80000000: the new instruction ran"), "{out}");
    }

    /// With FPCR's trap enables set, each FP exception the CPU traps is an EMULATE, never a
    /// machine end; results and FPSR equal kwemu's, which keeps no trap enables.
    #[test]
    fn fp_trap_enables_are_an_event_not_fatal() {
        let _lane = lane_lock();
        let why = "FPCR keeps the trap enables the CPU implements; kwemu keeps none";
        let Some((out, log)) = on_both("fptrap", &[], 0, &[("fpcr: trap bits", why)]) else {
            return;
        };
        assert!(
            out.contains("divzero    result 0x7ff0000000000000 signal 0"),
            "{out}"
        );
        assert!(out.contains("fptrap: done"), "{out}");
        if out.contains("fpcr: trap bits kept by the CPU") {
            // Five operations raise an enabled exception; a machine that ran only /bin/true is
            // the baseline.
            let Some(base) = Guests::start(1, CpuEngine::Native, |_| {}) else {
                return;
            };
            let base = base.end();
            let (traps, before) = (lane_count(&log, "emulate"), lane_count(&base, "emulate"));
            eprintln!("fptrap: {traps} emulates, /bin/true alone {before}");
            assert!(
                traps >= before + 5,
                "{traps} against {before}:\n{log}\n{base}"
            );
        }
    }

    /// Every op0 = 3 MRS encoding at EL0 (16,384) answers or is SIGILL, never a machine end; the
    /// lane answers all kwemu does, the ID registers with kwemu's values. Prints the table.
    #[test]
    fn every_el0_mrs_encoding_is_an_event_not_fatal() {
        let _lane = lane_lock();
        let mut outs = Vec::new();
        for engine in [CpuEngine::Kwemu, CpuEngine::Native] {
            let Some(g) = Guests::start(1, engine, |_| {}) else {
                return;
            };
            outs.push(g.guest("mrssweep", &[], 900, 0));
            g.end();
        }
        // name -> (ticks, value)
        let answers = |out: &str| -> std::collections::BTreeMap<String, (u64, String)> {
            out.lines()
                .filter_map(|l| {
                    let w: Vec<&str> = l.split(' ').collect();
                    match w.as_slice() {
                        [name, "ticks", t, "value", v] => {
                            Some((name.to_string(), (t.parse().ok()?, v.to_string())))
                        }
                        _ => None,
                    }
                })
                .collect()
        };
        let (kwemu, lane) = (answers(&outs[0]), answers(&outs[1]));
        assert!(outs[1].contains("16384 encodings"), "{}", outs[1]);
        let missing: Vec<_> = kwemu.keys().filter(|k| !lane.contains_key(*k)).collect();
        assert!(
            missing.is_empty(),
            "kwemu answers, the lane raised SIGILL: {missing:?}"
        );
        // Natively a few ticks of 24 MHz for 8 reads, the stub's trap tens, kwemu's hundreds.
        let class = |t: u64| match t {
            0..=4 => "native",
            5..=199 => "stub",
            _ => "kwemu",
        };
        let mut table = std::collections::BTreeMap::<&str, Vec<&str>>::new();
        for (name, (t, v)) in &lane {
            let c = class(*t);
            table.entry(c).or_default().push(name);
            if name.starts_with("s3_0_c0_") {
                assert_eq!(Some(v), kwemu.get(name).map(|x| &x.1), "{name}: {t} ticks");
            }
            if !kwemu.contains_key(name) {
                eprintln!("mrs {name}: {c} on the lane ({v}), SIGILL on kwemu (the CPU has it)");
            }
        }
        let sigill = 16384 - lane.len();
        for (c, names) in &table {
            eprintln!(
                "mrs on the lane: {c}: {} encodings: {}",
                names.len(),
                names.join(" ")
            );
        }
        eprintln!(
            "mrs on the lane: SIGILL: {sigill} encodings; on kwemu {}",
            16384 - kwemu.len()
        );
    }

    mod snapshots;
    mod vdso;
}
