// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The vDSO on both engines, with the `vdso` guest: its clocks against the system call, its
//! fallback on kwemu, musl, both signal trampolines, a time namespace and an engine change.

use std::path::Path;
use std::sync::Arc;

use super::snapshots::{assert_lane_ran, bundle, end, shell};
use super::{Guests, guest_dir, guests_mount, lane_lock, on_both};
use crate::lanetest::set_r;
use crate::machine::{CpuEngine, Options};
use crate::restoretest::{LIMIT, Started};
use crate::smpsnaptest::{assert_stopped_after_the_snapshot, ended, sh, stop_snapshot};
use crate::snapshot::Snapshot;
use crate::testdir::TempDir;
use crate::vsock::Vsock;

/// Rounds of "syscall <= vDSO <= syscall", each on six clocks.
const ROUNDS: &str = "100000";
/// vDSO calls per clock with the clock system calls refused.
const CALLS: &str = "1000";
/// kwemu's CNTFRQ_EL0: its counter counts instructions, so its vDSO never reads it.
const KWEMU_HZ: &str = "1000000000";

/// The agreement's summary: ROUNDS rounds on `cpus` CPUs, none off by more than a tick.
fn assert_agrees(out: &str, cpus: u32, what: &str) {
    let summary = out
        .lines()
        .find(|l| {
            l.starts_with(&format!(
                "agree: {ROUNDS} rounds of 6 clocks on {cpus} CPUs, "
            ))
        })
        .unwrap_or_else(|| panic!("{what}: no summary: {out}"));
    assert!(
        summary.ends_with(": 0 beyond one tick, 0 errors"),
        "{what}: {out}"
    );
}

/// `count`'s line for `clock`: `n` of CALLS reached the system call.
fn assert_reached(out: &str, clock: &str, n: &str, what: &str) {
    let want = format!("count: {clock}: {n} of {CALLS} reached the system call");
    assert!(out.lines().any(|l| l == want), "{what}: no {want:?}: {out}");
}

/// On the lane, 10^5 rounds of syscall <= vDSO <= syscall within one counter tick on six clocks at
/// 1, 2 and 4 CPUs; no vDSO clock call reaches the system call.
#[test]
fn the_vdso_agrees_with_the_syscall_on_every_clock() {
    let _lane = lane_lock();
    for cpus in [1, 2, 4] {
        let Some(g) = Guests::start(cpus, CpuEngine::Native, |_| {}) else {
            return;
        };
        let what = format!("the lane on {cpus} CPU(s)");
        let out = g.guest("vdso", &["agree", ROUNDS], 900, 0);
        assert_agrees(&out, cpus, &what);
        assert!(!out.contains(&format!("({KWEMU_HZ} Hz)")), "{what}: {out}");
        let counted = g.guest("vdso", &["count", CALLS], 300, 0);
        assert!(
            counted.contains("count: clock mode 1 (the counter)"),
            "{what}: {counted}"
        );
        let none = "count: 0 of 7000 vDSO calls reached the system call, 0 other errors";
        assert!(counted.contains(none), "{what}: {counted}");
        assert_lane_ran(&g.end(), &what);
    }
}

/// On kwemu (lane off, data page mode NONE) every high-resolution vDSO call and gettimeofday
/// reaches the refused system call, the coarse ones do not; the 10^5 rounds agree.
#[test]
fn kwemu_vdso_calls_fall_back() {
    let _lane = lane_lock();
    let Some(g) = Guests::start(1, CpuEngine::Kwemu, |_| {}) else {
        return;
    };
    let what = "kwemu";
    let dmesg = g.run("/bin/dmesg", &[], 60);
    let dmesg = String::from_utf8_lossy(&dmesg.stdout);
    assert!(
        dmesg.contains("wkcpu: native lane off (no host engine)"),
        "{dmesg}"
    );
    let counted = g.guest("vdso", &["count", CALLS], 300, 0);
    assert!(
        counted.contains("count: clock mode 0 (the system call)"),
        "{counted}"
    );
    for clock in [
        "REALTIME",
        "MONOTONIC",
        "BOOTTIME",
        "MONOTONIC_RAW",
        "gettimeofday",
    ] {
        assert_reached(&counted, clock, CALLS, what);
    }
    for clock in ["REALTIME_COARSE", "MONOTONIC_COARSE"] {
        assert_reached(&counted, clock, "0", what);
    }
    let out = g.guest("vdso", &["agree", ROUNDS], 900, 0);
    assert_agrees(&out, 1, what);
    assert!(out.contains(&format!("({KWEMU_HZ} Hz)")), "{out}");
    g.end();
}

/// A static musl program finds the vDSO and its clock_gettime works; with the system call refused
/// it still works on the lane (the vDSO reads the counter) and fails on kwemu.
#[test]
fn musl_finds_the_vdso() {
    let _lane = lane_lock();
    for (engine, failed) in [(CpuEngine::Kwemu, CALLS), (CpuEngine::Native, "0")] {
        let Some(g) = Guests::start(1, engine, |_| {}) else {
            return;
        };
        let out = g.guest("vdso", &["musl", CALLS], 300, 0);
        for want in [
            "musl: AT_SYSINFO_EHDR is the start of [vdso]: yes".to_string(),
            "musl: clock_gettime(CLOCK_MONOTONIC) advanced over usleep(2000): yes".to_string(),
            format!(
                "musl: with the clock system calls refused, {failed} of {CALLS} clock_gettime \
                 calls failed"
            ),
        ] {
            assert!(out.contains(&want), "{engine:?}: no {want:?}: {out}");
        }
        g.end();
    }
}

/// A handler returns through the vDSO's `__kernel_rt_sigreturn`, musl's restorer and `[sigpage]`,
/// each return restoring the frame and the mask, on both engines alike.
#[test]
fn signals_return_through_both_trampolines() {
    let _lane = lane_lock();
    let Some((out, _)) = on_both("vdso", &["signals"], 0, &[]) else {
        return;
    };
    for how in [
        "SA_RESTORER the vDSO's __kernel_rt_sigreturn: returned through __kernel_rt_sigreturn, ",
        "SA_RESTORER musl's: returned through musl's restorer, ",
        "no SA_RESTORER: returned through [sigpage], ",
    ] {
        let ok = out
            .lines()
            .any(|l| l.starts_with(&format!("signals: {how}x0 0x5ee ")) && l.ends_with(": ok"));
        assert!(ok, "{how}: {out}");
    }
    assert!(out.contains("signals: 0 failure(s)"), "{out}");
}

/// In a new time namespace the vDSO and the system call carry the same offsets and agree; the
/// vDSO reads the counter on the lane and falls back on kwemu; the parent keeps no offset.
#[test]
fn a_time_namespace_moves_the_vdso_as_the_syscall() {
    let _lane = lane_lock();
    let n = "10000";
    for (engine, mode, failed, carried) in [
        (CpuEngine::Kwemu, "0 (the system call)", n, "0"),
        (CpuEngine::Native, "1 (the counter)", "0", n),
    ] {
        let Some(g) = Guests::start(1, engine, |_| {}) else {
            return;
        };
        let out = g.guest("vdso", &["timens", n], 300, 0);
        for want in [
            format!(
                "timens: [vvar] page 0 clock mode 2147483647 (a time namespace), page 1 {mode}"
            ),
            format!("timens: {n} rounds of 4 clocks in the namespace: 0 beyond one tick, 0 errors"),
            format!(
                "timens: with the clock system calls refused, {failed} of {n} vDSO MONOTONIC \
                 calls failed, {carried} carried the offset"
            ),
            "timens: 0 bad in the namespace".to_string(),
        ] {
            assert!(out.contains(&want), "{engine:?}: no {want:?}: {out}");
        }
        assert!(
            out.lines()
                .any(|l| l.starts_with("timens: the parent's MONOTONIC moved ")
                    && l.ends_with(": no offset")),
            "{engine:?}: {out}"
        );
        g.end();
    }
}

/// `engine`'s bundle options (as the snapshot tests) with the guests at /mnt/g.
fn with_guests(
    dir: &TempDir,
    host: &Path,
    cpus: u32,
    engine: CpuEngine,
    restore: Option<Arc<Snapshot>>,
) -> Option<Options> {
    let mut o = bundle(dir, cpus, engine, restore)?;
    o.vsock = Some(Vsock {
        mounts: vec![guests_mount(host)],
        ..Vsock::cli()
    });
    Some(o)
}

/// A stop snapshot of `s`, where the machine ends.
fn stop(s: Started) -> Arc<Snapshot> {
    let snap =
        s.m.snapshot(stop_snapshot())
            .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
    assert_stopped_after_the_snapshot(&ended(&s.m, LIMIT), &s.log.text());
    snap
}

/// The restored kernel gave the vDSO this engine's clock: the counter on the lane, the system
/// call on kwemu.
fn assert_engine_clock(s: &Started, lane: bool, what: &str) {
    let out = sh(s, &format!("/tmp/vdso count {CALLS}"), LIMIT);
    let (mode, reached) = if lane {
        ("1 (the counter)", 0)
    } else {
        ("0 (the system call)", 5000)
    };
    assert!(
        out.contains(&format!("count: clock mode {mode}")),
        "{what}: {out}"
    );
    let want = format!("count: {reached} of 7000 vDSO calls reached the system call");
    assert!(out.contains(&want), "{what}: {out}");
}

/// A loop of clock reads on every CPU never steps back while stop snapshots move it from the lane
/// to kwemu and back, each restore giving the vDSO its engine's clock; at 1 and 2 CPUs.
#[test]
fn time_goes_forward_across_an_engine_change() {
    let _lane = lane_lock();
    if !set_r() {
        return;
    }
    let Some(host) = guest_dir() else {
        return;
    };
    for cpus in [1, 2] {
        let dir = TempDir::new();
        let Some(opts) = with_guests(&dir, &host, cpus, CpuEngine::Native, None) else {
            return;
        };
        let what = format!("{cpus} CPU(s)");
        let s = shell(opts, cpus, &format!("{what}, on the lane"));
        // From /tmp, the loop needs no mount after a restore.
        let start = "cp /mnt/g/vdso /tmp/vdso; nice -n 19 /tmp/vdso loop /tmp/stop > /tmp/loop.log \
                     2>&1 & P=$!; while ! grep -q running /tmp/loop.log; do sleep 1; done; sleep 1";
        sh(&s, start, LIMIT);
        let kwemu = format!("{what}, restored on kwemu");
        let opts = with_guests(&dir, &host, cpus, CpuEngine::Kwemu, Some(stop(s))).unwrap();
        let s = shell(opts, cpus, &kwemu);
        assert_engine_clock(&s, false, &kwemu);
        let alive = sh(&s, "sleep 2; kill -0 $P && echo alive", LIMIT);
        assert_eq!(alive.trim(), "alive", "{kwemu}");
        let back = format!("{what}, back on the lane");
        let opts = with_guests(&dir, &host, cpus, CpuEngine::Native, Some(stop(s))).unwrap();
        let s = shell(opts, cpus, &back);
        assert_engine_clock(&s, true, &back);
        let done = "sleep 2; touch /tmp/stop; wait $P; echo status=$?; cat /tmp/loop.log";
        let out = sh(&s, done, LIMIT);
        eprintln!("{what}:\n{out}");
        assert!(out.contains("status=0"), "{what}: {out}");
        assert!(
            out.contains("loop: 0 steps back, 0 reads behind the latest of any CPU"),
            "{what}: {out}"
        );
        let cpu_lines: Vec<_> = out
            .lines()
            .filter(|l| l.starts_with("loop: CPU "))
            .collect();
        assert_eq!(cpu_lines.len(), cpus as usize, "{what}: {out}");
        for l in cpu_lines {
            let hz: Vec<_> = l
                .split("counter Hz ")
                .nth(1)
                .unwrap_or_default()
                .split(' ')
                .collect();
            let engines = hz.len() == 3 && hz[1] == KWEMU_HZ && hz[0] == hz[2] && hz[0] != KWEMU_HZ;
            assert!(engines, "{what}: lane, kwemu, lane: {l}");
        }
        assert_lane_ran(&end(s), &back);
    }
}
