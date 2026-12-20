// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Snapshots, restores and JIT resets on the lane: a save made on the lane restores on kwemu and
//! in Node, theirs on the lane.

use std::path::PathBuf;
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use super::{KERNEL_ON, excused_alone, lane_count, lane_lock};
use crate::console::Exit;
use crate::lanetest::{rows, set_r};
use crate::machine::{self, CpuEngine, Initrd, Options};
use crate::netstack::DEFAULT_MAC;
use crate::restoretest::{LIMIT, Started, null_net, start, var};
use crate::smpsnaptest::{assert_stopped_after_the_snapshot, ended, ready, sh, stop_snapshot};
use crate::snapshot::Snapshot;
use crate::testdir::{SMP_BOOT, TempDir};
use crate::vsock::Vsock;
use wasmkernel_lane::RingMode;

/// Set R's bundle (the kind of file the CLI boots) with base-test's shell on `cpus` CPUs, the
/// CLI's vsock device and `--stats`, on `engine`; with `restore`, its CPU count.
pub(super) fn bundle(
    dir: &TempDir,
    cpus: u32,
    engine: CpuEngine,
    restore: Option<Arc<Snapshot>>,
) -> Option<Options> {
    if !set_r() {
        return None;
    }
    let k = var("UNKERNEL_TEST_KERNEL")?;
    let initrd = k.parent()?.parent()?.join("initramfs/base-test.cpio");
    let smp = if cpus > 1 { SMP_BOOT } else { "" };
    Some(Options {
        kernel: Some(k),
        initrd: Initrd::File(initrd),
        append: Some(format!("console=hvc0 rdinit=/init{smp}")),
        cache_dir: Some(dir.cache()),
        vsock: Some(Vsock::cli()),
        cpus: if restore.is_some() { 0 } else { cpus },
        restore,
        cpu_engine: engine,
        stats: true,
        ..Options::default()
    })
}

/// `opts` started, its shell answering; `what` ran on the engine it asked for: the host's lane
/// line and the kernel's own, or kwemu's.
pub(super) fn shell(opts: Options, cpus: u32, what: &str) -> Started {
    let lane = opts.cpu_engine != CpuEngine::Kwemu;
    let s = start(opts);
    ready(&s);
    let (out, log) = (s.out.text(), s.log.text());
    if lane {
        assert!(log.contains(&machine::lane_on_line(cpus)), "{what}: {log}");
        assert!(out.contains(KERNEL_ON), "{what}: {out}");
    } else {
        assert!(!log.contains("native lane: on"), "{what}: {log}");
        assert!(out.contains("wkcpu: native lane off"), "{what}: {out}");
    }
    s
}

/// `X=kept`, then a stop snapshot, where the machine ends: the snapshot and the machine's log.
fn save_kept(s: &Started) -> (Arc<Snapshot>, String) {
    sh(s, "X=kept", LIMIT);
    let snap =
        s.m.snapshot(stop_snapshot())
            .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
    assert_stopped_after_the_snapshot(&ended(&s.m, LIMIT), &s.log.text());
    (snap, s.log.text())
}

/// `snap` restored on `engine` from `opts`: the shell has `X=kept`.
fn restored(opts: Options, cpus: u32, what: &str) -> Started {
    let s = shell(opts, cpus, what);
    assert_eq!(sh(&s, "echo got-$X", LIMIT).trim(), "got-kept", "{what}");
    s
}

/// Stops `s`: its log with the `--stats` lines.
pub(super) fn end(s: Started) -> String {
    s.m.stop(Exit {
        code: 124,
        reason: "the test is done with it".into(),
    });
    s.log.text()
}

/// The lane ran user code's system calls (its `--stats` line), not kwemu alone.
pub(super) fn assert_lane_ran(log: &str, what: &str) {
    let n = lane_count(log, "syscall");
    eprintln!("{what}: the lane took {n} system calls");
    assert!(n > 0, "{what}: {log}");
}

/// kwtest from the shell: its summary agrees with its rows, and a row fails only as EXCUSED
/// says on the lane, never on kwemu.
fn kwtest_after(s: &Started, lane: bool, what: &str) {
    let cmd = "kwtest > /tmp/kwtest.log 2>&1; cat /tmp/kwtest.log";
    let out = sh(s, cmd, Duration::from_secs(900));
    let rows = rows(&out);
    let failed = rows.iter().filter(|r| !r.ok).count();
    assert!(rows.len() > 5, "{what}: {out}");
    let summary = format!("kwtest: {failed} failure(s)");
    assert!(out.contains(&summary), "{what}: no {summary:?}\n{out}");
    let bad: Vec<_> = rows
        .iter()
        .filter(|r| !r.ok && (!lane || excused_alone(r.text).is_none()))
        .collect();
    assert!(bad.is_empty(), "{what}: {bad:#?}\n{out}");
    for r in rows.iter().filter(|r| !r.ok) {
        let why = excused_alone(r.text).unwrap_or_default();
        eprintln!("{what}: excused: {:?}: {why}", r.text);
    }
    eprintln!("{what}: {summary}");
}

/// A save made on the lane restores on kwemu, and kwemu's save of that machine back on the
/// lane, at 1 and 2 CPUs; kwtest passes after each restore.
#[test]
fn a_lane_snapshot_restores_on_kwemu_and_back() {
    let _lane = lane_lock();
    for cpus in [1, 2] {
        let dir = TempDir::new();
        let Some(opts) = bundle(&dir, cpus, CpuEngine::Native, None) else {
            return;
        };
        let what = format!("{cpus} CPU(s)");
        let (on_lane, log) = save_kept(&shell(opts, cpus, &format!("{what}, saved")));
        assert_lane_ran(&log, &format!("{what}, saved"));
        let kwemu = format!("{what}, restored on kwemu");
        let opts = bundle(&dir, cpus, CpuEngine::Kwemu, Some(on_lane)).unwrap();
        let s = restored(opts, cpus, &kwemu);
        kwtest_after(&s, false, &kwemu);
        let (on_kwemu, _) = save_kept(&s);
        let back = format!("{what}, back on the lane");
        let opts = bundle(&dir, cpus, CpuEngine::Native, Some(on_kwemu)).unwrap();
        let s = restored(opts, cpus, &back);
        kwtest_after(&s, true, &back);
        assert_lane_ran(&end(s), &back);
    }
}

/// A save made with every CPU in ring mode (a ring vCPU waiting on its post) restores on kwemu
/// and on the lane in ring mode, at 1 and 2 CPUs; kwtest passes on the lane after the restore.
#[test]
fn a_snapshot_taken_in_ring_mode_restores_on_both_engines() {
    let _lane = lane_lock();
    for cpus in [1, 2] {
        let dir = TempDir::new();
        let rings = |o: Options| Options {
            lane_rings: RingMode::On,
            ..o
        };
        let Some(opts) = bundle(&dir, cpus, CpuEngine::Native, None) else {
            return;
        };
        let what = format!("{cpus} CPU(s), rings on");
        let (snap, log) = save_kept(&shell(rings(opts), cpus, &format!("{what}, saved")));
        assert_lane_ran(&log, &format!("{what}, saved"));
        assert!(lane_count(&log, "ring events") > 0, "{what}: {log}");
        let kwemu = format!("{what}, restored on kwemu");
        let opts = bundle(&dir, cpus, CpuEngine::Kwemu, Some(snap.clone())).unwrap();
        end(restored(opts, cpus, &kwemu));
        let lane = format!("{what}, restored on the lane");
        let opts = bundle(&dir, cpus, CpuEngine::Native, Some(snap)).unwrap();
        let s = restored(rings(opts), cpus, &lane);
        kwtest_after(&s, true, &lane);
        let log = end(s);
        assert_lane_ran(&log, &lane);
        assert!(lane_count(&log, "ring events") > 0, "{lane}: {log}");
    }
}

/// A 1-CPU machine on the lane runs the bundle's SMP kernel: its save restores from the same
/// file, on auto and on native, as a 2-CPU one does.
#[test]
fn a_restore_takes_the_kernel_the_snapshot_names() {
    let _lane = lane_lock();
    for cpus in [1, 2] {
        for (saved, then) in [
            (CpuEngine::Auto, CpuEngine::Native),
            (CpuEngine::Native, CpuEngine::Auto),
        ] {
            let dir = TempDir::new();
            let Some(opts) = bundle(&dir, cpus, saved, None) else {
                return;
            };
            let what = format!("{cpus} CPU(s), saved on {saved:?}, restored on {then:?}");
            let (snap, _) = save_kept(&shell(opts, cpus, &what));
            let opts = bundle(&dir, cpus, then, Some(snap)).unwrap();
            assert_lane_ran(&end(restored(opts, cpus, &what)), &what);
        }
    }
}

/// Node and the unkernel checkout whose CLI it runs; without them, None and the skip line.
fn node() -> Option<(PathBuf, PathBuf)> {
    let (Some(node), Some(root)) = (
        std::env::var_os("WASMKERNEL_TEST_NODE"),
        std::env::var_os("UNKERNEL_DIR"),
    ) else {
        eprintln!(
            "skipped: set WASMKERNEL_TEST_NODE (a node binary) and UNKERNEL_DIR (an unkernel checkout)"
        );
        return None;
    };
    Some((node.into(), root.into()))
}

/// `text` without carriage returns and ANSI escapes (ESC, `[`, parameters, a letter).
fn plain(text: &str) -> String {
    let mut out = String::new();
    let mut it = text.chars().peekable();
    while let Some(c) = it.next() {
        match c {
            '\u{1b}' if it.peek() == Some(&'[') => {
                it.next();
                while it
                    .next_if(|c| c.is_ascii_digit() || *c == ';' || *c == '?')
                    .is_some()
                {}
                it.next();
            }
            '\r' => {}
            c => out.push(c),
        }
    }
    out
}

/// Node's CLI restores a save made on the lane (files cross between the hosts both ways): at
/// 1 CPU with set R's smp.wasm, the kernel a 1-CPU lane machine runs, at 2 with the bundle.
#[test]
fn node_restores_a_lane_snapshot() {
    let _lane = lane_lock();
    if !set_r() {
        return;
    }
    let Some((node, root)) = node() else {
        return;
    };
    for cpus in [1, 2] {
        let dir = TempDir::new();
        let Some(opts) = bundle(&dir, cpus, CpuEngine::Native, None) else {
            return;
        };
        let what = format!("{cpus} CPU(s)");
        let (snap, log) = save_kept(&shell(opts, cpus, &what));
        assert_lane_ran(&log, &what);
        let file = dir.0.join("lane.kwsnap");
        snap.write_file(&file).unwrap();
        let kernel = match cpus {
            1 => var("UNKERNEL_TEST_SMP_KERNEL").unwrap(),
            _ => var("UNKERNEL_TEST_KERNEL").unwrap(),
        };
        let ran = std::process::Command::new(&node)
            .arg("js/cli.ts")
            .arg("--kernel")
            .arg(&kernel)
            .arg("--restore")
            .arg(&file)
            .args(["--no-net", "--timeout", "60", "--input"])
            .arg("{3}echo got-$X\n{2}poweroff -f\n")
            .env("UNKERNEL_CACHE_DIR", dir.0.join("node"))
            .current_dir(&root)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("node runs");
        let (out, err) = (
            String::from_utf8_lossy(&ran.stdout),
            String::from_utf8_lossy(&ran.stderr),
        );
        let got = plain(&out).lines().filter(|l| *l == "got-kept").count();
        eprintln!("{what}: Node:\n{err}");
        assert_eq!(ran.status.code(), Some(0), "{what}: {out}\n{err}");
        assert!(err.contains("[host] restoring "), "{what}: {err}");
        assert_eq!(got, 1, "{what}: {out}\n{err}");
    }
}

/// Node's saves of set R's SMP kernel at 1 and 2 CPUs (`WASMKERNEL_TEST_LANE_SNAPSHOTS`,
/// `smpN-console.kwsnap`) restore on the lane from the bundle, which takes the kernel they name.
#[test]
fn a_node_snapshot_restores_on_the_lane() {
    let _lane = lane_lock();
    if !set_r() {
        return;
    }
    let Some(saves) = var("WASMKERNEL_TEST_LANE_SNAPSHOTS") else {
        return;
    };
    for cpus in [1, 2] {
        let file = saves.join(format!("smp{cpus}-console.kwsnap"));
        let snap =
            Snapshot::read_file(&file).unwrap_or_else(|e| panic!("{}: {e:?}", file.display()));
        assert_eq!(snap.cpus(), cpus);
        let dir = TempDir::new();
        let Some(opts) = bundle(&dir, cpus, CpuEngine::Native, Some(Arc::new(snap))) else {
            return;
        };
        // Node's CLI gives a machine its network.
        let opts = Options {
            net: Some(null_net(DEFAULT_MAC)),
            ..opts
        };
        let what = format!("Node's save on {cpus} CPU(s)");
        let s = restored(opts, cpus, &what);
        let n = sh(&s, "seq 1 2000 | wc -l", LIMIT);
        assert_eq!(n.trim(), "2000", "{what}");
        assert_lane_ran(&end(s), &what);
    }
}

/// The CPU time of the spinning tasks in `$P`, summed (their utime, in ticks).
fn spun(s: &Started) -> u64 {
    let cmd = "t=0; for p in $P; do t=$((t + $(cut -d' ' -f14 /proc/$p/stat))); done; echo $t";
    let t = sh(s, cmd, LIMIT);
    t.trim()
        .parse()
        .unwrap_or_else(|_| panic!("no CPU time: {t:?}"))
}

/// A save taken while a task per CPU spins in user mode, never making a system call, restores
/// on the lane: the tasks spin on and the shell answers, at 1 and 2 CPUs.
#[test]
fn restore_while_a_task_spins() {
    let _lane = lane_lock();
    for cpus in [1, 2] {
        let dir = TempDir::new();
        let Some(opts) = bundle(&dir, cpus, CpuEngine::Native, None) else {
            return;
        };
        let what = format!("{cpus} CPU(s)");
        let s = shell(opts, cpus, &what);
        let spin = format!(
            "P=; for i in $(seq {cpus}); do (while :; do :; done) & P=\"$P $!\"; done; sleep 1"
        );
        sh(&s, &spin, LIMIT);
        assert!(spun(&s) > 0, "{what}");
        let (snap, _) = save_kept(&s);
        let opts = bundle(&dir, cpus, CpuEngine::Native, Some(snap)).unwrap();
        let s = restored(opts, cpus, &format!("{what}, restored"));
        let before = spun(&s);
        thread::sleep(Duration::from_secs(1));
        let after = spun(&s);
        eprintln!("{what}: the spinners' CPU time {before} then {after} ticks");
        assert!(after > before, "{what}: {before} then {after}");
        let log = end(s);
        assert_lane_ran(&log, &what);
        assert!(lane_count(&log, "preempt") > 0, "{what}: {log}");
    }
}

/// A JIT reset on the lane, with the old memory overwritten before the new one is mapped: the
/// shell and a spinning task run on from the new memory on the lane; at 1 and 2 CPUs.
#[test]
fn a_jit_reset_on_the_lane_keeps_running() {
    let _lane = lane_lock();
    for cpus in [1, 2] {
        let dir = TempDir::new();
        let Some(opts) = bundle(&dir, cpus, CpuEngine::Native, None) else {
            return;
        };
        let what = format!("{cpus} CPU(s)");
        let s = shell(opts, cpus, &what);
        sh(
            &s,
            "X=kept; P=; (while :; do :; done) & P=$!; sleep 1",
            LIMIT,
        );
        let ons = |s: &Started| s.out.text().matches(KERNEL_ON).count();
        assert_eq!(ons(&s), 1, "{what}");
        s.ctl.reset_probe().poison_old_memory = true;
        s.ctl.force_jit_reset();
        let t = Instant::now();
        while !s.log.text().contains("[host] jit reset: the budget of ") {
            assert!(t.elapsed() < LIMIT, "{what}: no reset: {}", s.log.text());
            thread::sleep(Duration::from_millis(10));
        }
        let at_reset = s.ctl.reset_probe().lane_syscalls.take();
        let at_reset = at_reset.unwrap_or_else(|| panic!("{what}: not poisoned"));
        assert_eq!(sh(&s, "echo got-$X", LIMIT).trim(), "got-kept", "{what}");
        assert_eq!(ons(&s), 2, "{what}: the re-probe: {}", s.out.text());
        let before = spun(&s);
        thread::sleep(Duration::from_secs(1));
        let after = spun(&s);
        assert!(after > before, "{what}: {before} then {after}");
        let log = end(s);
        assert!(!log.contains("fatal"), "{what}: {log}");
        let since = lane_count(&log, "syscall") - at_reset;
        eprintln!("{what}: the lane took {since} system calls after the reset");
        // The shell's commands and the reads of /proc take about a thousand.
        assert!(since > 100, "{what}: user code left the lane: {log}");
    }
}
