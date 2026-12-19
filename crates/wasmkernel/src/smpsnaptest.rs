// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Snapshots of a machine of many CPUs: saved while the other CPUs are held, restored with the
//! snapshot's count, the other CPUs started only to resume (`kw_secondary_resume`).

use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use crate::api::{Command, Machine};
use crate::console::{Control, Exit};
use crate::machine::tests::{Sink, kernel_options, lookup, run, smp_kernel, wat};
use crate::machine::{Initrd, Options};
use crate::netstack::DEFAULT_MAC;
use crate::restoretest::{LIMIT, Started, null_net, own_snapshot, real, start, type_until, var};
use crate::snapshot::{Snapshot, SnapshotOptions};
use crate::testdir::{SMP_BOOT, TempDir};
use crate::vsock::Vsock;

const STACK_DROP: &str = r#"(import "unkernel" "wasm_stack_drop" (func $drop (param i64)))"#;
const POINT: &str = r#"(import "unkernel" "wasm_snapshot_point" (func $point (param i32 i64 i64 i64) (result i32)))"#;
const ENTRY: &str = r#"(func (export "kw_secondary_entry")"#;
/// `kw_resume`'s last call: without it, `kw_resume` returns.
const RESUMED_EXIT: &str = "(call $exit (i32.const 0)) (; resumed ;)";
/// `kw_secondary_resume`'s body.
const SECONDARY_RESUME: &str = "(call $secondary (local.get $idle) (i32.const 2))";

/// `_start`'s part in `snap_kernel`: every other CPU started and running, then the save loop.
const SAVE: &str = "(call $start_all) (call $wait_all) (call $run)";

/// Item 5's `smp_kernel` with what a snapshot needs: `linux_banner` "test-smp", the snapshot
/// point, `kw_resume` and `kw_secondary_resume`. `_start` runs `cpu0` after the init flag.
/// `$run` yields; at bit 8 it clears bits 8 and 11, stores the point's answer at 0x1B00 and runs
/// `after_point`. CPU N gets the idle argument 4320 + N; at either entry it marks 0x1A00 + 4 N
/// (1 entry, 2 resume), keeps its idle at 0x1A40 + 8 N, raises bit 16 + N in CPU 0's word and
/// waits on its own word. `kw_resume` starts the CPUs again, waits for them, prints
/// "cpuN=entry|resume idle=I" for each and "count=C", and exits 0.
pub(crate) fn snap_kernel(cpu0: &str, after_point: &str) -> String {
    let extra = format!(
        r#"
        (global (export "linux_banner") i32 (i32.const 0x1D00))
        (data (i32.const 0x1C00) "cpu=entry=resume idle=count=\0a")
        (data (i32.const 0x1D00) "test-smp\0a\00")
        (func $start_all (local $i i32)
          (local.set $i (i32.const 1))
          (block $d
            (loop $l
              (br_if $d (i32.ge_u (local.get $i) (call $count)))
              (if (i32.ne (call $start (local.get $i)
                    (i64.add (i64.const 4320) (i64.extend_i32_u (local.get $i)))) (i32.const 0))
                (then (call $exit (i32.const 10))))
              (local.set $i (i32.add (local.get $i) (i32.const 1)))
              (br $l))))
        ;; Until every other CPU's bit is up in CPU 0's word; a stop IPI goes to a stop point;
        ;; 10 s without them is exit 4.
        (func $wait_all (local $want i32) (local $i i32) (local $n i32)
          (local.set $i (i32.const 1))
          (block $d
            (loop $l
              (br_if $d (i32.ge_u (local.get $i) (call $count)))
              (local.set $want (i32.or (local.get $want)
                (i32.shl (i32.const 1) (i32.add (i32.const 16) (local.get $i)))))
              (local.set $i (i32.add (local.get $i) (i32.const 1)))
              (br $l)))
          (block $up
            (loop $wait
              (br_if $up (i32.eq (i32.and (i32.atomic.load (i32.const 1024)) (local.get $want))
                (local.get $want)))
              (if (i32.and (i32.atomic.load (i32.const 1024)) (i32.const 0x4000000))
                (then (drop (call $yield))))
              (drop (memory.atomic.wait32 (i32.const 1024) (i32.atomic.load (i32.const 1024))
                (i64.const 10000000)))
              (local.set $n (i32.add (local.get $n) (i32.const 1)))
              (br_if $wait (i32.lt_u (local.get $n) (i32.const 1000)))
              (call $exit (i32.const 4)))))
        (func $run
          (loop $run
            (drop (call $yield))
            (if (i32.and (i32.atomic.load (i32.const 1024)) (i32.const 256))
              (then
                (drop (i32.atomic.rmw.and (i32.const 1024) (i32.const -2305)))
                (i32.store (i32.const 0x1B00)
                  (call $point (i32.const 0) (i64.const 0) (i64.const 0) (i64.const 0)))
                {after_point}))
            (br $run)))
        (func $secondary (param $idle i64) (param $mark i32) (local $n i32) (local $w i32)
          (local.set $n (i32.wrap_i64 (i64.sub (local.get $idle) (i64.const 4320))))
          (local.set $w (i32.add (i32.const 1024) (i32.shl (local.get $n) (i32.const 6))))
          (i32.store (i32.add (i32.const 0x1A00) (i32.shl (local.get $n) (i32.const 2)))
            (local.get $mark))
          (i64.store (i32.add (i32.const 0x1A40) (i32.shl (local.get $n) (i32.const 3)))
            (local.get $idle))
          (call $raise0 (i32.shl (i32.const 1) (i32.add (i32.const 16) (local.get $n))))
          (loop $idle
            (drop (memory.atomic.wait32 (local.get $w) (i32.const 0) (i64.const -1)))
            (drop (call $yield))
            (br $idle)))
        (func (export "kw_secondary_resume") (param $idle i64) {SECONDARY_RESUME})
        (func (export "kw_resume") (local $i i32)
          (memory.fill (i32.const 0x1A00) (i32.const 0) (i32.const 0x60))
          (call $start_all)
          (call $wait_all)
          (local.set $i (i32.const 1))
          (block $d
            (loop $l
              (br_if $d (i32.ge_u (local.get $i) (call $count)))
              (call $print (i32.const 512) (i32.const 0x1C00) (i32.const 3))
              (call $num (i32.const 600) (i64.extend_i32_u (local.get $i)))
              (if (i32.eq (i32.load (i32.add (i32.const 0x1A00) (i32.shl (local.get $i) (i32.const 2))))
                    (i32.const 2))
                (then (call $print (i32.const 512) (i32.const 0x1C09) (i32.const 7)))
                (else (call $print (i32.const 512) (i32.const 0x1C03) (i32.const 6))))
              (call $print (i32.const 512) (i32.const 0x1C10) (i32.const 6))
              (call $num (i32.const 600)
                (i64.load (i32.add (i32.const 0x1A40) (i32.shl (local.get $i) (i32.const 3)))))
              (call $print (i32.const 512) (i32.const 0x1C1C) (i32.const 1))
              (local.set $i (i32.add (local.get $i) (i32.const 1)))
              (br $l)))
          (call $print (i32.const 512) (i32.const 0x1C16) (i32.const 6))
          (call $num (i32.const 600) (i64.extend_i32_u (call $count)))
          (call $print (i32.const 512) (i32.const 0x1C1C) (i32.const 1))
          {RESUMED_EXIT})
        {ENTRY}"#
    );
    smp_kernel(cpu0, "(call $secondary (local.get $idle) (i32.const 1))")
        .replace(STACK_DROP, &format!("{STACK_DROP}\n{POINT}"))
        .replace(ENTRY, &extra)
}

struct Ran {
    exit: Exit,
    out: String,
    log: String,
    cpus: u32,
}

impl std::fmt::Debug for Ran {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (e, o, l) = (&self.exit, &self.out, &self.log);
        write!(f, "{e:?} cpus {} out {o:?} log {l:?}", self.cpus)
    }
}

pub(crate) fn stop_snapshot() -> SnapshotOptions {
    SnapshotOptions {
        stop: true,
        ..SnapshotOptions::default()
    }
}

/// The machine's exit within `limit`, else it is stopped with 124; returned once the end's
/// lines (`--stats`, the channel's) are in the log.
pub(crate) fn ended(m: &Machine, limit: Duration) -> Exit {
    match m.wait_timeout(limit) {
        Some(_) => m.join(),
        None => m.stop(Exit {
            code: 124,
            reason: "the test gave up".into(),
        }),
    }
}

pub(crate) fn assert_stopped_after_the_snapshot(exit: &Exit, log: &str) {
    let got = (exit.code, exit.reason.as_str());
    assert_eq!(got, (0, "stopped after a snapshot"), "{log}");
    assert!(!log.contains("did not stop"), "{log}");
}

/// A stop snapshot of `wasm` on `cpus` CPUs, once every other CPU runs.
fn save(wasm: &[u8], cpus: u32) -> Arc<Snapshot> {
    let dir = TempDir::new();
    let opts = Options {
        cpus,
        ..kernel_options(&dir, wasm)
    };
    let (out, log) = (Sink::default(), Sink::default());
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let m = Machine::start_in(opts.clone(), lookup(&opts), Control::new(), o, g)
        .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
    let snap = m
        .snapshot(stop_snapshot())
        .unwrap_or_else(|e| panic!("{e:?} {}", log.text()));
    assert_stopped_after_the_snapshot(&ended(&m, LIMIT), &log.text());
    assert_eq!(snap.cpus(), cpus);
    snap
}

/// Restores `snap` into `wasm` with `cpus` asked (0: not given).
fn restore(wasm: &[u8], snap: Arc<Snapshot>, cpus: u32) -> Ran {
    let dir = TempDir::new();
    let opts = Options {
        cpus,
        restore: Some(snap),
        ..kernel_options(&dir, wasm)
    };
    let (out, log) = (Sink::default(), Sink::default());
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let (exit, cpus) = match Machine::start_in(opts.clone(), lookup(&opts), Control::new(), o, g) {
        Ok(m) => (ended(&m, LIMIT), m.cpus()),
        Err(e) => (e.exit, 0),
    };
    Ran {
        exit,
        out: out.text(),
        log: log.text(),
        cpus,
    }
}

/// What `kw_resume` prints when CPUs 1 to `cpus` - 1 resumed.
fn resumed(cpus: u32) -> String {
    let lines: String = (1..cpus)
        .map(|n| format!("cpu{n}=resume idle={}\n", 4320 + n))
        .collect();
    format!("{lines}count={cpus}\n")
}

#[test]
fn a_resuming_smp_starts_cpus_at_kw_secondary_resume() {
    let k = wat(&snap_kernel(SAVE, ""));
    let snap = save(&k, 2);
    let r = restore(&k, snap.clone(), 2);
    assert_eq!(
        (r.exit.code, r.out.as_str()),
        (0, resumed(2).as_str()),
        "{r:?}"
    );
    assert!(!r.log.contains("did not stop"), "{r:?}");
    // A kernel without the resume entry: Node's fatal on that CPU.
    let k = snap_kernel(SAVE, "").replace(r#"(export "kw_secondary_resume")"#, "");
    let r = restore(&wat(&k), snap, 2);
    let why = "CPU 1: this kernel has no kw_secondary_resume export";
    assert_eq!((r.exit.code, r.exit.reason.as_str()), (255, why), "{r:?}");
    assert!(r.log.contains(&format!("[host] fatal: {why}\n")), "{r:?}");
}

#[test]
fn a_restore_with_cpus_0_takes_the_snapshots_count() {
    let k = wat(&snap_kernel(SAVE, ""));
    for cpus in [1, 2, 4] {
        let snap = save(&k, cpus);
        let r = restore(&k, snap.clone(), 0);
        assert_eq!(
            (r.exit.code, r.cpus, r.out.as_str()),
            (0, cpus, resumed(cpus).as_str()),
            "{cpus} CPUs: {r:?}"
        );
        assert!(!r.log.contains("did not stop"), "{cpus} CPUs: {r:?}");
    }
}

#[test]
fn a_returning_entry_gives_nodes_text() {
    let snap = save(&wat(&snap_kernel(SAVE, "")), 2);
    let k = snap_kernel(SAVE, "").replace(RESUMED_EXIT, "");
    let r = restore(&wat(&k), snap.clone(), 0);
    assert_eq!(
        (r.exit.code, r.exit.reason.as_str()),
        (255, "kw_resume returned"),
        "{r:?}"
    );
    assert!(
        r.log.contains("[host] fatal: kw_resume returned\n"),
        "{r:?}"
    );
    let k = snap_kernel(SAVE, "").replace(SECONDARY_RESUME, "");
    let r = restore(&wat(&k), snap, 0);
    let why = "CPU 1: kw_secondary_resume returned";
    assert_eq!((r.exit.code, r.exit.reason.as_str()), (254, why), "{r:?}");
    assert!(
        r.log.contains(&format!("[host] wasm trap: {why}\n")),
        "{r:?}"
    );
    // A task that returns from ret_from_fork: `_start` switches to a new task 2.
    let fork = wat(r#"(module
      (import "env" "memory" (memory 1 65536))
      (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
      (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
      (table (export "__indirect_function_table") 1 funcref)
      (global (export "wasm_host_irqs") i32 (i32.const 1024))
      (global (export "_end") i32 (i32.const 4096))
      (func (export "ret_from_fork") (param i64 i64))
      (func (export "_start")
        (drop (call $switch (i64.const 1) (i64.const 2) (i32.const 1) (i32.const 0)))
        (call $exit (i32.const 3))))"#);
    let dir = TempDir::new();
    let log = Sink::default();
    let opts = kernel_options(&dir, &fork);
    let exit = run(
        &opts,
        Control::new(),
        Box::new(Sink::default()),
        Box::new(log.clone()),
    );
    let why = "task returned from ret_from_fork";
    assert_eq!(
        (exit.code, exit.reason.as_str()),
        (255, why),
        "{}",
        log.text()
    );
}

// Real kernels.

/// Distinct marks for the shell's answers.
static MARK: AtomicU32 = AtomicU32::new(1);

/// `UNKERNEL_TEST_SMP_KERNEL` on `cpus` CPUs (0: not given) with base-test's shell
/// (`rdinit=/init`) and the CLI's vsock device, restoring `restore` when given.
fn smp_options(dir: &TempDir, cpus: u32, restore: Option<Arc<Snapshot>>) -> Option<Options> {
    smp_options_with(dir, cpus, restore, SMP_BOOT)
}

/// `smp_options` with `extra` appended to the command line.
fn smp_options_with(
    dir: &TempDir,
    cpus: u32,
    restore: Option<Arc<Snapshot>>,
    extra: &str,
) -> Option<Options> {
    let (k, smp) = (
        var("UNKERNEL_TEST_KERNEL")?,
        var("UNKERNEL_TEST_SMP_KERNEL")?,
    );
    let initrd = k
        .parent()?
        .parent()?
        .join("initramfs")
        .join("base-test.cpio");
    Some(Options {
        kernel: Some(smp),
        initrd: Initrd::File(initrd),
        append: Some(format!("console=hvc0 rdinit=/init{extra}")),
        cache_dir: Some(dir.cache()),
        vsock: Some(Vsock::cli()),
        cpus,
        restore,
        ..Options::default()
    })
}

/// Waits for the shell (typing a line until it answers).
pub(crate) fn ready(s: &Started) {
    type_until(&s.ctl, &s.out, "echo ready-$((6*7))\n", "ready-42", LIMIT);
}

/// Types `cmd` once and returns its output, between marks that the typed line's echo lacks.
pub(crate) fn sh(s: &Started, cmd: &str, limit: Duration) -> String {
    let n = MARK.fetch_add(1, Ordering::Relaxed);
    let (open, close) = (format!("Q{}Q", n + n), format!("Z{}Z", n * 7));
    s.ctl
        .push_input(format!("echo Q$(({n}+{n}))Q; {cmd}; echo Z$(({n}*7))Z\n").as_bytes());
    let t = Instant::now();
    loop {
        let text = s.out.text();
        if let Some((_, after)) = text.split_once(&format!("{open}\r\n"))
            && let Some((v, _)) = after.split_once(&close)
        {
            return v.replace('\r', "");
        }
        assert!(
            t.elapsed() < limit,
            "no {close:?} after {limit:?}: {text:?}"
        );
        thread::sleep(Duration::from_millis(100));
    }
}

/// cgroup2 cpusets `/mnt/cN`, one for each CPU: the base busybox has no taskset.
fn cpusets(s: &Started, cpus: u32) {
    let each = format!(
        "for c in $(seq 0 {}); do mkdir -p /mnt/c$c; echo $c > /mnt/c$c/cpuset.cpus; done",
        cpus - 1
    );
    let mount = "mount -t cgroup2 none /mnt; echo +cpuset > /mnt/cgroup.subtree_control";
    sh(s, &format!("{mount}; {each}"), LIMIT);
}

/// The CPUs the tasks whose command line has `pattern` last ran on (field 39), after they have
/// spread to `want` of them.
fn spread(s: &Started, pattern: &str, want: usize) -> Vec<u32> {
    let cmd = format!(
        "for p in $(pgrep -f '{pattern}'); do cut -d' ' -f39 /proc/$p/stat; done | sort -un | tr '\\n' ' '"
    );
    let t = Instant::now();
    loop {
        let seen: Vec<u32> = sh(s, &cmd, LIMIT)
            .split_whitespace()
            .filter_map(|v| v.parse().ok())
            .collect();
        if seen.len() >= want || t.elapsed() > Duration::from_secs(60) {
            return seen;
        }
        thread::sleep(Duration::from_millis(500));
    }
}

const BUSY: &str = "while :; do :; done";

#[test]
fn a_stop_snapshot_at_2_and_4_cpus_ends_every_cpu_and_keeps_nothing_after_the_copy() {
    for cpus in [2, 4] {
        let dir = TempDir::new();
        let Some(opts) = smp_options(&dir, cpus, None) else {
            return;
        };
        let s = start(opts);
        assert_eq!(s.m.cpus(), cpus);
        ready(&s);
        cpusets(&s, cpus);
        let loops = format!(
            r#"for c in $(seq 0 {}); do sh -c "echo \$\$ > /mnt/c$c/cgroup.procs; {BUSY}" & done; sleep 0.5"#,
            cpus - 1
        );
        sh(&s, &loops, LIMIT);
        let all: Vec<u32> = (0..cpus).collect();
        assert_eq!(spread(&s, BUSY, cpus as usize), all, "{cpus} CPUs");
        let snap =
            s.m.snapshot(stop_snapshot())
                .unwrap_or_else(|e| panic!("{cpus} CPUs: {e:?} {}", s.log.text()));
        let at_return = s.out.text();
        assert_eq!(snap.cpus(), cpus);
        let exit = ended(&s.m, LIMIT);
        assert_stopped_after_the_snapshot(&exit, &s.log.text());
        assert_eq!(
            s.out.text(),
            at_return,
            "{cpus} CPUs: console output after the copy"
        );
        eprintln!(
            "{cpus} CPUs: saved {} of {} bytes, log {:?}",
            snap.encoded_len(),
            snap.memory_bytes(),
            s.log.text()
        );
    }
}

/// The counters of `/tmp/c0` and `/tmp/c1`, once both exist.
fn counters(s: &Started) -> Vec<u64> {
    let t = Instant::now();
    loop {
        let v: Vec<u64> = sh(s, "cat /tmp/c0 /tmp/c1 2>/dev/null", LIMIT)
            .split_whitespace()
            .filter_map(|v| v.parse().ok())
            .collect();
        if v.len() == 2 {
            return v;
        }
        assert!(t.elapsed() < LIMIT, "the counters: {:?}", s.out.text());
        thread::sleep(Duration::from_millis(500));
    }
}

/// Every counter grows, read again every 500 ms for up to 10 s.
fn advancing(s: &Started, label: &str) {
    let a = counters(s);
    let mut b = a.clone();
    for _ in 0..20 {
        thread::sleep(Duration::from_millis(500));
        b = counters(s);
        if a.iter().zip(&b).all(|(a, b)| b > a) {
            eprintln!("{label}: {a:?} -> {b:?}");
            return;
        }
    }
    panic!("{label}: {a:?} -> {b:?}");
}

/// Whether `n` is Node's `\d+`.
fn digits(n: &str) -> bool {
    !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())
}

/// A `FAIL` line of `kwtest smp` that Node's `smpOk` accepts: a placement miss with nothing
/// failed, wrong or abnormal in it.
fn placement_miss(line: &str, cpus: usize) -> bool {
    let spread = format!(
        "FAIL move: spread: {} threads started on CPU 0 ran on CPUs ",
        2 * cpus
    );
    if let Some(rest) = line.strip_prefix(&spread) {
        let Some((mask, rest)) = rest.split_once(", ") else {
            return false;
        };
        let mask = mask.strip_prefix("0x").unwrap_or(mask);
        let Some((per_cpu, rest)) = rest.split_once(" per CPU after 1.2 s, ") else {
            return false;
        };
        let Some((changes, rounds)) = rest
            .strip_suffix(" fphot rounds (0 bad)")
            .and_then(|r| r.split_once(" CPU changes in "))
        else {
            return false;
        };
        return !mask.is_empty()
            && mask
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            && !per_cpu.is_empty()
            && per_cpu.bytes().all(|b| b.is_ascii_digit() || b == b'/')
            && digits(changes)
            && digits(rounds);
    }
    if let Some(rest) =
        line.strip_prefix("FAIL move: a thread woken in read() on a CPU a busy thread keeps: ")
    {
        return rest
            .match_indices(" away, 0 bad, err 0)")
            .any(|(i, _)| rest[..i].rsplit_once('(').is_some_and(|(_, n)| digits(n)));
    }
    if let Some(rest) = line.strip_prefix("FAIL move: exec beside a busy thread on CPU 0: ") {
        let Some(rest) = rest.strip_suffix("; err 0, abnormal 0, bad 0)") else {
            return false;
        };
        let Some((moved, rest)) = rest.split_once(" of ") else {
            return false;
        };
        let Some((total, cpus)) = rest.split_once(" new images started on another CPU (") else {
            return false;
        };
        return digits(moved)
            && digits(total)
            && !cpus.is_empty()
            && cpus.bytes().all(|b| b.is_ascii_digit() || b == b'+');
    }
    let Some(rest) = line.strip_prefix("FAIL smp: ") else {
        return false;
    };
    let Some((_, nums)) = rest.rsplit_once(" atomic add ") else {
        return false;
    };
    let Some((got, want)) = nums.strip_suffix(')').and_then(|n| n.split_once(" (want ")) else {
        return false;
    };
    let got: Vec<&str> = got.split(", ").collect();
    let want: Vec<&str> = want.split(", ").collect();
    got.len() == 3
        && want.len() == 3
        && got[0] == want[0]
        && got[1].strip_prefix("cas ") == Some(want[1])
        && got[2].strip_prefix("mutex ") == Some(want[2])
        && want.iter().all(|n| digits(n))
}

/// Node's check of `kwtest smp` after a restore: the summary line is there, and every `FAIL`
/// line is a placement miss.
fn restored_smp_ok(out: &str, cpus: usize) -> bool {
    let summary = out.match_indices("kwtest: ").any(|(i, m)| {
        out[i + m.len()..]
            .split_once(" failure(s)")
            .is_some_and(|(n, _)| digits(n))
    });
    summary
        && out
            .lines()
            .filter(|l| l.starts_with("FAIL"))
            .all(|l| placement_miss(l, cpus))
}

#[test]
fn placement_misses_are_nodes() {
    let spread = "FAIL move: spread: 4 threads started on CPU 0 ran on CPUs 0x1, 1/0 per CPU after 1.2 s, 0 CPU changes in 1 fphot rounds (0 bad)";
    assert!(placement_miss(spread, 2));
    assert!(!placement_miss(spread, 3));
    assert!(!placement_miss(&spread.replace("(0 bad)", "(1 bad)"), 2));
    assert!(!placement_miss(
        &spread.replace("(0 bad)", "(5 bad) (0 bad)"),
        2
    ));
    assert!(!placement_miss(&spread.replace("1.2 s", "1.3 s"), 2));
    let woken = "FAIL move: a thread woken in read() on a CPU a busy thread keeps: 3 of 4 (2 away, 0 bad, err 0)";
    assert!(placement_miss(woken, 2));
    assert!(!placement_miss(&woken.replace("(2 away", "(x away"), 2));
    assert!(!placement_miss(&woken.replace("0 bad", "1 bad"), 2));
    let exec = "FAIL move: exec beside a busy thread on CPU 0: 1 of 4 new images started on another CPU (1+0; err 0, abnormal 0, bad 0)";
    assert!(placement_miss(exec, 2));
    assert!(!placement_miss(
        &exec.replace("abnormal 0", "abnormal 1"),
        2
    ));
    assert!(!placement_miss(&exec.replace("1 of 4", "x of 4"), 2));
    assert!(placement_miss(
        "FAIL smp: x atomic add 5, cas 6, mutex 7 (want 5, 6, 7)",
        2
    ));
    assert!(!placement_miss(
        "FAIL smp: x atomic add 5, cas 6, mutex 7 (want 5, 6, 8)",
        2
    ));
    assert!(!placement_miss(
        "FAIL smp: x atomic add x, cas x, mutex x (want x, x, x)",
        2
    ));
    assert!(!placement_miss(
        "FAIL move: sched_setaffinity on a busy thread: 5/6 moved, call took <= 0 ms, move <= 2192 ms",
        2
    ));
}

#[test]
fn restored_smp_ok_is_nodes() {
    let miss = "FAIL move: spread: 4 threads started on CPU 0 ran on CPUs 0x1, 1/0 per CPU after 1.2 s, 0 CPU changes in 1 fphot rounds (0 bad)";
    let affinity = "FAIL move: sched_setaffinity on a busy thread: 5/6 moved, call took <= 0 ms, move <= 2192 ms";
    assert!(!restored_smp_ok("sh: kwtest: not found", 2));
    assert!(restored_smp_ok("kwtest: 0 failure(s)", 2));
    assert!(restored_smp_ok(&format!("{miss}\nkwtest: 1 failure(s)"), 2));
    assert!(!restored_smp_ok(
        &format!("{affinity}\nkwtest: 1 failure(s)"),
        2
    ));
    assert!(!restored_smp_ok(&format!("{miss}\n"), 2));
}

const COUNTER: &str = "n % 50";

#[test]
fn smp_busy_on_every_cpu_saved_repeatedly_and_restored() {
    let dir = TempDir::new();
    let Some(opts) = smp_options(&dir, 2, None) else {
        return;
    };
    let s = start(opts);
    assert_eq!(s.m.cpus(), 2);
    ready(&s);
    cpusets(&s, 2);
    // A counter per CPU, replaced by a rename: a read takes a byte at a time.
    let count = r#"n=0; while :; do n=\$((n+1)); [ \$((n % 50)) = 0 ] && echo \$n > /tmp/c$c.t && mv /tmp/c$c.t /tmp/c$c; done"#;
    let loops = format!(
        r#"for c in 0 1; do sh -c "echo \$\$ > /mnt/c$c/cgroup.procs; {count}" & done; sleep 0.5"#
    );
    sh(&s, &loops, LIMIT);
    assert_eq!(spread(&s, COUNTER, 2), [0, 1]);
    advancing(&s, "before");
    for i in 1..=3 {
        let snap =
            s.m.snapshot(SnapshotOptions::default())
                .unwrap_or_else(|e| panic!("snapshot {i}: {e:?} {}", s.log.text()));
        assert_eq!(snap.cpus(), 2);
        advancing(&s, &format!("after snapshot {i}"));
    }
    let snap =
        s.m.snapshot(stop_snapshot())
            .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
    assert_stopped_after_the_snapshot(&ended(&s.m, LIMIT), &s.log.text());
    // Through a file, as Node's decode of its encoding.
    let file = dir.0.join("smp2.kwsnap");
    snap.write_file(&file).unwrap();
    let snap = Arc::new(Snapshot::read_file(&file).unwrap());
    assert_eq!(snap.cpus(), 2);

    let dir = TempDir::new();
    let r = start(smp_options(&dir, 0, Some(snap)).unwrap());
    assert_eq!(r.m.cpus(), 2);
    advancing(&r, "restored");
    assert_eq!(sh(&r, "nproc", LIMIT).trim(), "2");
    assert_eq!(spread(&r, COUNTER, 2), [0, 1]);
    // kwtest's SMP checks need idle CPUs: the counters end.
    sh(&r, &format!("pkill -f '{COUNTER}'; sleep 0.5"), LIMIT);
    let cmd = "kwtest smp > /tmp/smp.log 2>&1; echo ok=$(grep -c '^ok' /tmp/smp.log); grep -v '^ok' /tmp/smp.log";
    let smp = sh(&r, cmd, Duration::from_secs(600));
    eprintln!("kwtest smp after the restore:\n{smp}");
    assert!(restored_smp_ok(&smp, 2), "{smp}");
    r.m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
}

/// A stop snapshot of the SMP kernel on 2 CPUs with `X=kept` and a background loop; also written
/// to `UNKERNEL_TEST_SMP_SNAPSHOT_OUT` when that is set (for Node).
fn smp_snapshot() -> Option<&'static Arc<Snapshot>> {
    static SMP: OnceLock<Option<Arc<Snapshot>>> = OnceLock::new();
    SMP.get_or_init(|| {
        let dir = TempDir::new();
        let s = start(smp_options(&dir, 2, None)?);
        ready(&s);
        sh(&s, "X=kept; (while :; do sleep 1; done) & sleep 0.5", LIMIT);
        let snap =
            s.m.snapshot(stop_snapshot())
                .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
        assert_stopped_after_the_snapshot(&ended(&s.m, LIMIT), &s.log.text());
        if let Some(out) = std::env::var_os("UNKERNEL_TEST_SMP_SNAPSHOT_OUT") {
            snap.write_file(&PathBuf::from(out)).unwrap();
        }
        Some(snap)
    })
    .as_ref()
}

/// The exit-1 reason and the log of a restore with `opts`.
fn refused(opts: &Options) -> (String, String) {
    let log = Sink::default();
    let exit = run(
        opts,
        Control::new(),
        Box::new(Sink::default()),
        Box::new(log.clone()),
    );
    assert_eq!(exit.code, 1, "{exit:?} {}", log.text());
    (exit.reason, log.text())
}

#[test]
fn the_cpu_count_refusals_follow_node() {
    let (Some(up), Some(smp)) = (var("UNKERNEL_TEST_KERNEL"), var("UNKERNEL_TEST_SMP_KERNEL"))
    else {
        return;
    };
    let (Some(own), Some(two)) = (own_snapshot(), smp_snapshot()) else {
        return;
    };
    let dir = TempDir::new();
    let one = || real(&up, &dir, Some(own.snap.clone()));
    let (why, _) = refused(&Options { cpus: 2, ..one() });
    assert_eq!(why, "snapshot: the snapshot has 1 CPU, this machine has 2");
    let (why, _) = refused(&Options {
        kernel: Some(smp.clone()),
        ..one()
    });
    let want = format!(
        r#"snapshot: saved by another kernel build ("{}", this one is "{}")"#,
        own.snap.fingerprint, two.fingerprint
    );
    assert_eq!(why, want);
    let (why, _) = refused(&Options {
        cpus: 4,
        ..real(&smp, &dir, Some(two.clone()))
    });
    assert_eq!(why, "snapshot: the snapshot has 2 CPUs, this machine has 4");
    // A bundle with the SMP patch becomes the SMP kernel for the snapshot's count: nothing to refuse.
    if std::fs::read(&up).is_ok_and(|b| crate::kpatch::has_smp_patch(&b)) {
        return;
    }
    // The UP bundle runs on one CPU whatever it is asked.
    let (why, log) = refused(&real(&up, &dir, Some(two.clone())));
    assert_eq!(why, "snapshot: the snapshot has 2 CPUs, this machine has 1");
    let line = "[host] this kernel is not SMP: 2 CPUs asked, it runs on one\n";
    assert!(log.contains(line), "{log}");
}

#[test]
fn restores_nodes_smp2_console_file() {
    let (Some(smp), Some(set)) = (
        var("UNKERNEL_TEST_SMP_KERNEL"),
        var("UNKERNEL_TEST_NODE_SNAPSHOTS"),
    ) else {
        return;
    };
    let snap = Snapshot::read_file(&set.join("smp2-console.kwsnap")).unwrap();
    assert_eq!(snap.cpus(), 2);
    let dir = TempDir::new();
    let opts = Options {
        net: Some(null_net(DEFAULT_MAC)),
        ..real(&smp, &dir, Some(Arc::new(snap)))
    };
    let s = start(opts);
    assert_eq!(s.m.cpus(), 2);
    type_until(
        &s.ctl,
        &s.out,
        "echo got-smp-$((1+1))-$X\n",
        "got-smp-2-kept",
        LIMIT,
    );
    assert_eq!(sh(&s, "nproc", LIMIT).trim(), "2");
    s.m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
}

#[test]
fn restores_nodes_smp2_profiled_file_with_sampling_off() {
    let Some(set) = var("UNKERNEL_TEST_NODE_PROFILE") else {
        return;
    };
    let dir = TempDir::new();
    let file = "smp2-profile.kwsnap";
    let snap = Snapshot::read_file(&set.join(file)).unwrap();
    let Some(mut opts) = smp_options(&dir, 0, Some(Arc::new(snap))) else {
        return;
    };
    opts.net = Some(null_net(DEFAULT_MAC));
    let words = crate::restoretest::profiled_flags(opts, &set, file);
    assert_eq!(
        words,
        (2, 0),
        "kw_prof's version and flags after the restore"
    );
}

/// `nproc` through the guest channel: kwtty answers once every CPU is online.
fn nproc_by_exec(s: &Started) -> String {
    let o =
        s.m.exec(&Command::new("nproc").open_timeout(LIMIT))
            .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
    String::from_utf8_lossy(&o.stdout).trim().to_string()
}

#[test]
fn every_cpu_is_online_by_the_first_exec() {
    for cpus in [2, 4] {
        let dir = TempDir::new();
        let Some(opts) = smp_options_with(&dir, cpus, None, "") else {
            return;
        };
        let s = start(opts);
        assert_eq!(nproc_by_exec(&s), cpus.to_string(), "{cpus} CPUs");
        s.m.stop(Exit {
            code: 124,
            reason: "test".into(),
        });
    }
}

/// An upper time bound, tripled in a debug build (as `tests/task_cap.rs`).
fn slack(d: Duration) -> Duration {
    if cfg!(debug_assertions) { d * 3 } else { d }
}

#[test]
fn a_restore_does_not_keep_its_snapshot() {
    for cpus in [1, 2] {
        let dir = TempDir::new();
        let Some(opts) = smp_options(&dir, cpus, None) else {
            return;
        };
        let s = start(opts);
        ready(&s);
        let snap =
            s.m.snapshot(SnapshotOptions::default())
                .unwrap_or_else(|e| panic!("{cpus} CPUs: {e:?} {}", s.log.text()));
        let r = start(smp_options(&dir, 0, Some(snap.clone())).unwrap());
        assert_eq!(r.m.cpus(), cpus);
        ready(&r);
        let t = Instant::now();
        while Arc::strong_count(&snap) > 1 && t.elapsed() < slack(Duration::from_secs(2)) {
            thread::sleep(Duration::from_millis(10));
        }
        let held = Arc::strong_count(&snap);
        assert!(
            r.m.wait_timeout(Duration::ZERO).is_none(),
            "{cpus} CPUs: the restored machine ended: {}",
            r.log.text()
        );
        assert_eq!(
            held, 1,
            "{cpus} CPUs: references to the snapshot while the restored machine runs"
        );
        // A snapshot of the restored machine does not need the one it came from.
        let again =
            r.m.snapshot(stop_snapshot())
                .unwrap_or_else(|e| panic!("{cpus} CPUs: {e:?} {}", r.log.text()));
        assert_eq!(again.cpus(), cpus);
        assert_stopped_after_the_snapshot(&ended(&r.m, LIMIT), &r.log.text());
        s.m.stop(Exit {
            code: 124,
            reason: "test".into(),
        });
    }
}

#[test]
fn a_snapshot_right_after_boot_sees_every_cpu() {
    let dir = TempDir::new();
    let Some(opts) = smp_options_with(&dir, 2, None, "") else {
        return;
    };
    let s = start(opts);
    let t = Instant::now();
    while s.out.text().is_empty() {
        assert!(t.elapsed() < LIMIT, "no console output: {}", s.log.text());
        thread::sleep(Duration::from_millis(20));
    }
    let snap =
        s.m.snapshot(stop_snapshot())
            .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
    assert_stopped_after_the_snapshot(&ended(&s.m, LIMIT), &s.log.text());
    assert_eq!(snap.cpus(), 2);
    let dir = TempDir::new();
    let r = start(smp_options_with(&dir, 0, Some(snap), "").unwrap());
    assert_eq!(r.m.cpus(), 2);
    assert_eq!(nproc_by_exec(&r), "2");
    r.m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
}
