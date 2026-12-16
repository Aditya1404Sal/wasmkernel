// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The JIT reset (D3.11): at the JIT budget CPU 0 copies the memory at the snapshot point, and
//! the kernel resumes from the copy in fresh Stores without the old JIT code.

use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use sha2::Digest;

use crate::api::{Command, Machine};
use crate::chanloop::Request as ChanRequest;
use crate::console::{Control, Exit, SyncEnd};
use crate::hostdir::HostDir;
use crate::machine::tests::{SYNC_IMPORTS, Sink, kernel_options, lookup, wat};
use crate::machine::{DiskArg, Initrd, Options};
use crate::mounts::{MountOptions, MountSpec};
use crate::net::{Net, NetBackendKind};
use crate::netstack::DEFAULT_MAC;
use crate::restoretest::{LIMIT, null_net, type_until, var};
use crate::shm::Shm;
use crate::smpsnaptest::snap_kernel;
use crate::snapshot::{SnapshotError, SnapshotOptions};
use crate::testdir::{SMP_BOOT, TempDir};
use crate::testhttp::{self, Server};
use crate::vsock::Vsock;

/// The line of a reset that was made; the other `[host] jit reset: ` lines say why not.
const RESET_LINE: &str = "[host] jit reset: the budget of ";

/// The imports of `reset_kernel`.
const IMPORTS: &str = r#"
  (import "env" "memory" (memory 1 65536))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_read" (func $read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "clock_time_get" (func $clock (param i32 i64 i32) (result i32)))
  (import "unkernel" "wasm_snapshot_point" (func $point (param i32 i64 i64 i64) (result i32)))
  (import "unkernel" "kw_host_jit_caps" (func $caps (result i32)))
  (import "unkernel" "kw_host_jit_compile" (func $compile (param i64 i64 i32 i32) (result i32)))"#;
/// The device drivers' starts.
const DEVICES: &str = r#"
  (import "unkernel" "wasm_driver_net_init" (func $net_init (param i64) (result i64)))
  (import "unkernel" "wasm_driver_vsock_init" (func $vsock_init (param i32 i32) (result i32)))
  (import "unkernel" "wasm_driver_shm_init" (func $shm_init (param i32) (result i32)))"#;
const START_DEVICES: &str = "(drop (call $net_init (i64.const 0x3000))) (drop (call $vsock_init (i32.const 3) (i32.const 32448))) (drop (call $shm_init (i32.const 280)))";
/// A compile that a budget of 0 refuses: the reset is wanted.
const WANT: &str = "(call $want)";
/// Prints "wanted", then waits in `fd_read`, which has no stop point, for a typed byte.
const GATE: &str = "(call $say (i32.const 0x1938) (i32.const 7)) (call $gate)";
/// Calls the point with result 0 and prints its answer.
const POINT: &str = "(call $answer (call $point0))";
const EXIT_0: &str = "(call $exit (i32.const 0))";

/// A 1-CPU test kernel: `_start` runs `setup` and yields; at bit 8 it prints "bit8" and runs
/// `at_bit8`; `kw_resume` prints "resumed word=W" (word 0) and runs `resumed`.
fn reset_kernel(imports: &str, setup: &str, at_bit8: &str, resumed: &str) -> Vec<u8> {
    wat(&format!(
        r#"(module
          {IMPORTS}
          {imports}
          (table (export "__indirect_function_table") 2 funcref)
          (global (export "wasm_host_irqs") i32 (i32.const 1024))
          (global (export "_end") i32 (i32.const 4096))
          (data (i32.const 0x1900) "bit8\n")
          (data (i32.const 0x1908) "point=0\n")
          (data (i32.const 0x1910) "point=-16\n")
          (data (i32.const 0x1920) "resumed word=")
          (data (i32.const 0x1930) "\n")
          (data (i32.const 0x1938) "wanted\n")
          (data (i32.const 0x1940) "kept\n")
          (data (i32.const 0x1948) "lost\n")
          (data (i32.const 0x1950) "gap-ok\n")
          (data (i32.const 0x1958) "gap-short\n")
          (func $say (param $at i32) (param $len i32)
            (i32.store (i32.const 0x1800) (local.get $at))
            (i32.store (i32.const 0x1804) (local.get $len))
            (drop (call $write (i32.const 1) (i32.const 0x1800) (i32.const 1) (i32.const 0x1808))))
          (func $num (param $v i64) (local $p i32)
            (local.set $p (i32.const 0x1a80))
            (loop $digit
              (local.set $p (i32.sub (local.get $p) (i32.const 1)))
              (i32.store8 (local.get $p)
                (i32.wrap_i64 (i64.add (i64.const 48) (i64.rem_u (local.get $v) (i64.const 10)))))
              (local.set $v (i64.div_u (local.get $v) (i64.const 10)))
              (br_if $digit (i64.ne (local.get $v) (i64.const 0))))
            (call $say (local.get $p) (i32.sub (i32.const 0x1a80) (local.get $p))))
          (func $answer (param $r i32)
            (i32.store (i32.const 0x1820) (local.get $r))
            (if (i32.eqz (local.get $r))
              (then (call $say (i32.const 0x1908) (i32.const 8)) (return)))
            (call $say (i32.const 0x1910) (i32.const 10)))
          (func $point0 (result i32)
            (call $point (i32.const 0) (i64.const 0) (i64.const 0) (i64.const 0)))
          (func $want
            (drop (call $caps))
            (drop (call $compile (i64.const 0x2000) (i64.const 8) (i32.const 1) (i32.const 0))))
          (func $now (result i64)
            (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 0x1850)))
            (i64.load (i32.const 0x1850)))
          (func $gate (local $n i32)
            (i32.store (i32.const 0x1860) (i32.const 0x1870))
            (i32.store (i32.const 0x1864) (i32.const 1))
            (block $got
              (loop $try
                (br_if $got (i32.eqz
                  (call $read (i32.const 0) (i32.const 0x1860) (i32.const 1) (i32.const 0x1868))))
                (local.set $n (i32.add (local.get $n) (i32.const 1)))
                (br_if $try (i32.lt_u (local.get $n) (i32.const 100000000))))))
          (func $loop
            (loop $run
              (drop (call $yield))
              (if (i32.and (i32.load (i32.const 1024)) (i32.const 256))
                (then
                  (i32.store (i32.const 1024)
                    (i32.and (i32.load (i32.const 1024)) (i32.const -2305)))
                  (call $say (i32.const 0x1900) (i32.const 5))
                  {at_bit8}))
              (br $run)))
          (func (export "ret_from_fork") (param i64 i64) unreachable)
          (func (export "_start") {setup} (call $loop))
          (func (export "kw_resume")
            (i32.store (i32.const 0x1818) (i32.load (i32.const 1024)))
            (call $say (i32.const 0x1920) (i32.const 13))
            (call $num (i64.extend_i32_u (i32.load (i32.const 0x1818))))
            (call $say (i32.const 0x1930) (i32.const 1))
            {resumed}))"#
    ))
}

struct Running {
    m: Machine,
    ctl: Arc<Control>,
    out: Sink,
    log: Sink,
    _dir: TempDir,
}

/// Starts `wasm` with a JIT budget of 0 and the tests' options, which `tune` changes.
fn start(wasm: &[u8], tune: impl FnOnce(&mut Options, &TempDir)) -> Running {
    let dir = TempDir::new();
    let mut opts = kernel_options(&dir, wasm);
    opts.jit_budget = Some(0);
    tune(&mut opts, &dir);
    let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let m = Machine::start_in(opts.clone(), lookup(&opts), ctl.clone(), o, g)
        .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
    Running {
        m,
        ctl,
        out,
        log,
        _dir: dir,
    }
}

impl Running {
    /// Waits up to 20 s for `text` in the console output.
    fn wait_for(&self, text: &str) {
        let t = Instant::now();
        while !self.out.text().contains(text) {
            assert!(
                t.elapsed() < Duration::from_secs(20),
                "no {text:?} in {:?}; log {:?}",
                self.out.text(),
                self.log.text()
            );
            thread::sleep(Duration::from_millis(10));
        }
    }

    /// The machine's exit within 20 s, else it is stopped with 124.
    fn ended(&self) -> Exit {
        ended(&self.m, Duration::from_secs(20))
    }
}

/// The machine's exit within `limit`, else it is stopped with 124; returned once the end's
/// lines (`--stats`, the channel's) are in the log.
fn ended(m: &Machine, limit: Duration) -> Exit {
    match m.wait_timeout(limit) {
        Some(_) => m.join(),
        None => m.stop(Exit {
            code: 124,
            reason: "the test gave up".into(),
        }),
    }
}

fn halt() -> (i32, String) {
    (0, "halt".into())
}

fn code(e: &Exit) -> (i32, String) {
    (e.code, e.reason.clone())
}

fn resets(log: &str) -> usize {
    log.matches(RESET_LINE).count()
}

#[test]
fn a_reset_restarts_the_kernel_from_its_copy() {
    // A mark set before the reset is in the copy; kw_resume tells whether it came back.
    let setup = format!("(i32.store (i32.const 0x1830) (i32.const 0x5eed)) {WANT}");
    let resumed = r#"
        (if (i32.eq (i32.load (i32.const 0x1830)) (i32.const 0x5eed))
          (then (call $say (i32.const 0x1940) (i32.const 5)))
          (else (call $say (i32.const 0x1948) (i32.const 5))))
        (call $exit (i32.const 0))"#;
    let r = start(&reset_kernel("", &setup, POINT, resumed), |o, _| {
        o.stats = true
    });
    let exit = r.ended();
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(code(&exit), halt(), "{out:?} {log}");
    // The answer after the copy is never seen: that run is thrown away.
    assert_eq!(out, "bit8\nresumed word=2\nkept\n", "{log}");
    let lines: Vec<&str> = log.lines().collect();
    let first = "[host] jit reset: the budget of 0 modules was used up; the kernel's code restarted from a copy of 0.1 MiB in ";
    assert!(
        lines[0].starts_with(first) && lines[0].ends_with(" ms"),
        "{log}"
    );
    let ms = &lines[0][first.len()..lines[0].len() - 3];
    assert!(ms.parse::<u64>().is_ok(), "whole ms: {ms:?}");
    // The JIT line counts both cores, and the reset.
    let jit = lines
        .iter()
        .find(|l| l.starts_with("[host] jit: "))
        .unwrap();
    assert!(jit.ends_with("; 1 refused, resets 1"), "{log}");
    assert_eq!(resets(&log), 1, "{log}");
}

#[test]
fn a_reset_whose_channel_does_not_answer_keeps_no_connection_and_runs_on() {
    let setup = format!("{WANT} {GATE}");
    let r = start(&reset_kernel("", &setup, POINT, EXIT_0), |o, _| {
        o.vsock = Some(Vsock::closed())
    });
    r.wait_for("wanted\n");
    // The loop's thread is held 3 s from the point on: the reset's KeepAll is not answered.
    let api = r.m.chan().cloned().expect("the machine has its channel");
    r.ctl.reset_probe().at_point = Some(Box::new(move || {
        let _ = api.send(ChanRequest::Stall(Duration::from_secs(3)));
    }));
    r.ctl.push_input(b"g");
    let exit = r.ended();
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(code(&exit), halt(), "{out:?} {log}");
    assert_eq!(out, "wanted\nbit8\nresumed word=2\n", "{log}");
    let line =
        "[host] jit reset: the guest channel did not answer; the guest resets its connections";
    assert_eq!(log.matches(line).count(), 1, "{log}");
    assert_eq!(resets(&log), 1, "{log}");
}

#[test]
fn a_jit_reset_leaves_the_kernels_sampling_flags_alone() {
    let prof = r#"(global (export "kw_prof") i32 (i32.const 3072))
      (data (i32.const 3072) "\02\00\00\00\02\00\00\00")"#;
    let resumed = "(call $exit (i32.load (i32.const 3076)))";
    let r = start(&reset_kernel(prof, WANT, POINT, resumed), |_, _| {});
    let exit = r.ended();
    assert_eq!(
        code(&exit),
        (2, "halt".into()),
        "{:?} {}",
        r.out.text(),
        r.log.text()
    );
    assert_eq!(resets(&r.log.text()), 1, "{}", r.log.text());
}

#[test]
fn a_reset_wanted_while_cpu_0_is_busy_is_raised_at_its_next_clock_read() {
    // Busy CPU 0 never yields or idles; the kernel reads the clock at every slice end.
    let busy = r#"
      (data (i32.const 0x1970) "busy-raised\n")
      (data (i32.const 0x1980) "busy-not-raised\n")
      (func $busy (local $n i32)
        (loop $spin
          (drop (call $now))
          (if (i32.and (i32.load (i32.const 1024)) (i32.const 256))
            (then (call $say (i32.const 0x1970) (i32.const 12)) (return)))
          (local.set $n (i32.add (local.get $n) (i32.const 1)))
          (br_if $spin (i32.lt_u (local.get $n) (i32.const 1000))))
        (call $say (i32.const 0x1980) (i32.const 16)))"#;
    let setup = format!("{WANT} (call $busy)");
    let r = start(&reset_kernel(busy, &setup, POINT, EXIT_0), |_, _| {});
    let exit = r.ended();
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(code(&exit), halt(), "{out:?} {log}");
    assert_eq!(out, "busy-raised\nbit8\nresumed word=2\n", "{log}");
    assert_eq!(resets(&log), 1, "{log}");
}

#[test]
fn a_user_request_goes_before_a_reset() {
    // The reset is wanted before the gate; the user's request is queued while the kernel waits
    // there, so CPU 0's next look finds both.
    let setup = format!("{WANT} {GATE}");
    let r = start(&reset_kernel("", &setup, POINT, EXIT_0), |_, _| {});
    r.wait_for("wanted\n");
    let m = r.m.clone();
    let user = thread::spawn(move || m.snapshot(SnapshotOptions::default()));
    thread::sleep(Duration::from_millis(300));
    r.ctl.push_input(b"g");
    let snap = user.join().unwrap();
    let exit = r.ended();
    let (out, log) = (r.out.text(), r.log.text());
    assert!(snap.is_ok(), "{snap:?} {out:?} {log}");
    assert_eq!(code(&exit), halt(), "{out:?} {log}");
    // The user's point answers (point=0) before the reset's bit, and its copy is not reset.
    assert_eq!(
        out, "wanted\nbit8\npoint=0\nbit8\nresumed word=2\n",
        "{log}"
    );
    assert_eq!(resets(&log), 1, "{log}");
}

/// A 1-CPU machine whose first reset panics on the machine's thread, run to its end; `at_point`
/// runs at that reset's point. The machine, its Control and its log.
fn panic_in_the_reset(
    at_point: impl FnOnce(&Arc<Control>) + Send + 'static,
) -> (Machine, Arc<Control>, Exit, String) {
    let dir = TempDir::new();
    let mut opts = kernel_options(&dir, &reset_kernel("", WANT, POINT, EXIT_0));
    opts.jit_budget = Some(0);
    let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
    ctl.reset_probe().panic = true;
    let c = ctl.clone();
    ctl.reset_probe().at_point = Some(Box::new(move || at_point(&c)));
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let m = Machine::start_in(opts.clone(), lookup(&opts), ctl.clone(), o, g)
        .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
    let exit = ended(&m, Duration::from_secs(20));
    (m, ctl, exit, log.text())
}

#[test]
fn a_host_panic_in_the_reset_ends_the_machine() {
    let (m, ctl, exit, log) = panic_in_the_reset(|_| {});
    // A snapshot after the end returns: the machine is not running.
    let (tx, rx) = std::sync::mpsc::channel();
    thread::spawn(move || tx.send(m.snapshot(SnapshotOptions::default())));
    let snap = rx.recv_timeout(Duration::from_secs(10));
    assert!(
        matches!(snap, Ok(Err(SnapshotError::Ended(_)))),
        "{snap:?}: {log}"
    );
    let want = (255, "host panic: test panic in the reset".to_string());
    assert_eq!(code(&exit), want, "{log}");
    assert_eq!(ctl.stop_requested().as_ref().map(code), Some(want), "{log}");
    assert!(
        log.contains("[host] fatal: host panic: test panic in the reset\n"),
        "{log}"
    );
}

/// A log that panics on a line holding its text, as a writer whose consumer is gone may.
struct PanicOn(Sink, &'static str);

impl Write for PanicOn {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        let n = self.0.write(b)?;
        assert!(
            !String::from_utf8_lossy(b).contains(self.1),
            "the log is gone"
        );
        Ok(n)
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

#[test]
fn a_panic_in_the_end_still_stops_the_control_and_tells_the_exit() {
    let dir = TempDir::new();
    let mut opts = kernel_options(&dir, &reset_kernel("", WANT, POINT, EXIT_0));
    opts.jit_budget = Some(0);
    let (ctl, log) = (Control::new(), Sink::default());
    ctl.reset_probe().panic = true;
    // The reset's panic is caught; the end's fatal line then panics in the log.
    let g = Box::new(PanicOn(log.clone(), "[host] fatal:"));
    let m = Machine::start_in(
        opts.clone(),
        lookup(&opts),
        ctl.clone(),
        Box::new(Sink::default()),
        g,
    )
    .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
    let exit = m.wait_timeout(Duration::from_secs(20)).as_ref().map(code);
    let stopped = ctl.stop_requested().as_ref().map(code);
    let (tx, rx) = std::sync::mpsc::channel();
    thread::spawn(move || tx.send(m.snapshot(SnapshotOptions::default()).is_err()));
    let refused = rx.recv_timeout(Duration::from_secs(10)).ok();
    let want = Some((255, "host panic: test panic in the reset".to_string()));
    assert_eq!(
        (exit, stopped, refused),
        (want.clone(), want, Some(true)),
        "{}",
        log.text()
    );
}

#[test]
fn a_stop_before_a_panic_in_the_end_is_the_one_exit() {
    let dir = TempDir::new();
    let mut opts = kernel_options(&dir, &reset_kernel("", WANT, POINT, EXIT_0));
    opts.jit_budget = Some(0);
    let (ctl, log) = (Control::new(), Sink::default());
    ctl.reset_probe().panic = true;
    // A stop lands just before the reset panics, and then the fatal line panics too.
    let stop = Exit {
        code: 7,
        reason: "stopped first".into(),
    };
    ctl.reset_probe().stop_first = Some(stop.clone());
    let g = Box::new(PanicOn(log.clone(), "[host] fatal:"));
    let m = Machine::start_in(
        opts.clone(),
        lookup(&opts),
        ctl.clone(),
        Box::new(Sink::default()),
        g,
    )
    .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
    let exit = m.wait_timeout(Duration::from_secs(20)).as_ref().map(code);
    let stopped = ctl.stop_requested().as_ref().map(code);
    let want = Some(code(&stop));
    assert_eq!((exit, stopped), (want.clone(), want), "{}", log.text());
}

#[test]
fn a_snapshot_queued_at_a_reset_that_panics_fails() {
    // Queued at the reset's point: CPU 0 never takes it.
    let queued = Arc::new(Mutex::new(None));
    let q = queued.clone();
    let (_m, _, _, log) = panic_in_the_reset(move |ctl| {
        *q.lock().unwrap() = Some(ctl.request_snapshot(SnapshotOptions::default()));
    });
    let waiter = queued.lock().unwrap().take().expect("queued at the point");
    let why = match waiter.expect("queued").take(Some(Duration::from_secs(10))) {
        Some(Ok(Err(SnapshotError::Ended(why)))) => why,
        other => panic!("the queued request: {other:?}: {log}"),
    };
    assert!(why.contains("ended before"), "{why}");
}

/// The word `kw_resume` found after a reset of a kernel that runs `setup` before it asks for
/// it, with the options `tune` sets; with `sync`, a sync waits during the reset.
fn word_after_a_reset(setup: &str, sync: bool, tune: impl FnOnce(&mut Options, &TempDir)) -> u32 {
    let setup = format!("{setup} {GATE} {WANT}");
    let r = start(&reset_kernel(DEVICES, &setup, POINT, EXIT_0), tune);
    r.wait_for("wanted\n");
    let waiting = sync.then(|| {
        let ctl = r.ctl.clone();
        let t = thread::spawn(move || ctl.sync(Duration::from_secs(30)));
        thread::sleep(Duration::from_millis(300));
        t
    });
    r.ctl.push_input(b"g");
    let exit = r.ended();
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(code(&exit), halt(), "{out:?} {log}");
    if let Some(t) = waiting {
        let _ = t.join();
    }
    out.split("resumed word=")
        .nth(1)
        .and_then(|w| w.lines().next())
        .and_then(|w| w.parse().ok())
        .unwrap_or_else(|| panic!("no word in {out:?}; {log}"))
}

#[test]
fn word_0_after_a_reset_has_every_present_device_bit() {
    let (console, net, block, sync, vsock, shm) = (2, 4, 8, 16, 64, 128);
    let devices = |o: &mut Options, dir: &TempDir| {
        let img = dir.0.join("d.img");
        fs::write(&img, vec![0; 64 << 10]).unwrap();
        o.disks = vec![DiskArg {
            path: img.to_string_lossy().into_owned(),
            read_only: false,
        }];
        o.net = Some(null_net(DEFAULT_MAC));
        o.vsock = Some(Vsock::closed());
        o.shm = Some(Shm::cli());
    };
    assert_eq!(word_after_a_reset("", false, |_, _| {}), console, "none");
    let all = console | net | block | vsock | shm;
    assert_eq!(word_after_a_reset(START_DEVICES, false, devices), all);
    assert_eq!(
        word_after_a_reset(START_DEVICES, true, devices),
        all | sync,
        "a sync waits"
    );
    // A device whose driver never started gets no interrupt; disks need no start.
    assert_eq!(
        word_after_a_reset("", false, devices),
        console | block,
        "not started"
    );
}

#[test]
fn an_exit_or_a_trap_after_the_reset_copy_records_nothing() {
    for after in ["(call $exit (i32.const 7))", "unreachable"] {
        let at_bit8 = format!("{POINT} {after}");
        let r = start(&reset_kernel("", WANT, &at_bit8, EXIT_0), |_, _| {});
        let exit = r.ended();
        let (out, log) = (r.out.text(), r.log.text());
        assert_eq!(code(&exit), halt(), "{after}: {out:?} {log}");
        assert_eq!(out, "bit8\nresumed word=2\n", "{after}: {log}");
        assert!(!log.contains("kernel error"), "{after}: {log}");
        assert_eq!(resets(&log), 1, "{after}: {log}");
    }
}

#[test]
fn a_sync_end_after_the_reset_copy_answers_no_sync() {
    // The sync began before the copy; its end in the run that is thrown away is not counted.
    let setup = format!("{GATE} {WANT}");
    let at_bit8 = format!("(call $begin) {POINT} (call $end)");
    let idle = "(loop $idle (drop (call $yield)) (br $idle))";
    let wasm = reset_kernel(SYNC_IMPORTS, &setup, &at_bit8, idle);
    let r = start(&wasm, |o, dir| {
        let img = dir.0.join("d.img");
        fs::write(&img, vec![0; 64 << 10]).unwrap();
        o.disks = vec![DiskArg {
            path: img.to_string_lossy().into_owned(),
            read_only: false,
        }];
    });
    r.wait_for("wanted\n");
    let ctl = r.ctl.clone();
    let sync = thread::spawn(move || ctl.sync(Duration::from_secs(1)));
    let t = Instant::now();
    while !r.ctl.sync_waits() {
        assert!(
            t.elapsed() < Duration::from_secs(5),
            "the sync never waited"
        );
        thread::sleep(Duration::from_millis(5));
    }
    r.ctl.push_input(b"g");
    assert_eq!(sync.join().unwrap(), Err(SyncEnd::Timeout));
    let exit = r.m.stop(Exit {
        code: 0,
        reason: "the test ends".into(),
    });
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(exit.code, 0, "{out:?} {log}");
    assert!(
        out.starts_with("wanted\nbit8\nresumed word="),
        "{out:?} {log}"
    );
    assert_eq!(resets(&log), 1, "{log}");
}

#[test]
fn a_sync_begin_in_the_reset_copy_does_not_answer_an_earlier_call() {
    // The sync began before the call; a begin and end in the thrown-away run must not count.
    let setup = format!("(call $begin) {GATE} {WANT}");
    let at_bit8 = format!("{POINT} (call $end) (call $begin)");
    let resumed = "(call $end) (loop $idle (drop (call $yield)) (br $idle))";
    let wasm = reset_kernel(SYNC_IMPORTS, &setup, &at_bit8, resumed);
    let r = start(&wasm, |o, dir| {
        let img = dir.0.join("d.img");
        fs::write(&img, vec![0; 64 << 10]).unwrap();
        o.disks = vec![DiskArg {
            path: img.to_string_lossy().into_owned(),
            read_only: false,
        }];
    });
    r.wait_for("wanted\n");
    let ctl = r.ctl.clone();
    let sync = thread::spawn(move || ctl.sync(Duration::from_secs(1)));
    let t = Instant::now();
    while !r.ctl.sync_waits() {
        assert!(
            t.elapsed() < Duration::from_secs(5),
            "the sync never waited"
        );
        thread::sleep(Duration::from_millis(5));
    }
    r.ctl.push_input(b"g");
    assert_eq!(sync.join().unwrap(), Err(SyncEnd::Timeout));
    let exit = r.m.stop(Exit {
        code: 0,
        reason: "the test ends".into(),
    });
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(exit.code, 0, "{out:?} {log}");
    assert!(
        out.starts_with("wanted\nbit8\nresumed word="),
        "{out:?} {log}"
    );
    assert_eq!(resets(&log), 1, "{log}");
}

#[test]
fn a_park_failure_backs_off_then_resets() {
    // The first cycle's park fails; the kernel times the second raise on its own clock.
    let at_bit8 = r#"
        (i32.store (i32.const 0x1848) (i32.add (i32.load (i32.const 0x1848)) (i32.const 1)))
        (if (i32.eq (i32.load (i32.const 0x1848)) (i32.const 1))
          (then
            (i64.store (i32.const 0x1840) (call $now))
            (call $answer (call $point (i32.const -16) (i64.const 0x19c0) (i64.const 0) (i64.const 0))))
          (else
            (if (i64.ge_u (i64.sub (call $now) (i64.load (i32.const 0x1840))) (i64.const 900000000))
              (then (call $say (i32.const 0x1950) (i32.const 7)))
              (else (call $say (i32.const 0x1958) (i32.const 10))))
            (call $answer (call $point0))))"#;
    let blocker = r#"(data (i32.const 0x19c0) "rcu_sched\00")"#;
    let r = start(&reset_kernel(blocker, WANT, at_bit8, EXIT_0), |_, _| {});
    let exit = r.ended();
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(code(&exit), halt(), "{out:?} {log}");
    assert_eq!(
        out, "bit8\npoint=0\nbit8\ngap-ok\nresumed word=2\n",
        "{log}"
    );
    assert_eq!(resets(&log), 1, "{log}");
    let failed =
        "[host] jit reset: the park failed (errno 16, rcu_sched did not park); next try in 1 s\n";
    assert_eq!(log.matches(failed).count(), 1, "{log}");
}

#[test]
fn with_jit_reset_off_a_test_kernel_keeps_the_budget_line() {
    let r = start(&reset_kernel("", WANT, POINT, EXIT_0), |o, _| {
        (o.jit_reset, o.stats) = (false, true);
    });
    thread::sleep(Duration::from_millis(500));
    let exit = r.m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(exit.code, 124, "{out:?} {log}");
    assert_eq!(out, "", "never raised: {log}");
    let lines: Vec<&str> = log.lines().collect();
    assert_eq!(
        lines[0], "[host] JIT budget used up (0 modules): new code runs on the interpreter",
        "{log}"
    );
    let jit = lines
        .iter()
        .find(|l| l.starts_with("[host] jit: "))
        .unwrap();
    assert!(jit.ends_with("; 1 refused"), "{log}");
    assert_eq!(resets(&log), 0, "{log}");
}

/// What `kw_resume` of `snap_kernel` prints when CPUs 1 to `cpus` - 1 resumed.
fn resumed(cpus: u32) -> String {
    let lines: String = (1..cpus)
        .map(|n| format!("cpu{n}=resume idle={}\n", 4320 + n))
        .collect();
    format!("{lines}count={cpus}\n")
}

#[test]
fn a_reset_resumes_every_cpu() {
    let cpu0 = "(drop (call $compile (i64.const 0) (i64.const 0) (i32.const 0) (i32.const 0))) (call $start_all) (call $wait_all) (call $run)";
    let k = wat(&snap_kernel(cpu0, ""));
    for cpus in [1, 2, 4] {
        let r = start(&k, |o, _| o.cpus = cpus);
        let exit = r.ended();
        let (out, log) = (r.out.text(), r.log.text());
        assert_eq!(code(&exit), halt(), "{cpus} CPUs: {out:?} {log}");
        assert_eq!(out, resumed(cpus), "{cpus} CPUs: {log}");
        assert_eq!(resets(&log), 1, "{cpus} CPUs: {log}");
        assert!(!log.contains("did not stop"), "{cpus} CPUs: {log}");
    }
}

#[test]
fn a_read_pending_at_the_reset_point_is_reaped_into_the_new_memory() {
    let block = r#"
      (import "unkernel" "wasm_driver_block_submit" (func $submit (param i64) (result i32)))
      (import "unkernel" "wasm_driver_block_reap" (func $reap (result i64)))"#;
    // 4096 bytes at 256 KiB of disk 0 into 0x3000, answered later (else exit 11).
    let setup = format!(
        r#"
        (i32.store (i32.const 0x2000) (i32.const 0))
        (i32.store (i32.const 0x2004) (i32.const 0))
        (i64.store (i32.const 0x2008) (i64.const 512))
        (i64.store (i32.const 0x2010) (i64.const 4096))
        (i32.store (i32.const 0x2018) (i32.const 1))
        (i32.store (i32.const 0x201c) (i32.const 0x5a5a5a5a))
        (i64.store (i32.const 0x2020) (i64.const 0x3000))
        (i64.store (i32.const 0x2028) (i64.const 4096))
        (if (i32.ne (call $submit (i64.const 0x2000)) (i32.const 1))
          (then (call $exit (i32.const 11))))
        {WANT}"#
    );
    // Reaps the read, then checks its status (else 12) and its first bytes (else 13).
    let resumed = r#"
        (block $done
          (loop $wait
            (br_if $done (i64.eq (call $reap) (i64.const 0x2000)))
            (drop (call $yield))
            (br $wait)))
        (if (i32.ne (i32.load (i32.const 0x201c)) (i32.const 0))
          (then (call $exit (i32.const 12))))
        (if (i32.ne (i32.load (i32.const 0x3000)) (i32.const 0x554e4740))
          (then (call $exit (i32.const 13))))
        (call $exit (i32.const 0))"#;
    // Every answer after the size probe is held until the kernel has resumed.
    let holds: Vec<(usize, testhttp::Reply)> = (1..8).map(|i| (i, testhttp::Reply::Hold)).collect();
    let s = Server::new(testhttp::img(512 << 10), &holds);
    let r = start(&reset_kernel(block, &setup, POINT, resumed), |o, _| {
        o.disks = vec![DiskArg {
            path: s.url(),
            read_only: true,
        }];
    });
    r.wait_for("resumed word=10\n");
    s.release();
    let exit = r.ended();
    let (out, log) = (r.out.text(), r.log.text());
    assert_eq!(code(&exit), halt(), "{out:?} {log}");
    assert_eq!(out, "bit8\nresumed word=10\n", "{log}");
    assert_eq!(r.ctl.reset_probe().block_busy, [true], "{log}");
}

// Real kernels.

const KWTEST: &str = "console=hvc0 rdinit=/usr/bin/kwtest";
const SHELL: &str = "console=hvc0 rdinit=/init";
/// What the real tests give the JIT: small, so resets come often.
const BUDGET: u32 = 64;
/// kwtest compiles about 42 modules on one CPU: a smaller budget, so that it is reset.
const KWTEST_BUDGET: u32 = 16;

/// The clone's bundle on 1 CPU and item 5's SMP kernel on 2, with `initramfs/<cpio>` from
/// beside the bundle (the bundle's own initramfs on 1 CPU without `kwtest`).
struct Kernel {
    cpus: u32,
    kernel: PathBuf,
    initrd: PathBuf,
}

fn kernels(cpio: &str) -> Option<Vec<Kernel>> {
    let (up, smp) = (
        var("UNKERNEL_TEST_KERNEL")?,
        var("UNKERNEL_TEST_SMP_KERNEL")?,
    );
    let initrd = up.parent()?.parent()?.join("initramfs").join(cpio);
    assert!(initrd.is_file(), "no {}", initrd.display());
    Some(vec![
        Kernel {
            cpus: 1,
            kernel: up,
            initrd: initrd.clone(),
        },
        Kernel {
            cpus: 2,
            kernel: smp,
            initrd,
        },
    ])
}

/// The late bring-up would leave the tests that start at `rdinit` on one CPU.
fn smp_boot(k: &Kernel) -> &'static str {
    if k.cpus > 1 { SMP_BOOT } else { "" }
}

/// The options of `k`: kwtest as init, or the shell; the JIT budget of these tests.
fn real(k: &Kernel, dir: &TempDir, kwtest: bool) -> Options {
    let shell_on_up = k.cpus == 1 && !kwtest;
    Options {
        kernel: Some(k.kernel.clone()),
        initrd: match shell_on_up {
            true => Initrd::Bundled,
            false => Initrd::File(k.initrd.clone()),
        },
        append: match (kwtest, shell_on_up) {
            (true, _) => Some(format!("{KWTEST}{}", smp_boot(k))),
            (false, true) => None,
            (false, false) => Some(format!("{SHELL}{}", smp_boot(k))),
        },
        cpus: k.cpus,
        cache_dir: Some(dir.cache()),
        jit_budget: Some(BUDGET),
        ..Options::default()
    }
}

#[derive(Debug)]
struct Ran {
    cpus: u32,
    exit: Exit,
    out: String,
    log: String,
}

/// Runs `opts` to its exit, stopped after 900 s.
fn run_to_the_end(opts: Options) -> (Exit, String, String) {
    let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let exit = match Machine::start_in(opts.clone(), lookup(&opts), ctl, o, g) {
        Ok(m) => ended(&m, Duration::from_secs(900)),
        Err(e) => e.exit,
    };
    (exit, out.text(), log.text())
}

/// kwtest on both kernels with `--stats`, the reset on or off; run once for every test.
fn kwtest_runs(reset: bool) -> Option<&'static [Ran]> {
    static ON: OnceLock<Option<Vec<Ran>>> = OnceLock::new();
    static OFF: OnceLock<Option<Vec<Ran>>> = OnceLock::new();
    let once = if reset { &ON } else { &OFF };
    once.get_or_init(|| {
        let ks = kernels("base-test.cpio")?;
        let runs = ks.into_iter().map(|k| {
            thread::spawn(move || {
                let dir = TempDir::new();
                let opts = Options {
                    stats: true,
                    jit_reset: reset,
                    jit_budget: Some(KWTEST_BUDGET),
                    ..real(&k, &dir, true)
                };
                let (exit, out, log) = run_to_the_end(opts);
                Ran {
                    cpus: k.cpus,
                    exit,
                    out,
                    log,
                }
            })
        });
        let runs: Vec<_> = runs.collect();
        Some(runs.into_iter().map(|t| t.join().unwrap()).collect())
    })
    .as_deref()
}

/// The last `n` characters of `text`.
fn last(text: &str, n: usize) -> String {
    let skip = text.chars().count().saturating_sub(n);
    text.chars().skip(skip).collect()
}

/// A kernel console line: `[    1.110327] random: ...`.
fn is_printk(line: &str) -> bool {
    line.trim_start()
        .strip_prefix('[')
        .and_then(|r| r.split_once(']'))
        .is_some_and(|(t, _)| {
            let t = t.trim();
            !t.is_empty() && t.chars().all(|c| c.is_ascii_digit() || c == '.')
        })
}

/// The tail of a run, for a failure.
fn tail(r: &Ran) -> String {
    let out = last(&r.out, 3000);
    format!("{} CPUs, {:?}\n{out}\n[log]\n{}", r.cpus, r.exit, r.log)
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: the debug JIT's compiles outlast kwtest's 2.5 s waits"
)]
fn kwtest_passes_across_resets() {
    let Some(runs) = kwtest_runs(true) else {
        return;
    };
    for r in runs {
        assert!(r.out.contains("kwtest: 0 failure(s)"), "{}", tail(r));
        assert_eq!(r.exit.code, 0, "{}", tail(r));
        assert!(resets(&r.log) >= 1, "{}", tail(r));
        assert!(!r.log.contains("JIT budget used up"), "{}", tail(r));
        eprintln!("{} CPUs: {} resets", r.cpus, resets(&r.log));
    }
}

/// The number before `what` in the `--stats` line that starts with `who`.
fn stat(log: &str, who: &str, what: &str) -> u64 {
    let line = log
        .lines()
        .find(|l| l.starts_with(who))
        .unwrap_or_else(|| panic!("no {who:?} line: {log}"));
    let before = line
        .split(what)
        .next()
        .and_then(|s| s.rsplit([' ', ',', ';']).find(|w| !w.is_empty()))
        .unwrap_or_else(|| panic!("no {what:?} in {line:?}"));
    before
        .parse()
        .unwrap_or_else(|_| panic!("{before:?} in {line:?}"))
}

#[test]
fn stats_count_every_core() {
    let Some(runs) = kwtest_runs(true) else {
        return;
    };
    for r in runs {
        let line = r
            .log
            .lines()
            .find(|l| l.starts_with("[host] jit: "))
            .unwrap_or_default();
        let count: u64 = line
            .rsplit("resets ")
            .next()
            .and_then(|n| n.parse().ok())
            .unwrap_or_else(|| panic!("no resets in {line:?}: {}", tail(r)));
        assert!(count >= 1, "{}", tail(r));
        assert_eq!(count, resets(&r.log) as u64, "{}", tail(r));
        let compiled = stat(&r.log, "[host] jit: ", " compiled");
        assert!(compiled >= u64::from(KWTEST_BUDGET), "{}", tail(r));
        if r.cpus > 1 {
            let each: u64 = (0..r.cpus)
                .map(|n| stat(&r.log, &format!("[host] jit cpu{n}: "), " compiled"))
                .sum();
            assert_eq!(each, compiled, "{}", tail(r));
        }
    }
}

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release only: the debug JIT's compiles outlast kwtest's 2.5 s waits"
)]
fn with_jit_reset_off_the_budget_behaves_as_before() {
    let Some(runs) = kwtest_runs(false) else {
        return;
    };
    for r in runs {
        let line = format!(
            "[host] JIT budget used up ({KWTEST_BUDGET} modules): new code runs on the interpreter"
        );
        assert!(r.log.contains(&line), "{}", tail(r));
        assert_eq!(resets(&r.log), 0, "{}", tail(r));
        let jit = r
            .log
            .lines()
            .find(|l| l.starts_with("[host] jit: "))
            .unwrap_or_default();
        assert!(!jit.contains("resets"), "{}", tail(r));
        assert!(r.out.contains("kwtest: 0 failure(s)"), "{}", tail(r));
        assert_eq!(r.exit.code, 0, "{}", tail(r));
    }
}

/// A real machine with its shell up.
struct Shell {
    m: Machine,
    ctl: Arc<Control>,
    out: Sink,
    log: Sink,
    cpus: u32,
    n: Mutex<u32>,
}

fn shell(k: &Kernel, opts: Options) -> Shell {
    let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let m = Machine::start_in(opts.clone(), lookup(&opts), ctl.clone(), o, g)
        .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
    type_until(&ctl, &out, "echo ready-$((6*7))\n", "ready-42", LIMIT);
    Shell {
        m,
        ctl,
        out,
        log,
        cpus: k.cpus,
        n: Mutex::new(0),
    }
}

impl Shell {
    /// Types `cmd` once and returns its output, read between marks that its echo lacks.
    fn ask(&self, cmd: &str, limit: Duration) -> String {
        let n = {
            let mut n = self.n.lock().unwrap();
            *n += 1;
            *n
        };
        let (open, close) = (format!("Q{}Q", n + n), format!("Z{}Z", n * 7));
        let line = format!("echo Q$(({n}+{n}))Q; {cmd}; echo Z$(({n}*7))Z\n");
        self.ctl.push_input(line.as_bytes());
        let t = Instant::now();
        loop {
            let text = self.out.text();
            if let Some(got) = text
                .rsplit_once(&open)
                .and_then(|(_, rest)| rest.split_once(&close))
            {
                // Each reset reseeds the guest's crng with a console line; drop kernel lines.
                let lines: Vec<&str> = got.0.lines().filter(|l| !is_printk(l)).collect();
                return lines.join("\n").trim().to_string();
            }
            assert!(
                t.elapsed() < limit,
                "{} CPUs: no answer to {cmd:?}: {:?}\n[log]\n{}",
                self.cpus,
                last(&text, 2000),
                self.log.text()
            );
            thread::sleep(Duration::from_millis(20));
        }
    }

    fn resets(&self) -> usize {
        resets(&self.log.text())
    }

    /// Forces a reset and waits for its line.
    fn force_reset(&self) {
        let before = self.resets();
        self.ctl.force_jit_reset();
        let t = Instant::now();
        while self.resets() == before {
            assert!(
                t.elapsed() < LIMIT,
                "{} CPUs: no reset: {}",
                self.cpus,
                self.log.text()
            );
            thread::sleep(Duration::from_millis(10));
        }
    }

    fn end(&self) {
        self.m.stop(Exit {
            code: 124,
            reason: "test".into(),
        });
    }
}

#[test]
fn a_block_read_in_flight_at_the_copy_lands_in_the_new_memory() {
    let Some(ks) = kernels("base.cpio") else {
        return;
    };
    for k in &ks {
        let dir = TempDir::new();
        // wda a small file; wdb the slow disk: every answer waits 50 ms.
        let small = dir.0.join("a.img");
        fs::write(&small, vec![0; 1 << 20]).unwrap();
        let image = testhttp::img(48 << 20);
        let want = format!("{:x}", sha2::Sha256::digest(&image));
        let s = Server::new(image, &[]);
        s.set_delay(Duration::from_millis(50));
        let opts = Options {
            disks: vec![
                DiskArg {
                    path: small.to_string_lossy().into_owned(),
                    read_only: false,
                },
                DiskArg {
                    path: s.url(),
                    read_only: true,
                },
            ],
            ..real(k, &dir, false)
        };
        let sh = shell(k, opts);
        let sum = thread::scope(|scope| {
            let reader = scope.spawn(|| sh.ask("sha256sum /dev/wdb | cut -d' ' -f1", LIMIT));
            // Resets while the guest reads, each forced while an answer is on its way.
            while !reader.is_finished() {
                if s.in_flight() > 0 {
                    sh.force_reset();
                }
                thread::sleep(Duration::from_millis(5));
            }
            reader.join().unwrap()
        });
        let busy = sh.ctl.reset_probe().block_busy.clone();
        let log = sh.log.text();
        sh.end();
        assert_eq!(sum, want, "{} CPUs: {log}", k.cpus);
        // The park waits for the reader's own I/O, so a request pending at the point is rare
        // here; the wat test above holds one there.
        assert!(resets(&log) >= 1, "{} CPUs: no reset: {log}", k.cpus);
        eprintln!(
            "{} CPUs: {} resets, in flight at {:?}",
            k.cpus,
            resets(&log),
            busy
        );
    }
}

/// The first connection to `server` within `limit`.
fn accept(server: &TcpListener, limit: Duration) -> std::net::TcpStream {
    server.set_nonblocking(true).unwrap();
    let t = Instant::now();
    loop {
        match server.accept() {
            Ok((c, _)) => {
                c.set_nonblocking(false).unwrap();
                return c;
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
            Err(e) => panic!("accept: {e}"),
        }
        assert!(t.elapsed() < limit, "the guest did not connect");
        thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn queued_input_frames_and_packets_survive_a_reset() {
    let Some(ks) = kernels("base.cpio") else {
        return;
    };
    for k in &ks {
        let dir = TempDir::new();
        let opts = Options {
            net: Some(Net::cli(NetBackendKind::Direct, None)),
            vsock: Some(Vsock::cli()),
            // Only the forced reset: a reset resets the guest's vsock connections until the
            // channel keeps them.
            jit_budget: None,
            ..real(k, &dir, false)
        };
        let sh = shell(k, opts);
        let server = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = server.local_addr().unwrap().port();
        let nc = format!("/usr/lib/kw/net wait; (sleep 600 | nc 10.0.2.2 {port}) & true");
        sh.ask(&nc, LIMIT);
        let mut conn = accept(&server, LIMIT);
        // At the point, before the copy: a typed line, data for the guest's connection and a
        // new session's connection request.
        let (ctl, m) = (sh.ctl.clone(), sh.m.clone());
        let session = Arc::new(Mutex::new(None));
        let got = session.clone();
        sh.ctl.reset_probe().at_point = Some(Box::new(move || {
            ctl.push_input(b"echo typed-$((6*7))\n");
            conn.write_all(b"frame-from-the-host\n").unwrap();
            thread::spawn(move || {
                let cmd = Command::new("sh").args(["-c", "echo vsock-$((6*7))"]);
                *got.lock().unwrap() = Some(m.exec(&cmd));
            });
        }));
        sh.force_reset();
        let t = Instant::now();
        let all = |s: &Shell| {
            let out = s.out.text();
            out.contains("typed-42") && out.contains("frame-from-the-host")
        };
        while !all(&sh) || session.lock().unwrap().is_none() {
            assert!(
                t.elapsed() < LIMIT,
                "{} CPUs: {:?} {:?}\n[log]\n{}",
                k.cpus,
                sh.out.text(),
                session.lock().unwrap(),
                sh.log.text()
            );
            thread::sleep(Duration::from_millis(20));
        }
        let exec = session.lock().unwrap().take().unwrap();
        let log = sh.log.text();
        sh.end();
        let exec = exec.unwrap_or_else(|e| panic!("{} CPUs: {e:?}: {log}", k.cpus));
        assert_eq!(exec.stdout, b"vsock-42\n", "{} CPUs: {log}", k.cpus);
        assert_eq!(resets(&log), 1, "{} CPUs: {log}", k.cpus);
    }
}

#[test]
fn a_reset_under_vsock_net_and_disk_traffic_loses_nothing() {
    let Some(ks) = kernels("base.cpio") else {
        return;
    };
    for k in &ks {
        let dir = TempDir::new();
        let host = dir.0.join("host");
        fs::create_dir(&host).unwrap();
        let big: Vec<u8> = testhttp::img(32 << 20);
        fs::write(host.join("big"), &big).unwrap();
        let want = format!("{:x}", sha2::Sha256::digest(&big));
        let web = Server::files(
            vec![("hello".into(), b"hello from the host\n".to_vec())],
            &[],
        );
        let port = web.origin().rsplit(':').next().unwrap().to_string();
        // The answer waits 2 s, so one reset can land while the request is in flight.
        web.set_delay(Duration::from_secs(2));
        let mount = MountSpec {
            path: "/mnt/host".into(),
            fs: Arc::new(HostDir::new(&host).unwrap()),
            opts: MountOptions::default(),
        };
        let opts = Options {
            net: Some(Net::cli(NetBackendKind::Direct, None)),
            vsock: Some(Vsock {
                mounts: vec![mount],
                ..Vsock::cli()
            }),
            ..real(k, &dir, false)
        };
        let sh = shell(k, opts);
        // The console is not gated: wait for the machine's own mount as an exec does.
        sh.m.exec(&Command::new("true"))
            .unwrap_or_else(|e| panic!("{} CPUs: {e:?}: {}", k.cpus, sh.log.text()));
        let before = sh.resets();
        let (seq, sum, fetch, in_fetch) = thread::scope(|scope| {
            let seq = scope.spawn(|| {
                let cmd = Command::new("seq").args(["1", "200000"]);
                sh.m.exec(&cmd)
            });
            let sum = scope.spawn(|| sh.ask("sha256sum /mnt/host/big | cut -d' ' -f1", LIMIT));
            let fetch = scope.spawn(|| {
                let line = format!(
                    "/usr/lib/kw/net wait; wget -q -O - http://10.0.2.2:{port}/hello && echo fetch-ok-$((6*7))"
                );
                sh.ask(&line, LIMIT)
            });
            // Up to 4 resets, 300 ms apart, while any of the three runs, and one in the fetch.
            let (mut forced, mut in_fetch, mut next) = (0, false, Instant::now());
            while !(seq.is_finished() && sum.is_finished() && fetch.is_finished()) {
                if !in_fetch && web.in_flight() > 0 {
                    sh.force_reset();
                    in_fetch = true;
                } else if forced < 4 && Instant::now() >= next {
                    sh.force_reset();
                    (forced, next) = (forced + 1, Instant::now() + Duration::from_millis(300));
                }
                thread::sleep(Duration::from_millis(20));
            }
            (
                seq.join().unwrap(),
                sum.join().unwrap(),
                fetch.join().unwrap(),
                in_fetch,
            )
        });
        let log = sh.log.text();
        sh.end();
        let seq = seq.unwrap_or_else(|e| panic!("{} CPUs: {e:?}: {log}", k.cpus));
        let numbers: String = (1..=200_000).map(|i| format!("{i}\n")).collect();
        assert!(seq.stdout == numbers.as_bytes(), "{} CPUs: {log}", k.cpus);
        assert_eq!(sum, want, "{} CPUs: {log}", k.cpus);
        assert!(
            fetch.contains("fetch-ok-42"),
            "{} CPUs: {fetch:?} {log}",
            k.cpus
        );
        assert!(in_fetch, "{} CPUs: no reset while the fetch waited", k.cpus);
        let during = resets(&log) - before;
        assert!(during >= 2, "{} CPUs: {during} resets: {log}", k.cpus);
        eprintln!("{} CPUs: {during} resets during the traffic", k.cpus);
    }
}

#[test]
fn reads_of_the_test_server_wait_for_its_delay() {
    let s = Server::new(testhttp::img(4096), &[]);
    s.set_delay(Duration::from_millis(200));
    let addr = s.origin().trim_start_matches("http://").to_string();
    let t = thread::spawn(move || {
        let mut c = std::net::TcpStream::connect(addr).unwrap();
        c.write_all(b"GET /img HTTP/1.1\r\nRange: bytes=0-99\r\n\r\n")
            .unwrap();
        let mut b = Vec::new();
        let _ = c.read_to_end(&mut b);
        b
    });
    s.seen(1);
    assert_eq!(s.in_flight(), 1, "the answer waits");
    let got = t.join().unwrap();
    let text = String::from_utf8_lossy(&got);
    assert!(text.starts_with("HTTP/1.1 206"), "{text:?}");
    let t = Instant::now();
    while s.in_flight() != 0 {
        assert!(t.elapsed() < Duration::from_secs(5), "never counted");
        thread::sleep(Duration::from_millis(5));
    }
}
