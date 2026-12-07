// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A snapshot with a commit and a hold (`SnapshotOptions::{commit, hold}`): the kernel waits at
//! its consistent point while the `snapshot-commit` thread stores the snapshot, then stops there
//! or runs on.

use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use crate::api::{CancelToken, Command, Machine, Pty, PtyOptions};
use crate::console::{Control, Exit};
use crate::cycle::catch_up;
use crate::machine::tests::{Sink, kernel_options, lookup, wat};
use crate::machine::{DataArg, DiskArg, Initrd, Options, Shared};
use crate::snapshot::{HoldDecision, Snapshot, SnapshotError, SnapshotOptions};
use crate::testdir::{SMP_BOOT, TempDir};
use crate::vsock::Vsock;

const MS: Duration = Duration::from_millis(1);
const SEC: Duration = Duration::from_secs(1);
const LIMIT: Duration = Duration::from_secs(180);

type Answer = Result<Arc<Snapshot>, SnapshotError>;

fn stopped() -> Exit {
    Exit {
        code: 0,
        reason: "stopped after a snapshot".into(),
    }
}

fn test_stop() -> Exit {
    Exit {
        code: 124,
        reason: "test".into(),
    }
}

fn gone() -> Exit {
    Exit {
        code: 124,
        reason: "the page went away".into(),
    }
}

fn commit(
    f: impl FnOnce(Arc<Snapshot>, CancelToken) -> Result<(), String> + Send + 'static,
) -> SnapshotOptions {
    SnapshotOptions {
        commit: Some(Box::new(f)),
        ..SnapshotOptions::default()
    }
}

/// A commit that stores nothing, then `hold`.
fn holding(
    hold: impl FnOnce(Arc<Snapshot>, CancelToken) -> HoldDecision + Send + 'static,
) -> SnapshotOptions {
    SnapshotOptions {
        hold: Some(Box::new(hold)),
        ..commit(|_, _| Ok(()))
    }
}

/// A commit that keeps the encoded snapshot in `into`.
fn storing(into: &Arc<Mutex<Option<Vec<u8>>>>) -> SnapshotOptions {
    let into = into.clone();
    commit(move |s, _| {
        *into.lock().unwrap() = Some(s.encode());
        Ok(())
    })
}

fn not_committed(r: Answer) -> (String, bool) {
    match r {
        Err(SnapshotError::NotCommitted { message, timed_out }) => (message, timed_out),
        other => panic!("not a NotCommitted: {other:?}"),
    }
}

#[test]
fn leaving_a_hold_advances_the_clock_by_the_lag() {
    let log = Sink::default();
    let shared = Shared::new(
        Control::new(),
        Box::new(Sink::default()),
        Box::new(log.clone()),
    );
    let at = shared.clock.monotonic_ns();
    assert_eq!(catch_up(&shared, 5 * SEC, 3 * SEC), Some(2 * SEC));
    let moved = shared.clock.monotonic_ns() - at;
    assert!(
        (2_000_000_000..3_000_000_000).contains(&moved),
        "{moved} ns"
    );
    let line = "[host] snapshot: the host's monotonic clock fell 2.0 s behind its wall clock while the kernel waited; the guest's moves on by that\n";
    assert_eq!(log.text(), line);
    // Under 1,000 ms, or a wall clock behind the monotonic one: nothing.
    let at = shared.clock.monotonic_ns();
    assert_eq!(catch_up(&shared, 1500 * MS, SEC), None);
    assert_eq!(catch_up(&shared, SEC, 3 * SEC), None);
    assert!(shared.clock.monotonic_ns() - at < 1_000_000_000);
    assert_eq!(log.text(), line);
}

// A test kernel.

/// `_start` yields in a loop; at bit 8 it clears bits 8 and 11, calls the point and prints
/// `point=0` (or `point=?`), then `after`.
fn tiny_kernel() -> Vec<u8> {
    wat(r#"(module
      (import "env" "memory" (memory 1 65536))
      (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
      (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
      (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
      (import "unkernel" "wasm_snapshot_point" (func $point (param i32 i64 i64 i64) (result i32)))
      (table (export "__indirect_function_table") 1 funcref)
      (global (export "wasm_host_irqs") i32 (i32.const 1024))
      (global (export "_end") i32 (i32.const 4096))
      (data (i32.const 0x1900) "point=0\n")
      (data (i32.const 0x1910) "point=?\n")
      (data (i32.const 0x1920) "after\n")
      (func $say (param $at i32) (param $len i32)
        (i32.store (i32.const 0x1800) (local.get $at))
        (i32.store (i32.const 0x1804) (local.get $len))
        (drop (call $write (i32.const 1) (i32.const 0x1800) (i32.const 1) (i32.const 0x1808))))
      (func (export "kw_resume") unreachable)
      (func (export "ret_from_fork") (param i64 i64) unreachable)
      (func (export "_start")
        (loop $run
          (drop (call $yield))
          (if (i32.and (i32.load (i32.const 1024)) (i32.const 256))
            (then
              (i32.store (i32.const 1024)
                (i32.and (i32.load (i32.const 1024)) (i32.const -2305)))
              (if (i32.eqz (call $point (i32.const 0) (i64.const 0) (i64.const 0) (i64.const 0)))
                (then (call $say (i32.const 0x1900) (i32.const 8)))
                (else (call $say (i32.const 0x1910) (i32.const 8))))
              (call $say (i32.const 0x1920) (i32.const 6))))
          (br $run))))"#)
}

struct Tiny {
    m: Machine,
    ctl: Arc<Control>,
    out: Sink,
    log: Sink,
    _dir: TempDir,
}

/// The test kernel, with a writable (so persistent) disk when `disk`.
fn tiny(disk: bool) -> Tiny {
    let dir = TempDir::new();
    let mut opts = kernel_options(&dir, &tiny_kernel());
    if disk {
        let img = dir.0.join("d.img");
        fs::write(&img, vec![0; 64 << 10]).unwrap();
        opts.disks = vec![DiskArg {
            path: img.to_string_lossy().into_owned(),
            read_only: false,
        }];
    }
    let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
    let l = lookup(&opts);
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let m = Machine::start_in(opts, l, ctl.clone(), o, g)
        .unwrap_or_else(|e| panic!("the machine starts: {e:?}"));
    Tiny {
        m,
        ctl,
        out,
        log,
        _dir: dir,
    }
}

impl Tiny {
    /// Waits up to 10 s for `n` lines `after` in the console output.
    fn afters(&self, n: usize) {
        let t = Instant::now();
        while self.out.text().matches("after\n").count() < n {
            assert!(
                t.elapsed() < 10 * SEC,
                "{:?}; log {:?}",
                self.out.text(),
                self.log.text()
            );
            thread::sleep(10 * MS);
        }
    }
}

#[test]
fn a_test_kernel_runs_on_after_a_commit_fails_or_times_out() {
    let t = tiny(false);
    let r = t.m.snapshot(commit(|_, _| Err("no room".into())));
    let want = "snapshot: not committed (no room); the kernel runs on";
    assert_eq!(not_committed(r), (want.to_string(), false));
    t.afters(1);
    assert!(t.out.text().starts_with("point=0\n"), "{:?}", t.out.text());

    let (text, timed_out) = not_committed(t.m.snapshot(commit(|_, _| panic!("disk on fire"))));
    assert!(!timed_out);
    assert_eq!(
        text,
        "snapshot: not committed (disk on fire); the kernel runs on"
    );
    t.afters(2);

    // Never returns: given up after the timeout, its token cancelled, its thread left.
    let (release, wait) = mpsc::channel::<()>();
    let seen = Arc::new(Mutex::new(None));
    let s = seen.clone();
    let opts = SnapshotOptions {
        commit_timeout: 100 * MS,
        ..commit(move |_, token| {
            let name = thread::current().name().map(String::from);
            *s.lock().unwrap() = Some((token, name));
            let _ = wait.recv();
            Ok(())
        })
    };
    let (text, timed_out) = not_committed(t.m.snapshot(opts));
    assert_eq!(
        text,
        "snapshot: not committed (the commit did not finish within 100 ms); the kernel runs on"
    );
    assert!(timed_out);
    let (token, name) = seen.lock().unwrap().take().expect("the commit ran");
    assert!(token.is_cancelled());
    assert_eq!(name.as_deref(), Some("snapshot-commit"));
    t.afters(3);
    t.m.snapshot(SnapshotOptions::default())
        .expect("it runs on to another snapshot");
    assert_eq!(t.m.stop(test_stop()), test_stop());
    drop(release);
}

#[test]
fn a_test_kernel_stops_once_committed_and_the_answer_comes_first() {
    let t = tiny(false);
    let got = Arc::new(Mutex::new(None));
    let g = got.clone();
    let answer = t
        .ctl
        .request_snapshot(commit(move |s, token| {
            *g.lock().unwrap() = Some((s, token));
            Ok(())
        }))
        .expect("asked");
    assert_eq!(t.m.wait(), stopped(), "{}", t.log.text());
    let snap = match answer.take(Some(Duration::ZERO)) {
        Some(Ok(Ok(s))) => s,
        other => panic!("no answer before the exit: {other:?}"),
    };
    let (given, token) = got.lock().unwrap().take().expect("committed");
    assert!(Arc::ptr_eq(&snap, &given));
    assert!(!token.is_cancelled());
    assert!(!t.out.text().contains("point="), "{:?}", t.out.text());
}

#[test]
fn a_test_kernel_held_continues_or_stops() {
    // Continue: sync answers at once (the disk is persistent), and another snapshot is refused.
    let t = tiny(true);
    let (ctl, m) = (t.ctl.clone(), t.m.clone());
    let during = Arc::new(Mutex::new(None));
    let d = during.clone();
    let snap = t.m.snapshot(holding(move |_, token| {
        let at = Instant::now();
        let sync = ctl.sync(2 * SEC);
        let second = m.snapshot(SnapshotOptions::default()).err();
        *d.lock().unwrap() = Some((sync, at.elapsed(), second, token));
        HoldDecision::Continue
    }));
    assert!(snap.is_ok(), "{snap:?}");
    t.afters(1);
    let (sync, took, second, token) = during.lock().unwrap().take().expect("held");
    assert!(sync.is_ok() && took < SEC, "{sync:?} after {took:?}");
    let busy = SnapshotError::Failed("snapshot: one is in progress".into());
    assert_eq!(second, Some(busy));
    assert!(!token.is_cancelled());

    // A panic is a stop, with Node's line.
    let snap = t.m.snapshot(holding(|_, _| panic!("no decision")));
    assert!(snap.is_ok(), "{snap:?}");
    assert_eq!(t.m.wait(), stopped());
    let line = "[host] snapshot: the hold failed (no decision); stopping at the snapshot\n";
    assert!(t.log.text().contains(line), "{:?}", t.log.text());
    assert_eq!(t.out.text().matches("after\n").count(), 1);

    // Stop.
    let t = tiny(false);
    let snap = t.m.snapshot(holding(|_, _| HoldDecision::Stop));
    assert!(snap.is_ok(), "{snap:?}");
    assert_eq!(t.m.wait(), stopped());
    assert!(!t.out.text().contains("point="), "{:?}", t.out.text());
}

#[test]
fn a_test_kernel_stopped_while_held_or_committing_ends_with_the_stop() {
    // During the hold: the snapshot is Ok and the hold's token cancelled.
    let t = tiny(false);
    let (tx, rx) = mpsc::channel();
    let (release, wait) = mpsc::channel::<()>();
    let m = t.m.clone();
    let asking = thread::spawn(move || {
        m.snapshot(holding(move |_, token| {
            let _ = tx.send(token);
            let _ = wait.recv();
            HoldDecision::Continue
        }))
    });
    let token = rx.recv_timeout(10 * SEC).expect("held");
    assert!(!token.is_cancelled());
    let at = Instant::now();
    assert_eq!(t.m.stop(gone()), gone());
    assert!(at.elapsed() < 5 * SEC, "{:?}", at.elapsed());
    assert!(token.is_cancelled());
    let snap = asking.join().unwrap();
    assert!(snap.is_ok(), "{snap:?}");
    assert!(!t.out.text().contains("point="), "{:?}", t.out.text());
    drop(release);

    // During the commit: not committed, and the text says the kernel has ended.
    let t = tiny(false);
    let (tx, rx) = mpsc::channel();
    let (release, wait) = mpsc::channel::<()>();
    let m = t.m.clone();
    let asking = thread::spawn(move || {
        m.snapshot(commit(move |_, token| {
            let _ = tx.send(token);
            let _ = wait.recv();
            Ok(())
        }))
    });
    let token = rx.recv_timeout(10 * SEC).expect("committing");
    assert_eq!(t.m.stop(gone()), gone());
    assert!(token.is_cancelled());
    let want = "snapshot: not committed (the commit did not finish before the stop); the kernel has ended (the page went away)";
    assert_eq!(not_committed(asking.join().unwrap()), (want.into(), false));
    assert!(!t.out.text().contains("point="), "{:?}", t.out.text());
    drop(release);
}

// The real kernel.

fn var(name: &str) -> Option<PathBuf> {
    let v = std::env::var_os(name);
    if v.is_none() {
        eprintln!("skipped: set {name}");
    }
    v.map(PathBuf::from)
}

/// A machine on a real kernel; `ask` runs a command in its console shell.
struct Vm {
    m: Machine,
    ctl: Arc<Control>,
    out: Sink,
    log: Sink,
    opts: Options,
    asked: AtomicU32,
}

impl Vm {
    fn start(opts: Options) -> Vm {
        let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
        let l = lookup(&opts);
        let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
        let m = Machine::start_in(opts.clone(), l, ctl.clone(), o, g)
            .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
        Vm {
            m,
            ctl,
            out,
            log,
            opts,
            asked: AtomicU32::new(0),
        }
    }

    /// `UNKERNEL_TEST_KERNEL` on 1 CPU with a data disk at /data (in `dir`), its shell up with
    /// `X=kept`, a counter in /tmp/n every 20 ms and /data/one written and synced.
    fn boot(dir: &TempDir, vsock: bool) -> Option<Vm> {
        let k = var("UNKERNEL_TEST_KERNEL")?;
        let vm = Vm::start(Options {
            kernel: Some(k),
            cache_dir: Some(dir.cache()),
            cwd: dir.0.clone(),
            data: Some(DataArg {
                file: dir.0.join("data.img"),
                template: None,
            }),
            vsock: vsock.then(Vsock::closed),
            cpus: 1,
            ..Options::default()
        });
        vm.type_until("echo ready-$((6*7))\n", "ready-42");
        let counter = "(i=0; while :; do i=$((i+1)); echo $i > /tmp/n; usleep 20000; done) &";
        let line = format!("X=kept; {counter} echo one > /data/one; sync; echo armed-$((6*7))\n");
        vm.ctl.push_input(line.as_bytes());
        vm.wait_for("armed-42");
        Some(vm)
    }

    /// A machine restoring `snap` with this one's options (its data disk).
    fn restore(&self, snap: Snapshot) -> Vm {
        Vm::start(Options {
            restore: Some(Arc::new(snap)),
            cpus: 0,
            ..self.opts.clone()
        })
    }

    fn wait_for(&self, want: &str) {
        let t = Instant::now();
        while !self.out.text().contains(want) {
            assert!(
                t.elapsed() < LIMIT,
                "no {want:?}: {:?} {}",
                self.out.text(),
                self.log.text()
            );
            thread::sleep(20 * MS);
        }
    }

    /// Types `line` every 500 ms until `want` is in the output.
    fn type_until(&self, line: &str, want: &str) {
        let t = Instant::now();
        while !self.out.text().contains(want) {
            assert!(t.elapsed() < LIMIT, "no {want:?}: {:?}", self.out.text());
            self.ctl.push_input(line.as_bytes());
            thread::sleep(500 * MS);
        }
    }

    /// What `cmd` prints, between marks the typed line's echo lacks; typed again every 5 s.
    fn ask(&self, cmd: &str) -> String {
        let k = self.asked.fetch_add(1, Ordering::Relaxed) + 1;
        let (open, close) = (format!("Q{}Q", 2 * k), format!("Z{}Z", 3 * k));
        let line = format!("echo Q$((2*{k}))Q$({cmd})Z$((3*{k}))Z\n");
        let t = Instant::now();
        let mut typed = None::<Instant>;
        loop {
            let text = self.out.text();
            let got = text.split(&open).skip(1).find_map(|p| p.split_once(&close));
            if let Some((v, _)) = got {
                return v.to_string();
            }
            assert!(
                t.elapsed() < LIMIT,
                "no answer to {cmd:?}: {text:?} {}",
                self.log.text()
            );
            if typed.is_none_or(|at| at.elapsed() >= 5 * SEC) {
                self.ctl.push_input(line.as_bytes());
                typed = Some(Instant::now());
            }
            thread::sleep(20 * MS);
        }
    }

    fn number<T: std::str::FromStr>(&self, cmd: &str) -> T {
        // A read may come between the writer's truncate and its write.
        for _ in 0..20 {
            if let Ok(v) = self.ask(cmd).trim().parse() {
                return v;
            }
            thread::sleep(20 * MS);
        }
        panic!("no number from {cmd:?}: {:?}", self.out.text());
    }

    fn counter(&self) -> u64 {
        self.number("cat /tmp/n")
    }

    fn uptime(&self) -> f64 {
        self.number("cut -d' ' -f1 /proc/uptime")
    }

    /// The background counter goes on.
    fn runs_on(&self) {
        let n = self.counter();
        thread::sleep(300 * MS);
        let later = self.counter();
        assert!(later > n, "the counter stays at {n}");
    }

    fn end(&self) {
        assert_eq!(self.m.stop(test_stop()), test_stop(), "{}", self.log.text());
    }
}

#[test]
fn a_rejected_commit_runs_on() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let (u1, h1) = (vm.uptime(), Instant::now());
    let wait = SEC;
    let r = vm.m.snapshot(commit(move |_, _| {
        thread::sleep(wait);
        Err("no room".into())
    }));
    let want = "snapshot: not committed (no room); the kernel runs on";
    assert_eq!(not_committed(r), (want.into(), false));
    let (u2, h2) = (vm.uptime(), h1.elapsed().as_secs_f64());
    eprintln!(
        "clock: guest uptime +{:.2} s over {h2:.2} s on the host",
        u2 - u1
    );
    assert!(
        u2 - u1 >= wait.as_secs_f64() - 0.05 && u2 - u1 <= h2 + 0.5,
        "guest uptime +{:.2} s over {h2:.2} s on the host, a {wait:?} wait in it",
        u2 - u1
    );
    vm.runs_on();
    assert_eq!(vm.ask("cat /data/one"), "one");
    vm.end();
}

#[test]
fn a_panicking_commit_runs_on() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let (text, timed_out) = not_committed(vm.m.snapshot(commit(|_, _| panic!("disk on fire"))));
    assert!(
        text.contains("not committed (") && text.contains("disk on fire"),
        "{text}"
    );
    assert!(!timed_out);
    vm.runs_on();
    vm.end();
}

#[test]
fn a_commit_that_never_returns_times_out_and_the_kernel_runs_on() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let (release, wait) = mpsc::channel::<()>();
    let seen = Arc::new(Mutex::new(None));
    let s = seen.clone();
    let opts = SnapshotOptions {
        commit_timeout: 300 * MS,
        ..commit(move |_, token| {
            let name = thread::current().name().map(String::from);
            *s.lock().unwrap() = Some((token, name));
            let _ = wait.recv();
            Ok(())
        })
    };
    let (text, timed_out) = not_committed(vm.m.snapshot(opts));
    let want =
        "snapshot: not committed (the commit did not finish within 300 ms); the kernel runs on";
    assert_eq!((text.as_str(), timed_out), (want, true));
    let (token, name) = seen.lock().unwrap().take().expect("the commit ran");
    assert!(token.is_cancelled());
    assert_eq!(name.as_deref(), Some("snapshot-commit"));
    vm.runs_on();
    // The commit thread still waits; the machine ends all the same.
    let at = Instant::now();
    vm.end();
    assert!(at.elapsed() < 10 * SEC, "{:?}", at.elapsed());
    drop(release);
}

#[test]
fn a_committed_snapshot_stops_the_machine() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let bytes = Arc::new(Mutex::new(None));
    let snap = vm.m.snapshot(storing(&bytes)).expect("committed");
    assert_eq!(vm.m.wait(), stopped(), "{}", vm.log.text());
    let stored = bytes.lock().unwrap().take().expect("stored");
    let back = Snapshot::decode(&stored).expect("it decodes");
    assert_eq!(back.disks().len(), 1);
    assert_eq!(back.disks(), snap.disks());
    // The data disk's generation is the snapshot's: the restore takes it.
    let vm2 = vm.restore(back);
    assert_eq!(vm2.ask("echo got-$X-$(cat /data/one)"), "got-kept-one");
    vm2.runs_on();
    vm2.end();
}

#[test]
fn a_second_snapshot_during_a_commit_is_refused() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let m = vm.m.clone();
    let second = Arc::new(Mutex::new(None));
    let s = second.clone();
    let r = vm.m.snapshot(commit(move |_, _| {
        *s.lock().unwrap() = Some(m.snapshot(SnapshotOptions::default()).err());
        Err("asked again".into())
    }));
    let want = "snapshot: not committed (asked again); the kernel runs on";
    assert_eq!(not_committed(r), (want.into(), false));
    let busy = SnapshotError::Failed("snapshot: one is in progress".into());
    assert_eq!(second.lock().unwrap().take(), Some(Some(busy)));
    vm.runs_on();
    vm.end();
}

#[test]
fn sync_during_a_hold_answers_at_once() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let ctl = vm.ctl.clone();
    let got = Arc::new(Mutex::new(None));
    let g = got.clone();
    let snap = vm.m.snapshot(holding(move |_, _| {
        let at = Instant::now();
        let sync = ctl.sync(3 * SEC);
        *g.lock().unwrap() = Some((sync, at.elapsed()));
        HoldDecision::Continue
    }));
    assert!(snap.is_ok(), "{snap:?}");
    let (sync, took) = got.lock().unwrap().take().expect("held");
    assert!(sync.is_ok() && took < SEC, "{sync:?} after {took:?}");
    vm.runs_on();
    vm.end();
}

/// Retries a snapshot that vsock packets in flight refuse, as Node's test does.
fn quietly(m: &Machine, mut opts: impl FnMut() -> SnapshotOptions) -> Answer {
    for _ in 0..40 {
        match m.snapshot(opts()) {
            Err(SnapshotError::Failed(t)) if t.contains("in flight") => thread::sleep(50 * MS),
            r => return r,
        }
    }
    m.snapshot(opts())
}

fn type_in(p: &mut Pty, line: &str) {
    let w = p.writer.as_mut().expect("the writer");
    w.write_all(line.as_bytes()).expect("the write");
}

fn read_until(p: &mut Pty, want: &str) {
    let r = p.reader.as_mut().expect("the reader");
    let (t, mut got, mut buf) = (Instant::now(), Vec::new(), [0u8; 4096]);
    while !String::from_utf8_lossy(&got).contains(want) {
        let left = (60 * SEC).saturating_sub(t.elapsed());
        assert!(
            !left.is_zero(),
            "no {want:?}: {:?}",
            String::from_utf8_lossy(&got)
        );
        r.set_timeout(Some(left));
        match r.read(&mut buf) {
            Ok(0) => panic!("the pty ended before {want:?}"),
            Ok(n) => got.extend_from_slice(&buf[..n]),
            Err(e) => panic!("{want:?}: {e}"),
        }
    }
}

#[test]
fn a_hold_that_continues_runs_on_with_its_sessions() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, true) else {
        return;
    };
    let detachable = PtyOptions {
        detachable: true,
        ..PtyOptions::default()
    };
    let mut d =
        vm.m.spawn_pty(&Command::shell(), &detachable)
            .expect("pty d");
    let mut p =
        vm.m.spawn_pty(&Command::shell(), &PtyOptions::default())
            .expect("pty p");
    assert!(d.session_id().is_some());
    type_in(&mut d, "Y=det; echo d-ready-$((2+2))\n");
    type_in(&mut p, "Z=plain; echo p-ready-$((3+3))\n");
    read_until(&mut d, "d-ready-4");
    read_until(&mut p, "p-ready-6");
    let n = vm.counter();
    // Held until the test says go on; what is typed meanwhile waits for the kernel.
    let (held, is_held) = mpsc::channel::<()>();
    let (go, go_on) = mpsc::channel::<()>();
    let go_on = Arc::new(Mutex::new(go_on));
    let m = vm.m.clone();
    let asking = thread::spawn(move || {
        quietly(&m, || {
            let (held, go_on) = (held.clone(), go_on.clone());
            holding(move |_, _| {
                let _ = held.send(());
                let _ = go_on.lock().unwrap().recv();
                HoldDecision::Continue
            })
        })
    });
    is_held.recv_timeout(LIMIT).expect("held");
    vm.ctl.push_input(b"echo typed-$((40+2))\n");
    type_in(&mut d, "echo det-typed-$((50+5))\n");
    thread::sleep(SEC);
    assert!(!vm.out.text().contains("typed-42"), "{:?}", vm.out.text());
    go.send(()).unwrap();
    let r = asking.join().unwrap();
    assert!(r.is_ok(), "{r:?}");
    vm.wait_for("typed-42");
    read_until(&mut d, "det-typed-55");
    type_in(&mut d, "echo det-$Y-$((1+1))\n");
    type_in(&mut p, "echo plain-$Z-$((2+1))\n");
    read_until(&mut d, "det-det-2");
    read_until(&mut p, "plain-plain-3");
    assert!(d.try_wait().is_none() && p.try_wait().is_none());
    assert!(vm.counter() > n);
    vm.runs_on();
    assert_eq!(vm.ask("echo $X"), "kept");
    vm.end();
}

#[test]
fn a_hold_that_stops_restores_from_the_committed_snapshot() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let bytes = Arc::new(Mutex::new(None));
    let opts = SnapshotOptions {
        hold: Some(Box::new(|_, _| {
            thread::sleep(500 * MS);
            HoldDecision::Stop
        })),
        ..storing(&bytes)
    };
    let snap = vm.m.snapshot(opts).expect("the snapshot");
    assert_eq!(vm.m.wait(), stopped(), "{}", vm.log.text());
    let stored = bytes.lock().unwrap().take().expect("stored");
    let back = Snapshot::decode(&stored).expect("it decodes");
    assert_eq!(back.disks(), snap.disks());
    let vm2 = vm.restore(back);
    assert_eq!(vm2.ask("echo back-$X-$(cat /data/one)"), "back-kept-one");
    vm2.runs_on();
    vm2.end();
}

#[test]
fn a_stop_during_a_hold_cancels_it_and_ends_the_machine() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let (tx, rx) = mpsc::channel();
    let (release, wait) = mpsc::channel::<()>();
    let m = vm.m.clone();
    let asking = thread::spawn(move || {
        m.snapshot(holding(move |_, token| {
            let _ = tx.send(token);
            let _ = wait.recv();
            HoldDecision::Continue
        }))
    });
    let token = rx.recv_timeout(LIMIT).expect("held");
    assert!(!token.is_cancelled());
    let at = Instant::now();
    assert_eq!(vm.m.stop(gone()), gone(), "{}", vm.log.text());
    assert!(at.elapsed() < 10 * SEC, "{:?}", at.elapsed());
    assert!(token.is_cancelled());
    let snap = asking.join().unwrap();
    assert!(snap.is_ok_and(|s| s.memory_bytes() > 0));
    drop(release);
}

#[test]
fn the_snapshot_is_delivered_before_the_exit_it_causes() {
    let dir = TempDir::new();
    let Some(vm) = Vm::boot(&dir, false) else {
        return;
    };
    let answer = vm
        .ctl
        .request_snapshot(commit(|_, _| Ok(())))
        .expect("asked");
    assert_eq!(vm.m.wait(), stopped(), "{}", vm.log.text());
    match answer.take(Some(Duration::ZERO)) {
        Some(Ok(Ok(s))) => assert!(s.memory_bytes() > 0),
        other => panic!("no answer when the machine had ended: {other:?}"),
    }
}

#[test]
fn a_held_smp_machine_continues_on_every_cpu() {
    let (Some(k), Some(smp)) = (var("UNKERNEL_TEST_KERNEL"), var("UNKERNEL_TEST_SMP_KERNEL"))
    else {
        return;
    };
    let initrd = k.parent().and_then(Path::parent).unwrap();
    let dir = TempDir::new();
    let vm = Vm::start(Options {
        kernel: Some(smp),
        initrd: Initrd::File(initrd.join("initramfs").join("base.cpio")),
        append: Some(format!("console=hvc0 rdinit=/init{SMP_BOOT}")),
        cache_dir: Some(dir.cache()),
        vsock: None,
        cpus: 2,
        ..Options::default()
    });
    assert_eq!(vm.m.cpus(), 2);
    vm.type_until("echo ready-$((6*7))\n", "ready-42");
    // A counter pinned to each CPU (busybox has no taskset: a cpuset cgroup each).
    let busy = |cpu: u32| {
        format!(
            "sh -c 'mkdir -p /mnt/c{cpu}; echo {cpu} > /mnt/c{cpu}/cpuset.cpus; echo $$ > /mnt/c{cpu}/cgroup.procs; n=0; while :; do n=$((n+1)); [ $((n % 50)) = 0 ] && echo $n > /tmp/c{cpu}.t && mv /tmp/c{cpu}.t /tmp/c{cpu}; done' &"
        )
    };
    let line = format!(
        "mkdir -p /mnt; mount -t cgroup2 none /mnt; echo +cpuset > /mnt/cgroup.subtree_control; {} {} echo armed-$((6*7))\n",
        busy(0),
        busy(1)
    );
    vm.ctl.push_input(line.as_bytes());
    vm.wait_for("armed-42");
    let counters = || -> (u64, u64) {
        for _ in 0..100 {
            let v: Vec<u64> = vm
                .ask("cat /tmp/c0 /tmp/c1")
                .split_whitespace()
                .filter_map(|w| w.parse().ok())
                .collect();
            if let [a, b] = v[..] {
                return (a, b);
            }
            thread::sleep(100 * MS);
        }
        panic!("no counters: {:?}", vm.out.text());
    };
    let grows = |what: &str| {
        let a = counters();
        thread::sleep(500 * MS);
        let b = counters();
        assert!(b.0 > a.0 && b.1 > a.1, "{what}: {a:?} -> {b:?}");
        b
    };
    let before = grows("before");
    let snap = vm.m.snapshot(holding(|_, _| {
        thread::sleep(SEC);
        HoldDecision::Continue
    }));
    assert_eq!(snap.map(|s| s.cpus()), Ok(2), "{}", vm.log.text());
    let after = grows("after the hold");
    assert!(after.0 > before.0 && after.1 > before.1);
    vm.end();
}
