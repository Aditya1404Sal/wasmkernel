// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A snapshot's cycle on CPU 0: the request, its raise in word 0, and the kernel's consistent
//! point (`wasm_snapshot_point`), where the host checks the devices, seals the disks and copies
//! the memory. A snapshot the machine stops at puts every CPU in discard mode.

use std::sync::Arc;
use std::sync::atomic::Ordering;

use serde_json::{Map, Value, json};
use wasmtime::Caller;

use crate::console::{Exit, ended_before_the_point};
use crate::cpu::{self, HostState};
use crate::mem::GuestMem;
use crate::snapshot::{
    self, DeviceStates, Snapshot, SnapshotError, SnapshotOptions, TtySession, WASM_IRQ_DROP_CACHES,
    WASM_IRQ_SNAPSHOT,
};
use crate::stream::{Completer, Waiter, oneshot};

const EBUSY: i32 = 16;
/// The bytes of the blocker's name the point reads, as Node's `cstr(blocker, 64)`.
const BLOCKER_MAX: usize = 64;

/// What a snapshot call waits for.
pub(crate) type Answer = Result<Arc<Snapshot>, SnapshotError>;

/// One `Control::snapshot` call: its options and its answer.
pub(crate) struct Request {
    pub(crate) opts: SnapshotOptions,
    done: Completer<Answer>,
}

impl Request {
    pub(crate) fn new(opts: SnapshotOptions) -> (Request, Waiter<Answer>) {
        let (done, answer) = oneshot();
        (Request { opts, done }, answer)
    }

    pub(crate) fn fail(self, text: String) {
        self.done.complete(Err(SnapshotError::Failed(text)));
    }
}

/// The cycle CPU 0 raised.
#[allow(dead_code)] // Reset: used by the JIT reset
pub(crate) enum Kind {
    User(Request),
    Reset,
}

/// CPU 0's part of the cycle.
#[derive(Default)]
pub(crate) struct Cycle {
    raised: Option<Kind>,
    /// The kernel's build: its `linux_banner`, trimmed; "" without that export.
    pub(crate) fingerprint: String,
}

/// Answers `req`; the snapshot in progress ends first, so its caller may ask for another.
fn finish(h: &HostState, req: Request, answer: Answer) {
    h.shared.control.snapshot_ended();
    req.done.complete(answer);
}

fn failed(text: String) -> Answer {
    Err(SnapshotError::Failed(text))
}

/// Raises a queued request in word 0 (bit 8, and bit 11 to drop the caches); from
/// `device_irqs`, on CPU 0. A kernel that cannot resume, or a disk without a snapshot
/// identity, refuses it before the guest sees it, as Node's `snapshot()` does.
pub(crate) fn raise(c: &mut Caller<'_, HostState>) {
    if c.data().cycle.raised.is_some() {
        return;
    }
    let Some(req) = c.data().shared.control.take_snapshot_request() else {
        return;
    };
    let (m, h) = cpu::guest(c);
    if !h.can_resume {
        let text = "snapshot: this kernel cannot resume one (no kw_resume)";
        return finish(h, req, failed(text.into()));
    }
    for (i, state) in h.block.states().into_iter().enumerate() {
        if let Err(why) = state {
            let text = format!("snapshot: disk {}: {why}", snapshot::disk_letter(i));
            return finish(h, req, failed(text));
        }
    }
    let o = &req.opts;
    let drop_caches = o.drop_caches.unwrap_or(o.stop || o.commit.is_some());
    let bits = WASM_IRQ_SNAPSHOT | if drop_caches { WASM_IRQ_DROP_CACHES } else { 0 };
    cpu::set_irqs(&m, h.irqs, bits, 0);
    h.cycle.raised = Some(Kind::User(req));
}

/// What the guest channel adds to a snapshot: the host file systems' state and the ttys.
#[derive(Default)]
struct ChanSave {
    mounts: Option<Value>,
    ttys: Vec<TtySession>,
}

/// The guest channel's part, or why it cannot be saved now. The channel thread is not asked
/// yet, so a machine with vsock saves the device's own values only.
fn channel_state(_h: &HostState) -> Result<ChanSave, String> {
    Ok(ChanSave::default())
}

/// `wasm_snapshot_point(result, blocker, free_map, free_bits)`, on CPU 0: the end of a cycle.
/// At the consistent point (result 0) the devices must be idle; then the disks are sealed and
/// the used memory copied. A stop puts the machine in discard mode before the answer.
pub(crate) fn snapshot_point(
    mut c: Caller<'_, HostState>,
    result: i32,
    blocker: i64,
    free_map: i64,
    free_bits: i64,
) -> i32 {
    let (m, h) = cpu::guest(&mut c);
    if h.discarding() {
        return -EBUSY;
    }
    let Some(Kind::User(req)) = h.cycle.raised.take() else {
        return -EBUSY;
    };
    if result != 0 {
        let who = c_string(&m, blocker as u64, BLOCKER_MAX);
        let mut text = format!("snapshot: errno {}", -i64::from(result));
        if !who.is_empty() && who != "-" {
            text += &format!(", {who} did not park");
        }
        finish(h, req, failed(text));
        return 0;
    }
    let chan = channel_state(h);
    let shm = h.shm.state();
    let vsock = match (h.vsock.rx_len() != 0, &chan) {
        (true, _) => Some("vsock packets".to_string()),
        (false, Err(why)) => Some(why.clone()),
        (false, Ok(_)) => None,
    };
    let shm_busy = h.shm.busy() || matches!(shm, Some(Err(_)));
    let busy: Vec<String> = [
        h.block.busy().then(|| "block requests".to_string()),
        h.net.rx_pending().then(|| "network frames".to_string()),
        vsock,
        shm_busy.then(|| "shm requests".to_string()),
    ]
    .into_iter()
    .flatten()
    .collect();
    if !busy.is_empty() {
        finish(
            h,
            req,
            failed(format!("snapshot: {} in flight", busy.join(", "))),
        );
        return -EBUSY;
    }
    let disks = match h.block.seal() {
        Ok(disks) => disks,
        Err(why) => {
            finish(h, req, failed(format!("snapshot: {why}")));
            return -EBUSY;
        }
    };
    let chan = chan.unwrap_or_default();
    let map = free_pages(&m, free_map as u64, free_bits as u64);
    let (memory, free_bytes) = snapshot::copy_memory(&m, map, free_bits as u64);
    let control = &h.shared.control;
    let snap = Snapshot {
        fingerprint: h.cycle.fingerprint.clone(),
        cpus: h.smp.as_ref().map_or(1, |s| s.cpus()),
        free_bytes,
        monotonic_ms: h.shared.clock.monotonic_ms(),
        console_size: control.size_word(),
        input: control.queued_input(),
        disks,
        devices: device_states(h, chan.mounts, shm),
        ttys: chan.ttys,
        memory,
    };
    if req.opts.stop {
        stop_here(h);
    }
    finish(h, req, Ok(Arc::new(snap)));
    0
}

/// The machine stops at this snapshot: discard mode, then the stop, recorded as the exit.
fn stop_here(h: &mut HostState) {
    h.shared.discard.store(true, Ordering::Relaxed);
    let exit = Exit {
        code: 0,
        reason: "stopped after a snapshot".into(),
    };
    h.shared.control.stop(exit.clone());
    h.end_with(exit);
}

/// Node's free map: `ceil(bits / 8)` bytes at `at`, cut at the memory's end; None without bits.
fn free_pages<'a>(m: &'a GuestMem, at: u64, bits: u64) -> Option<&'a [u8]> {
    if bits == 0 {
        return None;
    }
    let len = bits.div_ceil(8).min(m.len().saturating_sub(at));
    m.get(at, len).ok()
}

/// The device states in Node's shape: a key per device the machine has, null before its
/// driver's init.
fn device_states(
    h: &HostState,
    mounts: Option<Value>,
    shm: Option<Result<Value, String>>,
) -> DeviceStates {
    let mut d = Map::new();
    if let Some(mut vsock) = h.vsock.state() {
        if let (Some(mounts), Some(o)) = (mounts, vsock.as_object_mut()) {
            o.insert("mounts".into(), mounts);
        }
        d.insert("vsock".into(), vsock);
    }
    if let Some(Ok(shm)) = shm {
        d.insert("shm".into(), shm);
    }
    if h.net.present() {
        let mac = h
            .net
            .state()
            .map_or(Value::Null, |mac| json!({ "mac": mac }));
        d.insert("network".into(), mac);
    }
    DeviceStates(d)
}

/// The machine ended with `exit`: a raised request fails with Node's text.
pub(crate) fn ended(h: &mut HostState, exit: &Exit) {
    if let Some(Kind::User(req)) = h.cycle.raised.take() {
        finish(h, req, failed(ended_before_the_point(&exit.reason)));
    }
}

/// The C string at `at`: at most `max` bytes, cut at the memory's end; "" outside memory.
pub(crate) fn c_string(m: &GuestMem, at: u64, max: usize) -> String {
    let len = (max as u64).min(m.len().saturating_sub(at));
    let Ok(b) = m.get(at, len) else {
        return String::new();
    };
    let end = b.iter().position(|&x| x == 0).unwrap_or(b.len());
    String::from_utf8_lossy(&b[..end]).into_owned()
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::thread;
    use std::time::{Duration, Instant};

    use sha2::Digest;

    use super::*;
    use crate::api::Machine;
    use crate::console::Control;
    use crate::machine::tests::{Sink, kernel_options, lookup, wat};
    use crate::machine::{DiskArg, Options};
    use crate::net::{Net, NetBackendKind};
    use crate::netloop::Probe;
    use crate::netpolicy::Policy;
    use crate::netstack::{DEFAULT_MAC, GATEWAY};
    use crate::nettest;
    use crate::testdir::TempDir;
    use crate::testhttp::{self, Reply, Server};

    const MIB: u64 = 1 << 20;
    const KW_RESUME: &str = r#"(func (export "kw_resume") unreachable)"#;
    /// Calls the point, prints its answer, then `after`.
    const POINT: &str = "(call $answer (call $snap)) (call $say (i32.const 0x1930) (i32.const 6))";
    /// Prints `drop` when word 0 had bit 11 with bit 8, else `nodrop`.
    const SAY_DROP: &str = r#"
        (if (i32.and (i32.load (i32.const 0x1814)) (i32.const 2048))
          (then (call $say (i32.const 0x1940) (i32.const 5)))
          (else (call $say (i32.const 0x1950) (i32.const 7))))"#;
    const SAY_BIT8: &str = "(call $say (i32.const 0x1960) (i32.const 5))";
    const SAY_BIT8_POINT: &str =
        "(call $say (i32.const 0x1960) (i32.const 5)) (call $answer (call $snap))";
    const SUBMIT: &str =
        r#"(import "unkernel" "wasm_driver_block_submit" (func $submit (param i64) (result i32)))"#;
    /// Writes a `struct kwblk_req` of one segment at 0x2000 and submits it.
    const REQ: &str = r#"
        (func $req (param $op i32) (param $sector i64) (param $bytes i64) (param $buf i64)
          (result i32)
          (i32.store (i32.const 0x2000) (i32.const 0))
          (i32.store (i32.const 0x2004) (local.get $op))
          (i64.store (i32.const 0x2008) (local.get $sector))
          (i64.store (i32.const 0x2010) (local.get $bytes))
          (i32.store (i32.const 0x2018) (i32.const 1))
          (i32.store (i32.const 0x201c) (i32.const 0x5a5a5a5a))
          (i64.store (i32.const 0x2020) (local.get $buf))
          (i64.store (i32.const 0x2028) (local.get $bytes))
          (call $submit (i64.const 0x2000)))"#;
    /// 512 bytes of 0xa5 to sector 2 of disk 0.
    const WRITE_SECTOR_2: &str = r#"
        (memory.fill (i32.const 0x4000) (i32.const 0xa5) (i32.const 512))
        (drop (call $req (i32.const 1) (i64.const 2) (i64.const 512) (i64.const 0x4000)))"#;
    /// A read of chunk 1 of disk 0 that must wait (else exit 11).
    const PENDING_READ: &str = r#"
        (if (i32.ne (call $req (i32.const 0) (i64.const 512) (i64.const 4096) (i64.const 0x3000))
                    (i32.const 1))
          (then (call $exit (i32.const 11))))"#;
    const NET: &str = r#"(import "unkernel" "wasm_driver_net_init" (func $net_init (param i64) (result i64)))
        (import "unkernel" "wasm_driver_net_send" (func $net_send (param i64 i64) (result i64)))"#;
    /// Starts the network (else exit 9), sends the ARP request at 0x2800 and yields until bit 2:
    /// the reply waits in the queue.
    const FRAME_QUEUED: &str = r#"
        (if (i64.ne (call $net_init (i64.const 0x1000)) (i64.const 0))
          (then (call $exit (i32.const 9))))
        (drop (call $net_send (i64.const 0x2800) (i64.const 42)))
        (block $up
          (loop $wait
            (br_if $up (i32.and (i32.load (i32.const 1024)) (i32.const 4)))
            (drop (call $yield))
            (br $wait)))"#;
    const POLL: &str = r#"(import "wasi_snapshot_preview1" "poll_oneoff" (func $poll (param i32 i32 i32 i32) (result i32)))"#;
    /// Idles 30 s at a time until bit 8 is up.
    const IDLE_UNTIL_BIT8: &str = r#"
        (block $up
          (loop $idle
            (br_if $up (i32.and (i32.load (i32.const 1024)) (i32.const 256)))
            (i32.store (i32.const 16) (i32.const 1))
            (i64.store (i32.const 24) (i64.const 30000000000))
            (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
            (br $idle)))"#;

    /// A test kernel: `_start` runs `setup`, then calls `sched_yield` in a loop. When word 0 has
    /// bit 8 it keeps the word at 0x1814, clears bits 8 and 11, and runs `at_bit8`. `$snap`
    /// calls the point with result 0; `$answer` keeps an answer at 0x1810 and prints `point=0`,
    /// `point=-16` or `point=?`; `$say` prints a string. `defs` are more definitions.
    fn kernel(imports: &str, defs: &str, setup: &str, at_bit8: &str) -> Vec<u8> {
        wat(&format!(
            r#"(module
              (import "env" "memory" (memory 1 65536))
              (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
              (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
              (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
              (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
              (import "unkernel" "wasm_snapshot_point" (func $point (param i32 i64 i64 i64) (result i32)))
              {imports}
              (table (export "__indirect_function_table") 1 funcref)
              (global (export "wasm_host_irqs") i32 (i32.const 1024))
              (global (export "_end") i32 (i32.const 4096))
              (data (i32.const 0x1900) "point=0\n")
              (data (i32.const 0x1910) "point=-16\n")
              (data (i32.const 0x1920) "point=?\n")
              (data (i32.const 0x1930) "after\n")
              (data (i32.const 0x1940) "drop\n")
              (data (i32.const 0x1950) "nodrop\n")
              (data (i32.const 0x1960) "bit8\n")
              (data (i32.const 0x1970) "kwfoo\00")
              (data (i32.const 0x1978) "-\00")
              (func $say (param $at i32) (param $len i32)
                (i32.store (i32.const 0x1800) (local.get $at))
                (i32.store (i32.const 0x1804) (local.get $len))
                (drop (call $write (i32.const 1) (i32.const 0x1800) (i32.const 1) (i32.const 0x1808))))
              (func $answer (param $r i32)
                (i32.store (i32.const 0x1810) (local.get $r))
                (if (i32.eqz (local.get $r))
                  (then (call $say (i32.const 0x1900) (i32.const 8)) (return)))
                (if (i32.eq (local.get $r) (i32.const -16))
                  (then (call $say (i32.const 0x1910) (i32.const 10)) (return)))
                (call $say (i32.const 0x1920) (i32.const 8)))
              (func $snap (result i32)
                (call $point (i32.const 0) (i64.const 0) (i64.const 0) (i64.const 0)))
              {defs}
              (func (export "ret_from_fork") (param i64 i64) unreachable)
              (func (export "_start")
                {setup}
                (loop $run
                  (drop (call $yield))
                  (if (i32.and (i32.load (i32.const 1024)) (i32.const 256))
                    (then
                      (i32.store (i32.const 0x1814) (i32.load (i32.const 1024)))
                      (i32.store (i32.const 1024)
                        (i32.and (i32.load (i32.const 1024)) (i32.const -2305)))
                      {at_bit8}))
                  (br $run))))"#
        ))
    }

    /// `kernel` with `kw_resume` and nothing but `at_bit8`.
    fn point_kernel(at_bit8: &str) -> Vec<u8> {
        kernel("", KW_RESUME, "", at_bit8)
    }

    struct Running {
        m: Machine,
        out: Sink,
        log: Sink,
        dir: TempDir,
    }

    /// Starts `wasm` with the tests' options, which `tune` changes; its folder is the machine's.
    fn start(wasm: &[u8], tune: impl FnOnce(&mut Options, &TempDir)) -> Running {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, wasm);
        tune(&mut opts, &dir);
        let (out, log) = (Sink::default(), Sink::default());
        let l = lookup(&opts);
        let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
        let m = Machine::start_in(opts, l, Control::new(), o, g)
            .unwrap_or_else(|e| panic!("the machine starts: {e:?}"));
        Running { m, out, log, dir }
    }

    impl Running {
        /// Waits up to 10 s for `text` in the console output.
        fn wait_for(&self, text: &str) {
            let t = Instant::now();
            while !self.out.text().contains(text) {
                assert!(
                    t.elapsed() < Duration::from_secs(10),
                    "no {text:?} in {:?}; log {:?}",
                    self.out.text(),
                    self.log.text()
                );
                thread::sleep(Duration::from_millis(10));
            }
        }

        fn end(&self) -> Exit {
            self.m.stop(Exit {
                code: 124,
                reason: "test".into(),
            })
        }
    }

    fn ok(r: Answer) -> Arc<Snapshot> {
        match r {
            Ok(s) => s,
            Err(e) => panic!("the snapshot failed: {e:?}"),
        }
    }

    fn failed(r: Answer) -> String {
        match r {
            Err(SnapshotError::Failed(text)) => text,
            Err(e) => panic!("not a Failed: {e:?}"),
            Ok(_) => panic!("the snapshot was taken"),
        }
    }

    fn stop() -> SnapshotOptions {
        SnapshotOptions {
            stop: true,
            ..SnapshotOptions::default()
        }
    }

    fn stopped() -> Exit {
        Exit {
            code: 0,
            reason: "stopped after a snapshot".into(),
        }
    }

    fn ended_text(reason: &str) -> String {
        format!("snapshot: the kernel ended before its consistent point ({reason})")
    }

    #[test]
    fn a_point_without_a_request_answers_ebusy() {
        let r = start(
            &kernel("", KW_RESUME, "(call $answer (call $snap))", ""),
            |_, _| {},
        );
        r.wait_for("point=-16\n");
        r.end();
    }

    #[test]
    fn a_park_failure_gives_nodes_text() {
        let cases = [
            (0x1970, "snapshot: errno 16, kwfoo did not park"),
            (0x1978, "snapshot: errno 16"),
            (0x1990, "snapshot: errno 16"),
        ];
        for (blocker, want) in cases {
            let at = format!(
                "(call $answer (call $point (i32.const -16) (i64.const {blocker}) (i64.const 0) (i64.const 0)))"
            );
            let r = start(&point_kernel(&at), |_, _| {});
            assert_eq!(failed(r.m.snapshot(SnapshotOptions::default())), want);
            r.wait_for("point=0\n");
            assert_eq!(r.end().code, 124, "it runs on");
        }
    }

    #[test]
    fn a_snapshot_runs_on() {
        let r = start(&point_kernel(POINT), |_, _| {});
        let snap = ok(r.m.snapshot(SnapshotOptions::default()));
        r.wait_for("point=0\nafter\n");
        assert_eq!(snap.memory_bytes(), 64 * MIB);
        assert_eq!(snap.fingerprint(), "");
        assert_eq!(snap.cpus(), 1);
        // The strings of the kernel's data are in chunk 0, which the copy keeps.
        assert!(snap.memory.chunks.contains(&0));
        let back = Snapshot::decode(&snap.encode()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(back.memory, snap.memory);
        assert_eq!(r.end().code, 124, "it runs on");
    }

    #[test]
    fn a_request_ends_the_idle_wait() {
        let k = kernel(POLL, KW_RESUME, IDLE_UNTIL_BIT8, POINT);
        let r = start(&k, |_, _| {});
        let t = Instant::now();
        ok(r.m.snapshot(SnapshotOptions::default()));
        assert!(t.elapsed() < Duration::from_secs(10), "{:?}", t.elapsed());
        r.end();
    }

    #[test]
    fn a_stop_snapshot_ends_with_exit_0() {
        let r = start(&point_kernel(POINT), |_, _| {});
        ok(r.m.snapshot(stop()));
        assert_eq!(r.m.wait(), stopped());
        assert!(!r.out.text().contains("point="), "{:?}", r.out.text());
    }

    #[test]
    fn nothing_after_the_copy_reaches_the_console_or_a_disk() {
        let k = kernel(
            SUBMIT,
            &format!("{KW_RESUME} {REQ}"),
            "",
            &format!("{POINT} {WRITE_SECTOR_2}"),
        );
        let disk = |o: &mut Options, dir: &TempDir| {
            let img = dir.0.join("d.img");
            fs::write(&img, vec![0; 64 << 10]).unwrap();
            o.disks = vec![DiskArg {
                path: img.to_string_lossy().into_owned(),
                read_only: false,
            }];
        };
        // Run on: the kernel's output and its write come through.
        let r = start(&k, disk);
        ok(r.m.snapshot(SnapshotOptions::default()));
        r.wait_for("point=0\nafter\n");
        r.end();
        let img = fs::read(r.dir.0.join("d.img")).unwrap();
        assert_eq!(img[1024..1536], [0xa5; 512]);

        // Stop: neither does.
        let r = start(&k, disk);
        let img = r.dir.0.join("d.img");
        let before = sha2::Sha256::digest(fs::read(&img).unwrap());
        ok(r.m.snapshot(stop()));
        assert_eq!(r.m.wait(), stopped());
        let out = r.out.text();
        assert!(!out.contains("after") && !out.contains("point="), "{out:?}");
        assert_eq!(sha2::Sha256::digest(fs::read(&img).unwrap()), before);
    }

    fn null_net(probe: &Probe) -> Net {
        Net {
            backend: NetBackendKind::Null(probe.clone()),
            policy: Policy::open(),
            mtu: None,
            mac: DEFAULT_MAC,
        }
    }

    /// A snapshot's error and the console output with a read waiting, a frame waiting, or both.
    fn busy(read: bool, frame: bool) -> (String, String) {
        let arp: String = nettest::arp_request(GATEWAY)
            .iter()
            .map(|b| format!("\\{b:02x}"))
            .collect();
        let mut imports = String::from(SUBMIT);
        let mut setup = String::new();
        if frame {
            imports += NET;
            setup += FRAME_QUEUED;
        }
        if read {
            setup += PENDING_READ;
        }
        let defs = format!(r#"{KW_RESUME} {REQ} (data (i32.const 0x2800) "{arp}")"#);
        let k = kernel(&imports, &defs, &setup, "(call $answer (call $snap))");
        // Chunk 1 is held until the end.
        let s = Server::new(testhttp::img(512 << 10), &[(1, Reply::Hold)]);
        let probe = Probe::default();
        let r = start(&k, |o, _| {
            if read {
                o.disks = vec![DiskArg {
                    path: s.url(),
                    read_only: true,
                }];
            }
            if frame {
                o.net = Some(null_net(&probe));
            }
        });
        let text = failed(r.m.snapshot(SnapshotOptions::default()));
        r.wait_for("point=-16\n");
        assert_eq!(r.end().code, 124, "it runs on");
        s.release();
        (text, r.out.text())
    }

    #[test]
    fn busy_devices_refuse_with_nodes_text() {
        let (text, _) = busy(true, false);
        assert_eq!(text, "snapshot: block requests in flight");
        let (text, _) = busy(false, true);
        assert_eq!(text, "snapshot: network frames in flight");
        let (text, _) = busy(true, true);
        assert_eq!(text, "snapshot: block requests, network frames in flight");
    }

    #[test]
    fn a_second_request_is_refused() {
        // The kernel takes bit 8 and never reaches its point.
        let r = start(&point_kernel(SAY_BIT8), |_, _| {});
        let m = r.m.clone();
        let first = thread::spawn(move || failed(m.snapshot(SnapshotOptions::default())));
        r.wait_for("bit8\n");
        assert_eq!(
            failed(r.m.snapshot(SnapshotOptions::default())),
            "snapshot: one is in progress"
        );
        let exit = r.end();
        assert_eq!(first.join().unwrap(), ended_text(&exit.reason));
    }

    #[test]
    fn a_request_before_the_start_is_refused() {
        let not_running = "snapshot: the kernel is not running";
        let ctl = Control::new();
        assert_eq!(
            failed(ctl.snapshot(SnapshotOptions::default())),
            not_running
        );
        // And once the machine has ended.
        let r = start(&point_kernel(POINT), |_, _| {});
        r.end();
        assert_eq!(
            failed(r.m.snapshot(SnapshotOptions::default())),
            not_running
        );
    }

    #[test]
    fn the_kernel_ending_before_the_point_fails_the_request() {
        let r = start(&point_kernel("(call $exit (i32.const 3))"), |_, _| {});
        let text = failed(r.m.snapshot(SnapshotOptions::default()));
        let exit = r.m.wait();
        assert_eq!((exit.code, exit.reason.as_str()), (3, "halt"));
        assert_eq!(text, ended_text(&exit.reason));
    }

    #[test]
    fn drop_caches_follows_stop_by_default() {
        let k = point_kernel(&format!("{SAY_DROP} {POINT}"));
        let said = |r: &Running| -> Vec<String> {
            let out = r.out.text();
            let lines = out.lines().filter(|l| *l == "drop" || *l == "nodrop");
            lines.map(String::from).collect()
        };
        let r = start(&k, |_, _| {});
        ok(r.m.snapshot(SnapshotOptions::default()));
        ok(r.m.snapshot(SnapshotOptions {
            drop_caches: Some(true),
            ..SnapshotOptions::default()
        }));
        ok(r.m.snapshot(stop()));
        assert_eq!(r.m.wait(), stopped());
        assert_eq!(said(&r), ["nodrop", "drop", "drop"]);

        let r = start(&k, |_, _| {});
        ok(r.m.snapshot(SnapshotOptions {
            drop_caches: Some(false),
            ..stop()
        }));
        assert_eq!(r.m.wait(), stopped());
        assert_eq!(said(&r), ["nodrop"]);
    }

    #[test]
    fn a_kernel_without_kw_resume_is_refused_before_the_raise() {
        // Were bit 8 raised, the kernel would say so and take the snapshot.
        let r = start(&kernel("", "", "", SAY_BIT8_POINT), |_, _| {});
        assert_eq!(
            failed(r.m.snapshot(SnapshotOptions::default())),
            "snapshot: this kernel cannot resume one (no kw_resume)"
        );
        thread::sleep(Duration::from_millis(200));
        assert_eq!(r.end().code, 124);
        assert!(!r.out.text().contains("bit8"), "{:?}", r.out.text());
    }

    #[test]
    fn a_disk_that_cannot_be_saved_is_refused_before_the_raise() {
        // `--snapshot` keeps the kernel's write in an overlay in memory only.
        let k = kernel(
            SUBMIT,
            &format!("{KW_RESUME} {REQ}"),
            WRITE_SECTOR_2,
            SAY_BIT8_POINT,
        );
        let r = start(&k, |o, dir| {
            let img = dir.0.join("d.img");
            fs::write(&img, vec![0; 64 << 10]).unwrap();
            o.snapshot = true;
            o.disks = vec![DiskArg {
                path: img.to_string_lossy().into_owned(),
                read_only: false,
            }];
        });
        let text = failed(r.m.snapshot(SnapshotOptions::default()));
        let why = "keeps its writes in memory only, and a snapshot does not save them";
        assert!(
            text.starts_with("snapshot: disk wda: ") && text.ends_with(why),
            "{text}"
        );
        thread::sleep(Duration::from_millis(200));
        assert_eq!(r.end().code, 124);
        assert!(!r.out.text().contains("bit8"), "{:?}", r.out.text());
    }

    /// Types `line` every 500 ms until `want` is in `out`, for up to `limit`.
    fn type_until(ctl: &Control, out: &Sink, line: &str, want: &str, limit: Duration) {
        let t = Instant::now();
        while !out.text().contains(want) {
            assert!(t.elapsed() < limit, "no {want:?} after {limit:?}");
            ctl.push_input(line.as_bytes());
            thread::sleep(Duration::from_millis(500));
        }
    }

    #[test]
    fn saves_a_running_machine() {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return;
        };
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            vsock: None,
            ..Options::default()
        };
        let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
        let l = lookup(&opts);
        let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
        let m = Machine::start_in(opts, l, ctl.clone(), o, g).expect("the machine starts");
        let limit = Duration::from_secs(180);
        type_until(&ctl, &out, "echo ready-$((6*7))\n", "ready-42", limit);
        let snap = ok(m.snapshot(SnapshotOptions::default()));
        assert!(
            snap.fingerprint().starts_with("Linux version"),
            "{:?}",
            snap.fingerprint()
        );
        assert_eq!(snap.cpus(), 1);
        assert!(snap.free_bytes() > 0);
        assert!(snap.encoded_len() < 64 * MIB, "{}", snap.encoded_len());
        type_until(&ctl, &out, "echo ran-$((1+1))-on\n", "ran-2-on", limit);
        ok(m.snapshot(stop()));
        assert_eq!(m.wait(), stopped(), "{}", log.text());
    }
}
