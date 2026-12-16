// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Restoring a snapshot instead of booting (`Options::restore`): Node's checks in Node's order,
//! then the memory, word 0, the console, the clock and the devices, and `kw_resume`.

use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::api::{Machine, StartError, StartErrorKind};
use crate::console::{Control, Exit};
use crate::machine::tests::{Sink, kernel_options, lookup, run, wat};
use crate::machine::{DiskArg, Options};
use crate::memfs::MemFs;
use crate::mounts::{MountOptions, MountSpec};
use crate::net::{Net, NetBackendKind};
use crate::netloop::Probe;
use crate::netpolicy::Policy;
use crate::netstack::DEFAULT_MAC;
use crate::shm::Shm;
use crate::snapshot::{DiskState, Snapshot, SnapshotOptions};
use crate::testdir::TempDir;
use crate::vsock::Vsock;

const UP: &[u8] = include_bytes!("snapshot/fixtures/tiny-up.kwsnap");
const SMP: &[u8] = include_bytes!("snapshot/fixtures/tiny-smp.kwsnap");
/// tiny-up's console size: 80 x 24.
const UP_SIZE: i32 = 24 << 16 | 80;
const SAVED_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

fn up() -> Snapshot {
    Snapshot::decode(UP).unwrap()
}

/// A kernel as one saved as "test-kernel" would be: `banner` at `linux_banner`, a data segment
/// at byte 0 (chunk 0, which tiny-up's image does not hold), `imports`, and `kw_resume` running
/// `resume` when given. `_start` traps: a restore never runs it.
fn kernel(banner: &str, imports: &str, resume: Option<&str>) -> Vec<u8> {
    let resume = resume.map_or(String::new(), |body| {
        format!(r#"(func (export "kw_resume") (local $w i32) {body})"#)
    });
    wat(&format!(
        r#"(module
          (import "env" "memory" (memory 1 65536))
          (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
          (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
          (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
          (import "wasi_snapshot_preview1" "fd_read" (func $read (param i32 i32 i32 i32) (result i32)))
          (import "wasi_snapshot_preview1" "clock_time_get" (func $clock (param i32 i64 i32) (result i32)))
          (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
          (import "unkernel" "wasm_snapshot_point" (func $point (param i32 i64 i64 i64) (result i32)))
          {imports}
          (table (export "__indirect_function_table") 1 funcref)
          (global (export "wasm_host_irqs") i32 (i32.const 1024))
          (global (export "_end") i32 (i32.const 4096))
          (global (export "linux_banner") i32 (i32.const 0x100))
          (data (i32.const 0) "\01")
          (data (i32.const 0x100) "{banner}\0a\00")
          (func (export "ret_from_fork") (param i64 i64) unreachable)
          (func (export "_start") unreachable)
          {resume})"#
    ))
}

/// Exits with chunk 3's byte 0 (0xA5 in the image) plus chunk 0's (a data segment's 1).
const SUM: &str =
    "(call $exit (i32.add (i32.load8_u (i32.const 196608)) (i32.load8_u (i32.const 0))))";
/// Exits with the memory's size in pages.
const PAGES: &str = "(call $exit (memory.size))";
/// Prints what fd 0 gives, then exits with word 0's console bit (2) as the entry found it.
const CONSOLE: &str = r#"
    (local.set $w (i32.load (i32.const 1024)))
    (i32.store (i32.const 0x1800) (i32.const 0x2000))
    (i32.store (i32.const 0x1804) (i32.const 16))
    (if (i32.eqz (call $read (i32.const 0) (i32.const 0x1800) (i32.const 1) (i32.const 0x1808)))
      (then
        (i32.store (i32.const 0x1804) (i32.load (i32.const 0x1808)))
        (drop (call $write (i32.const 1) (i32.const 0x1800) (i32.const 1) (i32.const 0x180c)))))
    (call $exit (i32.and (local.get $w) (i32.const 2)))"#;
/// Exits 0 when the monotonic clock at entry is in [1234.5 ms, 1734.5 ms), 2 below, 3 above.
const CLOCK: &str = r#"
    (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 0x1800)))
    (if (i64.lt_u (i64.load (i32.const 0x1800)) (i64.const 1234500000))
      (then (call $exit (i32.const 2))))
    (if (i64.ge_u (i64.load (i32.const 0x1800)) (i64.const 1734500000))
      (then (call $exit (i32.const 3))))
    (call $exit (i32.const 0))"#;
/// Yields in a loop; at bit 8 it clears bits 8 and 11 and calls the snapshot point.
const RUN: &str = r#"
    (loop $run
      (drop (call $yield))
      (if (i32.and (i32.load (i32.const 1024)) (i32.const 256))
        (then
          (i32.store (i32.const 1024) (i32.and (i32.load (i32.const 1024)) (i32.const -2305)))
          (drop (call $point (i32.const 0) (i64.const 0) (i64.const 0) (i64.const 0)))))
      (br $run))"#;
const SHM_INIT: &str =
    r#"(import "unkernel" "wasm_driver_shm_init" (func $shm_init (param i32) (result i32)))"#;

/// The tests' options for `wasm` with `snap`: the CPU count not given, tiny-up's vsock device.
fn restoring(dir: &TempDir, wasm: &[u8], snap: Snapshot) -> Options {
    Options {
        restore: Some(Arc::new(snap)),
        cpus: 0,
        vsock: Some(Vsock::closed()),
        ..kernel_options(dir, wasm)
    }
}

struct Ran {
    exit: Exit,
    out: String,
    log: String,
}

fn run_opts(opts: &Options, control: Arc<Control>) -> Ran {
    let (out, log) = (Sink::default(), Sink::default());
    let exit = run(opts, control, Box::new(out.clone()), Box::new(log.clone()));
    Ran {
        exit,
        out: out.text(),
        log: log.text(),
    }
}

/// Runs `wasm` restoring `snap`, `tune` changing the options; the exit.
fn restore(wasm: &[u8], snap: Snapshot, tune: impl FnOnce(&mut Options)) -> Ran {
    let dir = TempDir::new();
    let mut opts = restoring(&dir, wasm, snap);
    tune(&mut opts);
    run_opts(&opts, Control::new())
}

/// The exit-1 reason of a refused restore; the start's error is of the refusal's kind.
fn refused(wasm: &[u8], snap: Snapshot, tune: impl FnOnce(&mut Options)) -> String {
    let e = start_error(wasm, snap, tune);
    assert_eq!(e.kind, StartErrorKind::RestoreRefused, "{e:?}");
    e.exit.reason
}

/// The error of a restore whose start fails, with exit code 1.
fn start_error(wasm: &[u8], snap: Snapshot, tune: impl FnOnce(&mut Options)) -> StartError {
    let dir = TempDir::new();
    let mut opts = restoring(&dir, wasm, snap);
    tune(&mut opts);
    let (o, g) = (Box::new(Sink::default()), Box::new(Sink::default()));
    let e = match Machine::start_in(opts.clone(), lookup(&opts), Control::new(), o, g) {
        Ok(m) => {
            let why = "the test stops it".to_string();
            let exit = m.stop(Exit {
                code: 124,
                reason: why,
            });
            panic!("the restore started: {exit:?}")
        }
        Err(e) => e,
    };
    assert_eq!(e.exit.code, 1, "{e:?}");
    e
}

pub(crate) fn null_net(mac: [u8; 6]) -> Net {
    Net {
        backend: NetBackendKind::Null(Probe::default()),
        policy: Policy::open(),
        mtu: None,
        mac,
        routes: Vec::new(),
        name_policy: None,
    }
}

fn mount(path: &str, read_only: bool) -> MountSpec {
    MountSpec {
        path: path.into(),
        fs: Arc::new(MemFs::new()),
        opts: MountOptions {
            read_only,
            ..MountOptions::default()
        },
    }
}

#[test]
fn restore_refuses_in_nodes_order() {
    let good = kernel("test-kernel", "", Some(SUM));
    let missing = |o: &mut Options| o.kernel = Some(PathBuf::from("/nonexistent/kernel.wasm"));

    // Before the kernel is read: the CPU count, then the mounts.
    let text = refused(&good, up(), |o| {
        missing(o);
        o.cpus = 2;
    });
    assert_eq!(text, "snapshot: the snapshot has 1 CPU, this machine has 2");
    let with_mount = |read_only: bool| with_mounts(json!([saved_mount("/mnt/a", read_only)]));
    let text = refused(&good, with_mount(false), |o| {
        missing(o);
        o.cpus = 2;
    });
    assert_eq!(text, "snapshot: the snapshot has 1 CPU, this machine has 2");
    let text = refused(&good, with_mount(false), missing);
    assert_eq!(
        text,
        "snapshot: the snapshot has a host file system at /mnt/a, which this machine is not given (mounts)"
    );
    let text = refused(&good, with_mount(true), |o| {
        missing(o);
        o.vsock.as_mut().unwrap().mounts = vec![mount("/mnt/a/", false)];
    });
    assert_eq!(
        text,
        "snapshot: the host file system at /mnt/a is read-only in the snapshot"
    );
    // A mount given and not saved is mounted as at a boot.
    let r = restore(&good, with_mount(false), |o| {
        let given = vec![mount("/mnt/a", false), mount("/mnt/b", true)];
        o.vsock.as_mut().unwrap().mounts = given;
    });
    assert_eq!(r.exit.code, 165, "{:?} {:?}", r.exit, r.log);

    // After it: the disks, then the devices.
    let mut with_disk = up();
    with_disk.disks = vec![DiskState {
        name: "d.img".into(),
        identity: "file uid=00112233445566778899aabbccddeeff size=2048".into(),
        generation: 3,
        stamp: None,
    }];
    let text = refused(&good, with_disk, |o| o.shm = Some(Shm::cli()));
    assert_eq!(
        text,
        "snapshot: disk wda (d.img) is missing: the snapshot has 1 disk(s), 0 given"
    );
    let dir = TempDir::new();
    let img = dir.0.join("e.img");
    std::fs::write(&img, vec![0; 4096]).unwrap();
    let text = refused(&good, up(), |o| {
        o.disks = vec![DiskArg {
            path: img.to_string_lossy().into_owned(),
            read_only: true,
        }];
    });
    assert_eq!(
        text,
        "snapshot: disk wda was not in the snapshot: it has 0 disk(s), 1 given"
    );
    let text = refused(&good, up(), |o| o.shm = Some(Shm::cli()));
    assert_eq!(
        text,
        "snapshot: the snapshot has no shm device, but this machine is given one"
    );
    let text = refused(&good, up(), |o| o.vsock = None);
    assert_eq!(
        text,
        "snapshot: the snapshot has a vsock device, which this machine is not given"
    );
    let mut with_net = up();
    with_net
        .devices
        .0
        .insert("network".into(), json!({"mac": SAVED_MAC}));
    let text = refused(&good, with_net, |o| o.net = Some(null_net(DEFAULT_MAC)));
    assert_eq!(
        text,
        "snapshot: the network device has another MAC than in the snapshot"
    );
    // tiny-smp at one CPU and without its disk: display comes first of its devices.
    let mut smp = Snapshot::decode(SMP).unwrap();
    smp.cpus = 1;
    smp.disks.clear();
    let text = refused(&good, smp, |_| {});
    assert_eq!(
        text,
        "snapshot: the snapshot has a display device, which this machine is not given"
    );
    // The count the kernel grants: this kernel is not SMP.
    let mut two = up();
    two.cpus = 2;
    let text = refused(&good, two, |_| {});
    assert_eq!(
        text,
        "snapshot: the snapshot has 2 CPUs, this machine has 1"
    );
}

/// A quiet mount as Node saves it: its 9p connection (host port 564, guest port 4000), no fids.
fn saved_mount(path: &str, read_only: bool) -> Value {
    let conn = json!({"localPort": 564, "remotePort": 4000, "rxCnt": 0, "fwdCnt": 0,
        "sentFwd": 0, "peerBufAlloc": 262_144, "peerFwdCnt": 0, "txCnt": 0});
    let export = json!({"name": "fs1", "conn": conn, "msize": 131_072, "fids": []});
    json!({"path": path, "readOnly": read_only, "export": export})
}

/// tiny-up with `mounts` saved in its vsock state.
fn with_mounts(mounts: Value) -> Snapshot {
    let mut s = up();
    let saved = json!({"next": 2, "mounts": mounts});
    s.devices.0.get_mut("vsock").unwrap()["mounts"] = saved;
    s
}

/// Exits 100, plus 10 when the kernel keeps (4000, 564) and 1 when it keeps (4001, 564).
const KEEP: &str = r#"
    (call $exit (i32.add (i32.const 100) (i32.add
      (i32.mul (i32.const 10) (call $keep (i32.const 4000) (i32.const 564)))
      (call $keep (i32.const 4001) (i32.const 564)))))"#;
const KEEP_IMPORT: &str =
    r#"(import "unkernel" "wasm_driver_vsock_keep" (func $keep (param i32 i32) (result i32)))"#;

#[test]
fn a_restore_serves_the_saved_mounts_and_keeps_their_connections() {
    let k = kernel("test-kernel", KEEP_IMPORT, Some(KEEP));
    let given = |o: &mut Options| {
        o.vsock.as_mut().unwrap().mounts = vec![mount("/mnt/a", false)];
    };
    let r = restore(
        &k,
        with_mounts(json!([saved_mount("/mnt/a", false)])),
        given,
    );
    assert_eq!(r.exit.code, 110, "{:?} {:?}", r.exit, r.log);
    // Without saved mounts the kernel keeps nothing, and the given mount is mounted at a boot.
    let r = restore(&k, up(), given);
    assert_eq!(r.exit.code, 100, "{:?} {:?}", r.exit, r.log);
    // A saved mount this host cannot serve again ends the start with Node's text; a broken
    // saved state is no refusal of this machine's options.
    let broken = |snap: Snapshot, tune: &dyn Fn(&mut Options)| {
        let e = start_error(&k, snap, tune);
        assert_eq!(e.kind, StartErrorKind::Other, "{e:?}");
        e.exit.reason
    };
    let mut bad = saved_mount("/mnt/a", false);
    bad["export"]["conn"]["localPort"] = json!(-1);
    assert_eq!(
        broken(with_mounts(json!([bad])), &given),
        "snapshot: host file systems: mounts[0].export.conn.localPort: not a number from 0 to 2^32 - 1"
    );
    let two = json!([saved_mount("/mnt/a", false), saved_mount("/mnt/b", false)]);
    let both = |o: &mut Options| {
        o.vsock.as_mut().unwrap().mounts = vec![mount("/mnt/a", false), mount("/mnt/b", false)];
    };
    assert_eq!(
        broken(with_mounts(two), &both),
        "snapshot: host file systems: vsock connection 564:4000 exists"
    );
}

#[test]
fn a_kernel_without_kw_resume_cannot_resume() {
    let text = refused(&kernel("test-kernel", "", None), up(), |_| {});
    assert_eq!(
        text,
        "snapshot: this kernel cannot resume one (no kw_resume)"
    );
}

#[test]
fn another_build_gives_the_fingerprint_text() {
    let text = refused(&kernel("other", "", Some(SUM)), up(), |_| {});
    assert_eq!(
        text,
        r#"snapshot: saved by another kernel build ("test-kernel", this one is "other")"#
    );
}

#[test]
fn restore_writes_the_image_and_enters_kw_resume() {
    let r = restore(&kernel("test-kernel", "", Some(SUM)), up(), |_| {});
    assert_eq!(
        (r.exit.code, r.exit.reason.as_str()),
        (165, "halt"),
        "{:?}",
        r.log
    );
    // The snapshot's size, not mem_mib (64 MiB here).
    let r = restore(&kernel("test-kernel", "", Some(PAGES)), up(), |_| {});
    assert_eq!(r.exit.code, 4, "{:?}", r.log);
}

#[test]
fn the_input_and_console_size_come_back() {
    let wasm = kernel("test-kernel", "", Some(CONSOLE));
    let console = |cols: u16, rows: u16| {
        let ctl = Control::new();
        ctl.set_size(cols, rows);
        let dir = TempDir::new();
        let r = run_opts(&restoring(&dir, &wasm, up()), ctl.clone());
        (r.exit.code, r.out, ctl.size_word())
    };
    // Unknown here: the snapshot's, and no resize.
    assert_eq!(console(0, 0), (0, "ab".into(), UP_SIZE));
    assert_eq!(console(80, 24), (0, "ab".into(), UP_SIZE));
    assert_eq!(console(100, 30), (2, "ab".into(), 30 << 16 | 100));
}

#[test]
fn the_clock_continues_from_monotonic_ms() {
    let r = restore(&kernel("test-kernel", "", Some(CLOCK)), up(), |_| {});
    assert_eq!(
        r.exit.code, 0,
        "2: below 1234.5 ms, 3: 500 ms past it; {r:?}"
    );
}

impl std::fmt::Debug for Ran {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?} out {:?} log {:?}", self.exit, self.out, self.log)
    }
}

#[test]
fn the_devices_take_their_saved_state() {
    let mut snap = up();
    let shm = json!({"exports": [{
        "info": {"id": 5, "size": 4096, "pages": 1, "writable": true, "guest": true, "generation": 1},
        "runOff": [0], "runAddr": [196608], "runLen": [4096],
    }], "nextTag": 7});
    snap.devices.0.insert("shm".into(), shm.clone());
    snap.devices
        .0
        .insert("network".into(), json!({"mac": SAVED_MAC}));
    let dir = TempDir::new();
    let opts = Options {
        shm: Some(Shm::cli()),
        net: Some(null_net(SAVED_MAC)),
        ..restoring(&dir, &kernel("test-kernel", SHM_INIT, Some(RUN)), snap)
    };
    let (out, log) = (Sink::default(), Sink::default());
    let l = lookup(&opts);
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let m = Machine::start_in(opts, l, Control::new(), o, g)
        .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
    // The restored export reads the image's pages, through a handle by id as Node's openId.
    let file = m.shm_open_id(5).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(
        file.read_all().map_err(|e| e.to_string()),
        Ok(vec![0xa5; 4096])
    );
    assert_eq!(m.shm_stats().reads, 1);
    // A snapshot of the restored machine has the states the kernel never told this host.
    let again = m
        .snapshot(SnapshotOptions::default())
        .unwrap_or_else(|e| panic!("{e:?} {}", log.text()));
    let devices = Value::Object(again.devices.0.clone());
    assert_eq!(
        devices,
        json!({"vsock": {"guestCid": 3, "rxMax": 32448}, "shm": shm, "network": {"mac": SAVED_MAC}})
    );
    m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
}

// Real kernels.

pub(crate) fn var(name: &str) -> Option<PathBuf> {
    let v = std::env::var_os(name);
    if v.is_none() {
        eprintln!("skipped: set {name}");
    }
    v.map(PathBuf::from)
}

/// Types `line` every 500 ms until `want` is in `out`, for up to `limit`.
pub(crate) fn type_until(ctl: &Control, out: &Sink, line: &str, want: &str, limit: Duration) {
    let t = Instant::now();
    while !out.text().contains(want) {
        assert!(
            t.elapsed() < limit,
            "no {want:?} after {limit:?}: {:?}",
            out.text()
        );
        ctl.push_input(line.as_bytes());
        thread::sleep(Duration::from_millis(500));
    }
}

/// The real kernel with the CLI's vsock device, restoring `restore` when given.
pub(crate) fn real(kernel: &Path, dir: &TempDir, restore: Option<Arc<Snapshot>>) -> Options {
    Options {
        kernel: Some(kernel.to_path_buf()),
        cache_dir: Some(dir.cache()),
        vsock: Some(Vsock::cli()),
        restore,
        ..Options::default()
    }
}

pub(crate) struct Started {
    pub(crate) m: Machine,
    pub(crate) ctl: Arc<Control>,
    pub(crate) out: Sink,
    pub(crate) log: Sink,
}

pub(crate) fn start(opts: Options) -> Started {
    let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
    let l = lookup(&opts);
    let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
    let m = Machine::start_in(opts, l, ctl.clone(), o, g)
        .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
    Started { m, ctl, out, log }
}

pub(crate) const LIMIT: Duration = Duration::from_secs(180);

/// The guest's uptime in seconds: `n` makes the marks, which the typed line's echo lacks.
fn uptime(s: &Started, n: u32) -> f64 {
    let (open, close) = (format!("U{}U", n + n), format!("E{}E", n * 7));
    let line = format!("echo U$(({n}+{n}))U$(cut -d' ' -f1 /proc/uptime)E$(({n}*7))E\n");
    type_until(&s.ctl, &s.out, &line, &close, LIMIT);
    let text = s.out.text();
    text.split(&open)
        .filter_map(|p| p.split_once(&close))
        .find_map(|(v, _)| v.parse().ok())
        .unwrap_or_else(|| panic!("no uptime in {text:?}"))
}

/// Our own snapshot of the real kernel and the guest's uptime right before it.
pub(crate) struct Own {
    pub(crate) snap: Arc<Snapshot>,
    uptime: f64,
}

/// A snapshot of the real kernel saved with `X=kept` and a background loop, written to a file
/// and read back; also written to `UNKERNEL_TEST_SNAPSHOT_OUT` when that is set (for Node).
pub(crate) fn own_snapshot() -> Option<&'static Own> {
    static OWN: OnceLock<Option<Own>> = OnceLock::new();
    OWN.get_or_init(|| {
        let k = var("UNKERNEL_TEST_KERNEL")?;
        let dir = TempDir::new();
        let s = start(real(&k, &dir, None));
        type_until(&s.ctl, &s.out, "echo ready-$((6*7))\n", "ready-42", LIMIT);
        let line = "X=kept; (i=0; while :; do i=$((i+1)); sleep 1; done) & echo armed-$((6*7))\n";
        type_until(&s.ctl, &s.out, line, "armed-42", LIMIT);
        let uptime = uptime(&s, 1);
        let stop = SnapshotOptions {
            stop: true,
            ..SnapshotOptions::default()
        };
        let snap =
            s.m.snapshot(stop)
                .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
        assert_eq!(s.m.wait().reason, "stopped after a snapshot");
        let file = dir.0.join("own.kwsnap");
        snap.write_file(&file).unwrap();
        if let Some(out) = std::env::var_os("UNKERNEL_TEST_SNAPSHOT_OUT") {
            snap.write_file(Path::new(&out)).unwrap();
        }
        let snap = Arc::new(Snapshot::read_file(&file).unwrap());
        Some(Own { snap, uptime })
    })
    .as_ref()
}

/// `kw_prof` at 3072 as the test kernels export it.
const PROF: &str = r#"(global (export "kw_prof") i32 (i32.const 3072))"#;
/// Exits with the flags word of `kw_prof` as `kw_resume` found it.
const FLAGS: &str = "(call $exit (i32.load (i32.const 3076)))";

/// `up()` with `u32 version` and `u32 flags` at 3072 (chunk 0, which tiny-up's image lacks).
fn with_prof(version: u32, flags: u32) -> Snapshot {
    let mut snap = up();
    let m = &mut snap.memory;
    assert_ne!(m.chunks.first(), Some(&0));
    let mut chunk = vec![0u8; crate::snapshot::CHUNK];
    chunk[3072..3076].copy_from_slice(&version.to_le_bytes());
    chunk[3076..3080].copy_from_slice(&flags.to_le_bytes());
    m.chunks.insert(0, 0);
    m.data.splice(0..0, chunk);
    snap
}

#[test]
fn a_restore_turns_the_kernels_sampling_off() {
    let r = restore(
        &kernel("test-kernel", PROF, Some(FLAGS)),
        with_prof(2, 2),
        |_| {},
    );
    assert_eq!(
        (r.exit.code, r.exit.reason.as_str()),
        (0, "halt"),
        "{:?}",
        r.log
    );
}

#[test]
fn another_kw_prof_version_is_left_alone() {
    let r = restore(
        &kernel("test-kernel", PROF, Some(FLAGS)),
        with_prof(1, 2),
        |_| {},
    );
    assert_eq!(
        (r.exit.code, r.exit.reason.as_str()),
        (2, "halt"),
        "{:?}",
        r.log
    );
}

#[test]
fn a_kernel_without_kw_prof_restores_as_before() {
    let r = restore(
        &kernel("test-kernel", "", Some(FLAGS)),
        with_prof(2, 2),
        |_| {},
    );
    assert_eq!(
        (r.exit.code, r.exit.reason.as_str()),
        (2, "halt"),
        "{:?}",
        r.log
    );
}

/// Our snapshot of Node's profiled `file` restored without a profile: the u32 at `kw_prof`
/// and the flags after it, read from a snapshot taken once the shell answers.
pub(crate) fn profiled_flags(opts: Options, set: &Path, file: &str) -> (u32, u32) {
    let meta: Value =
        serde_json::from_slice(&std::fs::read(set.join("profile.json")).unwrap()).unwrap();
    let at = meta[file]["kw_prof"].as_u64().unwrap();
    let s = start(opts);
    type_until(&s.ctl, &s.out, "echo after-$((6*7))\n", "after-42", LIMIT);
    let stop = SnapshotOptions {
        stop: true,
        ..SnapshotOptions::default()
    };
    let snap =
        s.m.snapshot(stop)
            .unwrap_or_else(|e| panic!("{e:?} {}", s.log.text()));
    let word = |a: u64| snap.memory.read_u32(a).unwrap();
    let words = (word(at), word(at + 4));
    s.m.wait();
    words
}

#[test]
fn restores_nodes_profiled_file_with_sampling_off() {
    let (Some(k), Some(set)) = (
        var("UNKERNEL_TEST_KERNEL"),
        var("UNKERNEL_TEST_NODE_PROFILE"),
    ) else {
        return;
    };
    let snap = Snapshot::read_file(&set.join("up-profile.kwsnap")).unwrap();
    let dir = TempDir::new();
    let opts = Options {
        net: Some(null_net(DEFAULT_MAC)),
        ..real(&k, &dir, Some(Arc::new(snap)))
    };
    let words = profiled_flags(opts, &set, "up-profile.kwsnap");
    assert_eq!(
        words,
        (2, 0),
        "kw_prof's version and flags after the restore"
    );
}

#[test]
fn restores_its_own_snapshot() {
    let Some(own) = own_snapshot() else { return };
    let k = var("UNKERNEL_TEST_KERNEL").unwrap();
    let dir = TempDir::new();
    let s = start(real(&k, &dir, Some(own.snap.clone())));
    type_until(&s.ctl, &s.out, "echo got-$X; jobs\n", "got-kept", LIMIT);
    type_until(&s.ctl, &s.out, "jobs\n", "Running", LIMIT);
    s.m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
}

#[test]
fn the_guest_clock_continues_from_the_snapshot() {
    let Some(own) = own_snapshot() else { return };
    let k = var("UNKERNEL_TEST_KERNEL").unwrap();
    let dir = TempDir::new();
    let s = start(real(&k, &dir, Some(own.snap.clone())));
    let after = uptime(&s, 2);
    thread::sleep(Duration::from_secs(2));
    let later = uptime(&s, 3);
    eprintln!(
        "clock: uptime at the save {} s, monotonic_ms {} ms, after the restore {after} s, 2 s later {later} s",
        own.uptime, own.snap.monotonic_ms
    );
    // The guest's uptime trails `monotonic_ms` by the host's time before the kernel's clock
    // started, so the bound is its own uptime at the save.
    let saved = own.uptime;
    assert!(
        (saved..saved + 60.0).contains(&after),
        "{after} s, saved at {saved} s"
    );
    assert!(later - after >= 1.9, "{after} s, then {later} s 2 s later");
    s.m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
}

#[test]
fn restores_nodes_up_console_file() {
    let (Some(k), Some(set)) = (
        var("UNKERNEL_TEST_KERNEL"),
        var("UNKERNEL_TEST_NODE_SNAPSHOTS"),
    ) else {
        return;
    };
    let snap = Snapshot::read_file(&set.join("up-console.kwsnap")).unwrap();
    let saved = snap.monotonic_ms / 1000.0;
    let dir = TempDir::new();
    let opts = Options {
        net: Some(null_net(DEFAULT_MAC)),
        ..real(&k, &dir, Some(Arc::new(snap)))
    };
    let s = start(opts);
    type_until(&s.ctl, &s.out, "echo got-$X\n", "got-kept", LIMIT);
    // Node's guest clock trails its monotonic one by about 0.14 s.
    let after = uptime(&s, 4);
    eprintln!(
        "clock: Node's file saved at monotonic {saved} s, uptime after the restore {after} s"
    );
    assert!((saved - 1.0..saved + 60.0).contains(&after), "{after} s");
    s.m.stop(Exit {
        code: 124,
        reason: "test".into(),
    });
}

mod distro_hash {
    use std::fs;

    use sha2::{Digest, Sha256};

    use super::*;
    use crate::machine::Distro;

    fn hex(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    fn image(path: PathBuf, sha256: Option<&str>) -> Distro {
        Distro::File {
            path,
            sha256: sha256.map(str::to_string),
        }
    }

    /// The exit reason of a refused restore of `snap` on `distro`.
    fn refused_on(k: &Path, snap: &Arc<Snapshot>, distro: Distro, dir: &TempDir) -> String {
        let opts = Options {
            distro,
            cpus: 0,
            ..real(k, dir, Some(snap.clone()))
        };
        let (out, log) = (Sink::default(), Sink::default());
        let exit = crate::machine::tests::run(&opts, Control::new(), Box::new(out), Box::new(log));
        assert_eq!(exit.code, 1, "{exit:?}");
        exit.reason
    }

    #[test]
    fn a_snapshot_with_the_image_hash_restores_from_a_copy() {
        let (Some(k), Some(images)) = (var("UNKERNEL_TEST_KERNEL"), var("UNKERNEL_TEST_IMAGES"))
        else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL and UNKERNEL_TEST_IMAGES");
            return;
        };
        let dir = TempDir::new();
        let bytes = fs::read(images.join("alpine.erofs")).unwrap();
        let sha = hex(&bytes);
        let orig = images.join("alpine.erofs");
        let boot = Options {
            distro: image(orig, Some(&sha)),
            ..real(&k, &dir, None)
        };
        let s = start(boot);
        type_until(&s.ctl, &s.out, "echo ready-$((6*7))\n", "ready-42", LIMIT);
        let stop = SnapshotOptions {
            stop: true,
            ..SnapshotOptions::default()
        };
        let snap = s.m.snapshot(stop).unwrap();
        s.m.wait();
        // The same bytes at another path and mtime.
        let copy = dir.0.join("copy.erofs");
        fs::write(&copy, &bytes).unwrap();
        let r = start(Options {
            distro: image(copy.clone(), Some(&sha)),
            cpus: 0,
            ..real(&k, &dir, Some(snap.clone()))
        });
        type_until(&r.ctl, &r.out, "echo ok-$((6*7))\n", "ok-42", LIMIT);
        // Without the hash the snapshot's image is known by its hash only.
        let why = refused_on(&k, &snap, image(copy.clone(), None), &dir);
        assert!(why.contains("give that as the distro's sha256"), "{why}");
        // Other bytes behind the same head, with their own hash.
        let mut other = bytes.clone();
        *other.last_mut().unwrap() ^= 1;
        let changed = dir.0.join("changed.erofs");
        fs::write(&changed, &other).unwrap();
        let why = refused_on(&k, &snap, image(changed, Some(&hex(&other))), &dir);
        assert!(why.contains("was given the SHA-256"), "{why}");
        // Another distro altogether.
        let debian = images.join("debian.erofs");
        let why = refused_on(&k, &snap, image(debian, None), &dir);
        assert!(why.contains("is not the disk of the snapshot"), "{why}");
    }
}
