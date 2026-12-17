// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Black-box tests of the program: flags, exit codes and the terminal.

use std::fs;
use std::io::Read;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

const BIN: &str = env!("CARGO_BIN_EXE_wasmkernel");

/// A fresh directory (mode 0700) for one test; removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("unk-cli-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::DirBuilder::new().mode(0o700).create(&d).unwrap();
        TempDir(d)
    }

    /// Writes `wasm` as the kernel file and returns its path.
    fn kernel(&self, wasm: &[u8]) -> String {
        let k = self.0.join("kernel.wasm");
        fs::write(&k, wasm).unwrap();
        k.to_string_lossy().into_owned()
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A release URL that nobody serves.
const UNREACHABLE: &str = "http://127.0.0.1:1/";

/// The host with its caches inside `dir`, so that the tests leave nothing in the user's caches,
/// and a release that fails at once instead of reaching GitHub.
fn host(dir: &TempDir, args: &[&str]) -> Command {
    host_bin(Path::new(BIN), dir, args)
}

/// `host` with the program `bin`.
fn host_bin(bin: &Path, dir: &TempDir, args: &[&str]) -> Command {
    let mut c = Command::new(bin);
    c.args(args)
        .env("XDG_CACHE_HOME", &dir.0)
        .env("UNKERNEL_CACHE_DIR", dir.0.join("release"))
        .env("UNKERNEL_RELEASE_URL", UNREACHABLE)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    c
}

/// A tiny kernel (the flags it needs: no initrd, little memory).
fn tiny_args(kernel: &str) -> Vec<&str> {
    vec![kernel, "--initrd", "none", "--mem", "64"]
}

#[derive(Debug)]
struct Done {
    status: ExitStatus,
    out: String,
    err: String,
}

/// Waits for the child and its output, at most `limit`; kills it and fails after that.
fn wait(child: Child, limit: Duration) -> Done {
    let pid = child.id() as libc::pid_t;
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let _ = tx.send(child.wait_with_output());
    });
    match rx.recv_timeout(limit) {
        Ok(o) => {
            let o = o.unwrap();
            let text = |b: Vec<u8>| String::from_utf8_lossy(&b).into_owned();
            Done {
                status: o.status,
                out: text(o.stdout),
                err: text(o.stderr),
            }
        }
        Err(_) => {
            // SAFETY: kill has no memory preconditions; pid is our child's.
            unsafe { libc::kill(pid, libc::SIGKILL) };
            panic!("the host did not end within {limit:?}");
        }
    }
}

/// A tiny kernel, as in machine.rs: the exports the host needs, with `extra` imports or data.
fn tiny(extra: &str, start: &str) -> Vec<u8> {
    tiny_with_table(1, extra, start)
}

/// `tiny` with a function table of `slots` slots.
fn tiny_with_table(slots: u32, extra: &str, start: &str) -> Vec<u8> {
    tiny_module("(memory 1 65536)", slots, extra, start)
}

/// `tiny` with a shared memory, as an SMP kernel has.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn shared_tiny(extra: &str, start: &str) -> Vec<u8> {
    tiny_module("(memory 1 65536 shared)", 1, extra, start)
}

fn tiny_module(memory: &str, slots: u32, extra: &str, start: &str) -> Vec<u8> {
    wat::parse_str(format!(
        r#"(module
          (import "env" "memory" {memory})
          (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
          (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
          {extra}
          (table (export "__indirect_function_table") {slots} funcref)
          (global (export "wasm_host_irqs") i32 (i32.const 1024))
          (global (export "_end") i32 (i32.const 4096))
          (func (export "ret_from_fork") (param i64 i64) unreachable)
          (func (export "_start") {start}))"#
    ))
    .unwrap()
}

const YIELD: &str = r#"(import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))"#;
const WRITE: &str = r#"(import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))"#;

fn yielding() -> Vec<u8> {
    tiny(YIELD, "(loop $l (drop (call $yield)) (br $l))")
}

#[test]
fn help_prints_usage() {
    let dir = TempDir::new();
    let d = wait(
        host(&dir, &["--help"]).spawn().unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(d.out.starts_with("Usage: wasmkernel "), "{d:?}");
}

#[test]
fn help_names_mount() {
    let dir = TempDir::new();
    let d = wait(
        host(&dir, &["--help"]).spawn().unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(d.out.contains("--mount HOSTDIR:GUESTPATH"), "{d:?}");
    assert!(d.out.contains(":ro makes it read-only"), "{d:?}");
}

#[test]
fn help_names_shm_and_wasi() {
    let dir = TempDir::new();
    let d = wait(
        host(&dir, &["--help"]).spawn().unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(d.out.contains("--shm") && d.out.contains("--wasi"), "{d:?}");
}

#[test]
fn refused_flag_exits_255() {
    let dir = TempDir::new();
    let d = wait(
        host(&dir, &["k.wasm", "--display"]).spawn().unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(255), "{d:?}");
    assert!(
        d.err.contains("[host]") && d.err.contains("--display"),
        "{d:?}"
    );
    assert!(d.out.is_empty(), "{d:?}");
    for (args, text) in [
        (
            &["k.wasm", "--camera=h264"][..],
            "[host] --camera: this host does not have it yet\n",
        ),
        (
            &["k.wasm", "--input", "{key=KeyA}"],
            "[host] --input {key=...}: this host does not have it yet\n",
        ),
    ] {
        let d = wait(host(&dir, args).spawn().unwrap(), Duration::from_secs(20));
        assert_eq!(d.status.code(), Some(255), "{d:?}");
        assert_eq!(d.err, text, "{d:?}");
        assert!(d.out.is_empty(), "{d:?}");
    }
}

#[test]
fn net_flags_are_checked_by_the_binary() {
    let dir = TempDir::new();
    for (flag, value) in [("--net-mtu", "0"), ("--net-wisp", "ftp://x")] {
        let d = wait(
            host(&dir, &["k.wasm", flag, value]).spawn().unwrap(),
            Duration::from_secs(20),
        );
        assert_eq!(d.status.code(), Some(255), "{d:?}");
        let lines: Vec<&str> = d.err.lines().collect();
        assert_eq!(lines.len(), 1, "{d:?}");
        assert!(lines[0].starts_with(&format!("[host] {flag} ")), "{d:?}");
        assert!(d.out.is_empty(), "{d:?}");
    }
}

#[test]
fn forward_flags_are_checked_by_the_binary() {
    let dir = TempDir::new();
    let rows: [(&[&str], &str); 2] = [
        (
            &["k.wasm", "--forward", "0:80"],
            r#"[host] --forward HOSTPORT:GUESTPORT (ports 1 to 65535), not "0:80""#,
        ),
        (
            &["k.wasm", "--no-vsock", "--forward", "1:2"],
            "[host] --forward needs vsock (kwtty connects in the guest); drop --no-vsock",
        ),
    ];
    for (args, want) in rows {
        let d = wait(host(&dir, args).spawn().unwrap(), Duration::from_secs(20));
        assert_eq!(d.status.code(), Some(255), "{d:?}");
        assert_eq!(d.err.lines().collect::<Vec<_>>(), [want], "{d:?}");
        assert!(d.out.is_empty(), "{d:?}");
    }
}

#[test]
fn mount_flags_are_checked_by_the_binary() {
    let dir = TempDir::new();
    let rows: [(&[&str], &str); 2] = [
        (
            &["k.wasm", "--mount", "bad"],
            r#"[host] --mount HOSTDIR:GUESTPATH[:ro], not "bad""#,
        ),
        (
            &["k.wasm", "--no-vsock", "--mount", "d:/t"],
            "[host] --mount needs vsock (the 9p server and kwtty run over it); drop --no-vsock",
        ),
    ];
    for (args, want) in rows {
        let d = wait(host(&dir, args).spawn().unwrap(), Duration::from_secs(20));
        assert_eq!(d.status.code(), Some(255), "{d:?}");
        assert_eq!(d.err.lines().collect::<Vec<_>>(), [want], "{d:?}");
        assert!(d.out.is_empty(), "{d:?}");
    }
}

#[test]
fn a_mount_folder_that_is_not_there_exits_1_before_boot() {
    let dir = TempDir::new();
    let d = wait(
        host(
            &dir,
            &["--kernel", "/no/such.wasm", "--mount", "no/such:/t"],
        )
        .spawn()
        .unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    assert_eq!(
        d.err, "[host] --mount: no/such is not a directory\n",
        "{d:?}"
    );
    assert!(d.out.is_empty(), "{d:?}");
}

#[test]
fn a_mount_flag_shares_a_folder_with_the_guest() {
    let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
        eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
        return;
    };
    let dir = TempDir::new();
    let shared = dir.0.join("shared");
    fs::create_dir(&shared).unwrap();
    fs::write(shared.join("h.txt"), "from the host\n").unwrap();
    let input = r"{8}cat /t/h.txt; echo guest > /t/g.txt\n{3}poweroff -f\n";
    let mount = format!("{}:/t", shared.display());
    let child = host(&dir, &["--distro", "none", "--no-net", "--timeout", "120"])
        .args(["--mount", &mount, "--input", input, "--kernel"])
        .arg(&k)
        .spawn()
        .unwrap();
    let d = wait(child, Duration::from_secs(180));
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(d.out.contains("from the host"), "{d:?}");
    assert_eq!(fs::read_to_string(shared.join("g.txt")).unwrap(), "guest\n");
}

#[test]
fn missing_kernel_file_exits_1() {
    let dir = TempDir::new();
    let d = wait(
        host(&dir, &["/nonexistent.wasm"]).spawn().unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    assert!(
        d.err.contains("[host] kernel exited:") && d.err.contains("(code 1)"),
        "{d:?}"
    );
    assert!(!d.err.contains("panicked"), "{d:?}");
    // The flags' defaults make no directory: only a boot that gets to the compile does.
    assert!(!dir.0.join("wasmkernel").exists(), "{d:?}");
}

#[test]
fn a_taken_forward_port_exits_1_before_boot() {
    let dir = TempDir::new();
    let held = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let p = held.local_addr().unwrap().port();
    let forward = format!("{p}:80");
    let d = wait(
        host(&dir, &["/nonexistent.wasm", "--forward", &forward])
            .spawn()
            .unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    let named = format!("cannot forward 127.0.0.1:{p} to guest port 80");
    assert!(d.err.contains(&named), "{d:?}");
    // The kernel file was not read: its error would name it.
    assert!(!d.err.contains("nonexistent"), "{d:?}");
}

#[test]
fn no_kernel_and_an_unreachable_release_exits_1() {
    // Outside a checkout the default kernel comes from the release, which nobody serves.
    let dir = TempDir::new();
    let t = Instant::now();
    let child = host(&dir, &["--timeout", "5"])
        .current_dir(&dir.0)
        .spawn()
        .unwrap();
    let d = wait(child, Duration::from_secs(40));
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    assert!(d.err.contains(UNREACHABLE), "{d:?}");
    assert!(!d.err.contains("panicked"), "{d:?}");
    assert!(t.elapsed() < Duration::from_secs(40));
    // The release's folder is in the test's cache.
    let tags: Vec<_> = fs::read_dir(dir.0.join("release")).unwrap().collect();
    assert_eq!(tags.len(), 1, "{d:?}");
}

#[test]
fn without_a_home_the_downloads_go_to_the_temp_folder() {
    // HOME's cache cannot be made: its path goes through a regular file.
    let dir = TempDir::new();
    fs::write(dir.0.join("f"), "").unwrap();
    let child = host(&dir, &["--timeout", "5"])
        .env_remove("UNKERNEL_CACHE_DIR")
        .env_remove("XDG_CACHE_HOME")
        .env("HOME", dir.0.join("f/home"))
        .env("TMPDIR", &dir.0)
        .current_dir(&dir.0)
        .spawn()
        .unwrap();
    let d = wait(child, Duration::from_secs(40));
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    assert!(d.err.contains(UNREACHABLE), "{d:?}");
    let uid = fs::metadata(&dir.0).unwrap().uid();
    let temp = dir.0.join(format!("unkernel-cache-{uid}"));
    let tags: Vec<String> = fs::read_dir(&temp)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    assert!(tags.len() == 1 && tags[0].starts_with("url-"), "{tags:?}");
}

/// The `.cwasm` files of the host's compile cache in `dir`.
fn cached(dir: &TempDir) -> usize {
    let cache = dir.0.join("wasmkernel");
    fs::read_dir(cache).map_or(0, |d| {
        d.filter(|e| {
            e.as_ref()
                .is_ok_and(|e| e.path().extension().is_some_and(|x| x == "cwasm"))
        })
        .count()
    })
}

/// The CLI's grace for a stop that the kernel does not act on (`GRACE` in main.rs).
const GRACE: Duration = Duration::from_secs(2);

/// A kernel that writes "R" to stdout once it runs, then runs `rest`.
fn ready_then(rest: &str) -> Vec<u8> {
    tiny(READY, &ready_then_text(rest))
}

/// The imports and data of `ready_then`.
const READY: &str = concat!(
    r#"(import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))"#,
    r#"(import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))"#,
    r#"(data (i32.const 100) "R")"#
);

/// The code of `ready_then`: write "R", then `rest`.
fn ready_then_text(rest: &str) -> String {
    format!(
        r#"(i32.store (i32.const 0) (i32.const 100))
           (i32.store (i32.const 4) (i32.const 1))
           (drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 40)))
           {rest}"#
    )
}

/// Waits (at most 20 s) for the "R" of a `ready_then` kernel on the child's stdout.
fn wait_ready(child: &mut Child) {
    let mut out = child.stdout.take().unwrap();
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let mut b = [0u8; 1];
        let _ = tx.send(out.read_exact(&mut b).map(|()| b[0]));
    });
    let r = rx.recv_timeout(Duration::from_secs(20));
    assert_eq!(r.expect("the kernel did not start").unwrap(), b'R');
}

#[test]
fn timeout_ends_a_kernel_that_never_yields() {
    // On an empty cache, so the clock starts after the compile; then the kernel never reaches a stop point.
    let dir = TempDir::new();
    assert_eq!(cached(&dir), 0);
    let k = dir.kernel(&ready_then("(loop (br 0))"));
    let mut args = tiny_args(&k);
    args.extend(["--timeout", "1"]);
    let mut child = host(&dir, &args).spawn().unwrap();
    wait_ready(&mut child);
    // From the kernel's start: the 1 s timeout, the grace, and a tolerance for a busy machine.
    let t = Instant::now();
    let d = wait(child, Duration::from_secs(20));
    let took = t.elapsed();
    assert_eq!(d.status.code(), Some(124), "{d:?}");
    assert!(
        d.err
            .contains("[host] kernel exited: timeout after 1s (code 124)"),
        "{d:?}"
    );
    let limit = Duration::from_secs(1) + GRACE + Duration::from_millis(1500);
    assert!(took < limit, "{took:?} from the kernel's start");
    assert_eq!(cached(&dir), 1, "the run compiled the kernel");
}

#[test]
fn the_grace_exit_keeps_the_budget_line() {
    // A JIT budget of 1 and two compiles, one yield, then no stop point: the CLI ends it after the grace.
    let module = wat::parse_str(
        r#"(module (import "env" "memory" (memory 0)) (import "env" "table" (table 0 funcref))
             (func (export "f") (param i64 i64 i64 i64) (result i64) (local.get 0)))"#,
    )
    .unwrap();
    let bytes: String = module.iter().map(|b| format!("\\{b:02x}")).collect();
    let compile = |slot: u32| {
        format!(
            "(drop (call $compile (i64.const 2048) (i64.const {}) (i32.const {slot}) (i32.const 0)))",
            module.len()
        )
    };
    let (one, two) = (compile(1), compile(2));
    // Slots 1 and 2 hold a function of kwemu's type, as kwemu's stubs do.
    let jit = format!(
        r#"(type $f (func (param i64 i64 i64 i64) (result i64)))
           (import "unkernel" "kw_host_jit_caps" (func $caps (result i32)))
           (import "unkernel" "kw_host_jit_compile" (func $compile (param i64 i64 i32 i32) (result i32)))
           (func $stub (type $f) (i64.const 1))
           (elem (i32.const 1) func $stub $stub)
           (data (i32.const 2048) "{bytes}")"#
    );
    let dir = TempDir::new();
    let k = dir.kernel(&tiny_with_table(
        4,
        &format!("{READY} {jit}"),
        &format!(
            "(drop (call $caps)) {one} {two} (drop (call $yield)) {}",
            ready_then_text("(loop (br 0))")
        ),
    ));
    let mut args = tiny_args(&k);
    args.extend(["--timeout", "1", "--jit-budget", "1"]);
    let mut child = host(&dir, &args).spawn().unwrap();
    wait_ready(&mut child);
    let d = wait(child, Duration::from_secs(20));
    assert_eq!(d.status.code(), Some(124), "{d:?}");
    let line = "[host] JIT budget used up (1 modules): new code runs on the interpreter\n";
    let end = format!("{line}[host] kernel exited: timeout after 1s (code 124)\n");
    assert!(d.err.ends_with(&end), "{d:?}");
}

/// The "ran S s" of the `--stats` line: the time since the first task.
fn ran(err: &str) -> f64 {
    let line = err
        .lines()
        .find(|l| l.contains(", ran "))
        .unwrap_or_else(|| panic!("no stats line: {err}"));
    let after = &line[line.find(", ran ").unwrap() + 6..];
    after.split(' ').next().unwrap().parse().unwrap()
}

#[test]
fn the_timeout_clock_starts_after_the_compile_of_the_real_kernel() {
    let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
        eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
        return;
    };
    // An empty cache: the kernel compiles (here 0.6 s) before its first task.
    let dir = TempDir::new();
    let t = Instant::now();
    let child = host(
        &dir,
        &["--distro", "none", "--timeout", "2", "--stats", "--kernel"],
    )
    .arg(&k)
    .spawn()
    .unwrap();
    let d = wait(child, Duration::from_secs(120));
    let (took, ran) = (t.elapsed().as_secs_f64(), ran(&d.err));
    eprintln!("[test] cold cache, --timeout 2: {took:.2} s in all, ran {ran:.2} s");
    assert_eq!(d.status.code(), Some(124), "{}", d.err);
    assert_eq!(cached(&dir), 1, "the cache was not cold");
    assert!(
        ran >= 1.9,
        "the timeout counted the compile: ran {ran} s; {}",
        d.err
    );
}

#[test]
fn closed_stdout_does_not_panic() {
    let dir = TempDir::new();
    let k = dir.kernel(&tiny(
        &format!(r#"{WRITE} {YIELD} (data (i32.const 100) "line\n")"#),
        r#"(i32.store (i32.const 0) (i32.const 100))
           (i32.store (i32.const 4) (i32.const 5))
           (loop $l
             (drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 40)))
             (drop (call $yield))
             (br $l))"#,
    ));
    let t = Instant::now();
    let mut child = host(&dir, &tiny_args(&k)).spawn().unwrap();
    drop(child.stdout.take());
    let d = wait(child, Duration::from_secs(20));
    // macOS can hold the first start of a newly linked binary for seconds.
    let took = t.elapsed();
    assert!(took < Duration::from_secs(15), "{took:?}");
    assert!(d.status.code().is_some(), "ended by a signal: {d:?}");
    assert!(!d.err.contains("panicked"), "{d:?}");
    assert_eq!(d.status.code(), Some(255), "{d:?}");
    assert!(
        d.err
            .contains("[host] kernel exited: output closed (code 255)"),
        "{d:?}"
    );
}

#[test]
fn sigint_stops_the_machine_also_when_it_came_ignored() {
    // A background job of a script starts with SIGINT ignored; the JS CLI (Node) still ends on it.
    let dir = TempDir::new();
    let k = dir.kernel(&ready_then("(loop $l (drop (call $yield)) (br $l))"));
    let mut args = tiny_args(&k);
    args.extend(["--timeout", "10"]);
    let mut cmd = host(&dir, &args);
    // SAFETY: only signal(2), which is async-signal-safe, runs between fork and exec.
    unsafe {
        cmd.pre_exec(|| {
            libc::signal(libc::SIGINT, libc::SIG_IGN);
            Ok(())
        })
    };
    let mut child = cmd.spawn().unwrap();
    wait_ready(&mut child);
    signal(&child, libc::SIGINT);
    let d = wait(child, Duration::from_secs(20));
    assert_eq!(d.status.code(), Some(130), "{d:?}");
    assert!(
        d.err
            .contains("[host] kernel exited: signal SIGINT (code 130)"),
        "{d:?}"
    );
}

/// A pseudo-terminal; the child gets the slave, the test watches the modes on the master.
struct Pty {
    master: OwnedFd,
    slave: OwnedFd,
}

fn pty() -> Pty {
    let (mut m, mut s) = (-1, -1);
    use std::ptr::null_mut as null;
    // SAFETY: openpty writes two fds; name, modes and size may be null.
    assert_eq!(
        unsafe { libc::openpty(&mut m, &mut s, null(), null(), null()) },
        0
    );
    // SAFETY: both fds are new and owned by nothing else.
    let (master, slave) = unsafe { (OwnedFd::from_raw_fd(m), OwnedFd::from_raw_fd(s)) };
    // SAFETY: fcntl on an fd we own; the child must not inherit the master.
    assert_eq!(
        unsafe { libc::fcntl(m, libc::F_SETFD, libc::FD_CLOEXEC) },
        0
    );
    Pty { master, slave }
}

fn lflag(fd: &OwnedFd) -> libc::tcflag_t {
    // SAFETY: termios is plain data; tcgetattr fills it.
    let mut t: libc::termios = unsafe { std::mem::zeroed() };
    // SAFETY: a valid fd and a valid termios to fill.
    assert_eq!(unsafe { libc::tcgetattr(fd.as_raw_fd(), &mut t) }, 0);
    t.c_lflag
}

fn cooked(fd: &OwnedFd) -> bool {
    let l = lflag(fd);
    l & libc::ICANON != 0 && l & libc::ECHO != 0
}

/// `wasm` with the pty's slave as stdin and stdout; returns once the host is in raw mode.
fn on_a_terminal(dir: &TempDir, pty: &Pty, wasm: &[u8], extra: &[&str]) -> Child {
    assert!(cooked(&pty.master), "the new pty is not cooked");
    let k = dir.kernel(wasm);
    let mut args = tiny_args(&k);
    args.extend(extra);
    let mut child = host(dir, &args)
        .stdin(Stdio::from(pty.slave.try_clone().unwrap()))
        .stdout(Stdio::from(pty.slave.try_clone().unwrap()))
        .spawn()
        .unwrap();
    let t = Instant::now();
    while lflag(&pty.master) & libc::ICANON != 0 {
        if let Some(s) = child.try_wait().unwrap() {
            panic!("the host ended before raw mode: {s:?}");
        }
        assert!(t.elapsed() < Duration::from_secs(20), "no raw mode");
        thread::sleep(Duration::from_millis(10));
    }
    child
}

#[test]
fn a_mount_folder_that_is_not_there_leaves_the_terminal_cooked() {
    let (dir, pty) = (TempDir::new(), pty());
    let child = host(
        &dir,
        &["--kernel", "/no/such.wasm", "--mount", "no/such:/t"],
    )
    .stdin(Stdio::from(pty.slave.try_clone().unwrap()))
    .stdout(Stdio::from(pty.slave.try_clone().unwrap()))
    .spawn()
    .unwrap();
    let d = wait(child, Duration::from_secs(20));
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    assert!(cooked(&pty.master), "the terminal was left in raw mode");
}

fn set_size(fd: &OwnedFd, cols: u16, rows: u16) {
    let w = libc::winsize {
        ws_row: rows,
        ws_col: cols,
        ws_xpixel: 0,
        ws_ypixel: 0,
    };
    // SAFETY: TIOCSWINSZ reads one winsize.
    assert_eq!(
        unsafe { libc::ioctl(fd.as_raw_fd(), libc::TIOCSWINSZ, &w) },
        0
    );
}

fn signal(child: &Child, sig: libc::c_int) {
    // SAFETY: kill has no memory preconditions; the pid is our child's.
    assert_eq!(unsafe { libc::kill(child.id() as libc::pid_t, sig) }, 0);
}

/// Sends `sig` to the host in raw mode on a terminal: it exits with `code`, the terminal cooked.
fn restored_after(sig: libc::c_int, code: i32, name: &str) {
    let (dir, pty) = (TempDir::new(), pty());
    let child = on_a_terminal(&dir, &pty, &yielding(), &[]);
    assert_eq!(lflag(&pty.master) & libc::ECHO, 0, "raw mode keeps echo");
    signal(&child, sig);
    let d = wait(child, Duration::from_secs(20));
    assert_eq!(d.status.code(), Some(code), "{name}: {d:?}");
    assert!(
        cooked(&pty.master),
        "{name}: the terminal stayed raw: {d:?}"
    );
    let line = format!("[host] kernel exited: signal {name} (code {code})");
    assert!(d.err.contains(&line), "{d:?}");
}

#[test]
fn terminal_is_restored_after_sigterm() {
    restored_after(libc::SIGTERM, 143, "SIGTERM");
}

#[test]
fn terminal_is_restored_after_sigquit() {
    restored_after(libc::SIGQUIT, 131, "SIGQUIT");
}

#[test]
fn ctrl_right_bracket_quits_with_0() {
    let (dir, pty) = (TempDir::new(), pty());
    let child = on_a_terminal(&dir, &pty, &yielding(), &[]);
    // SAFETY: writes one byte from a live buffer to an fd we own.
    assert_eq!(
        unsafe { libc::write(pty.master.as_raw_fd(), [0x1du8].as_ptr().cast(), 1) },
        1
    );
    let d = wait(child, Duration::from_secs(20));
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(
        d.err.contains("\n[host] Ctrl-] pressed, exiting\n"),
        "{d:?}"
    );
    assert!(
        d.err.contains("[host] kernel exited: user quit (code 0)"),
        "{d:?}"
    );
    assert!(cooked(&pty.master), "the terminal stayed raw: {d:?}");
}

/// Exits 5 when it starts at 100x30, 3 at another size than 80x24; else writes "R" and exits 0
/// once the size is 100x30.
fn size_watcher() -> Vec<u8> {
    tiny(
        &format!(
            r#"{YIELD} {WRITE} (data (i32.const 100) "R")
               (import "unkernel" "wasm_driver_console_size" (func $size (result i32)))"#
        ),
        r#"(if (i32.eq (call $size) (i32.const 0x1e0064)) (then (call $exit (i32.const 5))))
           (if (i32.ne (call $size) (i32.const 0x180050)) (then (call $exit (i32.const 3))))
           (i32.store (i32.const 0) (i32.const 100))
           (i32.store (i32.const 4) (i32.const 1))
           (drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 40)))
           (loop $l (drop (call $yield)) (br_if $l (i32.ne (call $size) (i32.const 0x1e0064))))
           (call $exit (i32.const 0))"#,
    )
}

/// Reads `fd` until `needle` came, at most 20 s.
fn read_until(fd: &OwnedFd, needle: &[u8]) {
    let (mut got, t) = (Vec::new(), Instant::now());
    while !got.windows(needle.len()).any(|w| w == needle) {
        assert!(
            t.elapsed() < Duration::from_secs(20),
            "no {needle:?} in {got:?}"
        );
        let mut p = libc::pollfd {
            fd: fd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        let mut buf = [0u8; 256];
        // SAFETY: one valid pollfd; read fills at most buf.len() bytes of a live buffer.
        let n = unsafe {
            if libc::poll(&mut p, 1, 100) <= 0 {
                continue;
            }
            libc::read(fd.as_raw_fd(), buf.as_mut_ptr().cast(), buf.len())
        };
        if n > 0 {
            got.extend_from_slice(&buf[..n as usize]);
        }
    }
}

#[test]
fn the_window_size_follows_sigwinch_unless_size_is_given() {
    let (dir, pty) = (TempDir::new(), pty());
    set_size(&pty.master, 80, 24);
    let child = on_a_terminal(&dir, &pty, &size_watcher(), &["--timeout", "10"]);
    read_until(&pty.master, b"R");
    set_size(&pty.master, 100, 30);
    signal(&child, libc::SIGWINCH);
    let d = wait(child, Duration::from_secs(20));
    // 124: the kernel never saw the new size.
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    let k = dir.kernel(&size_watcher());
    let mut args = tiny_args(&k);
    args.extend(["--size", "100x30", "--timeout", "10"]);
    let d = wait(host(&dir, &args).spawn().unwrap(), Duration::from_secs(20));
    assert_eq!(d.status.code(), Some(5), "{d:?}");
}

/// Each way out of a real kernel, with the flags, codes and lines of upstream's host (`js/cli.ts`).
#[test]
fn exit_codes_on_the_real_kernel() {
    let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
        eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
        return;
    };
    // The rows ran from the root of an unkernel checkout.
    let root = std::env::var_os("UNKERNEL_DIR")
        .expect("set UNKERNEL_DIR to an unkernel checkout (the rows run in it)");
    let root = Path::new(&root);
    let input = |cmd: &str| format!(r"{{3}}echo ok-$((6*7))\n{{1}}{cmd}\n");
    let (off, halt, reboot) = (input("poweroff -f"), input("halt -f"), input("reboot -f"));
    let rows: [(&str, Vec<&str>, i32, &str); 5] = [
        (
            "poweroff",
            vec!["--timeout", "60", "--input", &off],
            0,
            "halt",
        ),
        ("halt", vec!["--timeout", "60", "--input", &halt], 1, "halt"),
        (
            "reboot",
            vec!["--timeout", "60", "--input", &reboot],
            2,
            "halt",
        ),
        (
            "panic",
            vec![
                "--timeout",
                "60",
                "--append",
                "console=hvc0 rdinit=/bin/false",
            ],
            253,
            "panic: Attempted to kill init! exitcode=0x00000100",
        ),
        ("timeout", vec!["--timeout", "3"], 124, "timeout after 3s"),
    ];
    // One cache for the rows, not the user's.
    let dir = TempDir::new();
    for (id, flags, code, reason) in rows {
        let t = Instant::now();
        let child = Command::new(BIN)
            .arg("--kernel")
            .arg(&k)
            .args(["--distro", "none", "--no-net", "--no-vsock"])
            .args(&flags)
            .env("XDG_CACHE_HOME", &dir.0)
            .current_dir(root)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let d = wait(child, Duration::from_secs(120));
        let line = format!("[host] kernel exited: {reason} (code {code})");
        eprintln!(
            "[test] {id}: code {:?} in {:.1} s; {}",
            d.status.code(),
            t.elapsed().as_secs_f64(),
            d.err.lines().last().unwrap_or_default()
        );
        assert_eq!(d.status.code(), Some(code), "{id}: {d:?}");
        assert!(d.err.ends_with(&format!("{line}\n")), "{id}: {d:?}");
        if code <= 2 {
            assert!(d.out.contains("ok-42"), "{id}: {d:?}");
        }
        if id == "panic" {
            // The kernel's own line on the console, and the host's line with the panic text of fd 2.
            let text = "Attempted to kill init! exitcode=0x00000100";
            let key = format!("Kernel panic - not syncing: {text}");
            assert!(d.out.contains(&key) || d.err.contains(&key), "{id}: {d:?}");
            assert!(
                d.err.contains(&format!("[host] kernel panic: {text}\n")),
                "{id}: {d:?}"
            );
        }
    }
}

/// N8 of upstream's host: `{sync}` with a data disk logs the time to the block flush, at 1, 2
/// and 4 CPUs, and with JIT resets while the syncs run.
#[test]
fn sync_logs_a_block_flush() {
    let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
        eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
        return;
    };
    // The guest's sync FLUSHes only a mounted file system: /data must be up first.
    let once = r"{8}echo x > /data/s\n{sync}{3}poweroff -f\n";
    // A busy shell loop uses up the small JIT budget, so resets come between the syncs.
    let busy = r"{8}echo x > /data/s; (i=0; while [ $i -lt 200000 ]; do i=$((i+1)); done) &\n{sync}{2}{sync}{2}{sync}{3}poweroff -f\n";
    let rows: [(&str, &[&str], &str, usize); 4] = [
        ("1", &[], once, 1),
        ("2", &[], once, 1),
        ("4", &[], once, 1),
        ("2", &["--jit-budget", "64"], busy, 3),
    ];
    for (cpus, more, input, syncs) in rows {
        let row = format!("--cpus {cpus} {}", more.join(" "))
            .trim_end()
            .to_string();
        let dir = TempDir::new();
        let data = dir.0.join("d.img");
        let child = host(&dir, &["--distro", "none", "--timeout", "60"])
            .args(["--cpus", cpus])
            .args(more)
            .args(["--no-net", "--no-vsock", "--input", input, "--kernel"])
            .arg(&k)
            .arg("--data")
            .arg(&data)
            .spawn()
            .unwrap();
        let d = wait(child, Duration::from_secs(120));
        let host_lines: Vec<&str> = d.err.lines().filter(|l| l.starts_with("[host]")).collect();
        eprintln!("[test] {row}: {host_lines:#?}");
        assert_eq!(d.status.code(), Some(0), "{row}: {d:?}");
        let at = |prefix: &str| host_lines.iter().position(|l| l.starts_with(prefix));
        let requested = at("[host] sync requested").unwrap_or_else(|| panic!("{row}: {d:?}"));
        let flushed =
            at("[host] sync: block flush after ").unwrap_or_else(|| panic!("{row}: {d:?}"));
        assert!(requested < flushed, "{row}: {d:?}");
        let flushes: Vec<&&str> = host_lines
            .iter()
            .filter(|l| l.starts_with("[host] sync: block flush after "))
            .collect();
        assert_eq!(flushes.len(), syncs, "{row}: {d:?}");
        assert!(flushes.iter().all(|l| l.ends_with(" ms")), "{row}: {d:?}");
        // The line before the request is empty, as Node writes it.
        assert!(
            d.err.contains("\n\n[host] sync requested\n"),
            "{row}: {d:?}"
        );
        assert!(d.out.contains("echo x > /data/s"), "{row}: {d:?}");
        if !more.is_empty() {
            let reset = host_lines
                .iter()
                .any(|l| l.starts_with("[host] jit reset:"));
            assert!(reset, "{row}: {d:?}");
        }
    }
}

/// The kernel set beside `UNKERNEL_TEST_KERNEL`: its bundle's `initramfs/base-test.cpio`.
fn base_test(kernel: &std::ffi::OsStr) -> Option<PathBuf> {
    let b = Path::new(kernel).parent()?.parent()?;
    Some(b.join("initramfs/base-test.cpio")).filter(|i| i.is_file())
}

#[test]
fn wasi_with_no_vsock_is_refused_by_the_binary() {
    let dir = TempDir::new();
    let d = wait(
        host(&dir, &["k.wasm", "--wasi", "--no-vsock"])
            .spawn()
            .unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(255), "{d:?}");
    let want = "[host] --wasi needs vsock (kwwasi connects over it); drop --no-vsock";
    assert_eq!(d.err.lines().collect::<Vec<_>>(), [want], "{d:?}");
    assert!(d.out.is_empty(), "{d:?}");
}

/// `--shm` gives kwtest the device: its kwshm checks run instead of being skipped.
#[test]
fn shm_lets_kwtest_check_kwshm() {
    let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
        eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
        return;
    };
    let Some(initrd) = base_test(&k) else {
        eprintln!("skipped: no initramfs/base-test.cpio beside the kernel's bundle");
        return;
    };
    let dir = TempDir::new();
    let child = host(
        &dir,
        &["--distro", "none", "--no-net", "--shm", "--timeout", "120"],
    )
    .args([
        "--append",
        "console=hvc0 rdinit=/usr/bin/kwtest",
        "--initrd",
    ])
    .arg(&initrd)
    .arg("--kernel")
    .arg(&k)
    .spawn()
    .unwrap();
    let d = wait(child, Duration::from_secs(240));
    eprintln!("[test] {}", d.out);
    assert!(d.out.contains("ok   kwshm: export id"), "{d:?}");
    assert!(d.out.contains("kwtest: 0 failure(s)"), "{d:?}");
    assert_eq!(d.status.code(), Some(0), "{d:?}");
}

/// `--wasi` runs a module from the guest's console: it writes "hi" and exits 42.
#[test]
fn wasi_runs_a_program_from_the_console() {
    let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
        eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
        return;
    };
    let wasm = wat::parse_str(
        r#"(module
          (import "wasi_snapshot_preview1" "fd_write" (func $w (param i32 i32 i32 i32) (result i32)))
          (import "wasi_snapshot_preview1" "proc_exit" (func $x (param i32)))
          (memory (export "memory") 1)
          (data (i32.const 8) "hi\0a")
          (data (i32.const 0) "\08\00\00\00\03\00\00\00")
          (func (export "_start")
            (drop (call $w (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 32)))
            (call $x (i32.const 42))))"#,
    )
    .unwrap();
    let octal: String = wasm.iter().map(|b| format!("\\{b:03o}")).collect();
    let input = format!(
        r"{{3}}printf '{octal}' > /tmp/m.wasm\nchmod +x /tmp/m.wasm\n/tmp/m.wasm\necho rc=$?\n{{2}}poweroff -f\n"
    );
    let dir = TempDir::new();
    let child = host(
        &dir,
        &["--distro", "none", "--no-net", "--wasi", "--timeout", "120"],
    )
    .args(["--input", &input, "--kernel"])
    .arg(&k)
    .spawn()
    .unwrap();
    let d = wait(child, Duration::from_secs(240));
    eprintln!("[test] {}", d.out);
    assert!(d.out.contains("hi\r\n") || d.out.contains("hi\n"), "{d:?}");
    assert!(d.out.contains("rc=42"), "{d:?}");
}

/// A many-CPU kernel: CPU 0 starts CPU 1 and exits 0 (the host's SMP imports, as machine.rs's).
fn smp_kernel_that_exits() -> Vec<u8> {
    wat::parse_str(
        r#"(module
          (import "env" "memory" (memory 1 65536 shared))
          (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
          (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
          (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
          (import "unkernel" "wasm_cpu_count" (func $count (result i32)))
          (import "unkernel" "wasm_cpu_start" (func $start (param i32 i64) (result i32)))
          (import "unkernel" "wasm_init_flag" (func $flag (result i64)))
          (table (export "__indirect_function_table") 1 funcref)
          (global (export "wasm_host_irqs") i32 (i32.const 1024))
          (global (export "__wasm_init_memory_flag") i32 (i32.const 2048))
          (global (export "kw_prof") i32 (i32.const 3072))
          (global (export "_end") i32 (i32.const 8192))
          (func (export "ret_from_fork") (param i64 i64) unreachable)
          (func (export "_start")
            (i32.atomic.store (i32.const 2048) (i32.const 2))
            (i32.store (i32.const 3072) (i32.const 2))
            (i32.store (i32.const 3128) (i32.const 1024))
            (i32.store (i32.const 3132) (i32.const 1088))
            (i32.store (i32.const 3136) (i32.const 1152))
            (i32.store (i32.const 3140) (i32.const 1216))
            (drop (call $start (i32.const 1) (i64.const 0)))
            (call $exit (i32.const 0)))
          (func (export "kw_secondary_entry") (param i64)
            (loop $idle
              (drop (memory.atomic.wait32 (i32.const 1088) (i32.const 0) (i64.const -1)))
              (drop (call $yield))
              (br $idle))))"#,
    )
    .unwrap()
}

#[test]
fn cpus_2_prints_the_per_cpu_jit_lines() {
    let dir = TempDir::new();
    let k = dir.kernel(&smp_kernel_that_exits());
    let mut a = tiny_args(&k);
    a.extend(["--cpus", "2", "--stats"]);
    let d = wait(host(&dir, &a).spawn().unwrap(), Duration::from_secs(30));
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    for want in [
        "[host] jit: not in this kernel\n",
        "[host] jit cpu0: not in this kernel\n",
        "[host] jit cpu1: not in this kernel\n",
    ] {
        assert!(d.err.contains(want), "{d:?}");
    }
    assert!(!d.err.contains("jit cpu2"), "{d:?}");
}

#[test]
fn cpus_33_exits_255_with_nodes_text() {
    let dir = TempDir::new();
    for bad in ["33", "0", "x"] {
        let d = wait(
            host(&dir, &["k.wasm", "--cpus", bad]).spawn().unwrap(),
            Duration::from_secs(20),
        );
        assert_eq!(d.status.code(), Some(255), "{d:?}");
        assert_eq!(d.err, "[host] --cpus N: 1 to 32 CPUs\n", "{d:?}");
    }
}

#[test]
fn cpus_above_the_host_threads_warns() {
    let dir = TempDir::new();
    let k = dir.kernel(&tiny("", "(call $exit (i32.const 0))"));
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut a = tiny_args(&k);
    a.extend(["--cpus", "32"]);
    let d = wait(host(&dir, &a).spawn().unwrap(), Duration::from_secs(30));
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    let warning = format!(
        "[host] warning: 32 CPUs on {threads} host CPU thread{} (std::thread::available_parallelism()): the CPUs take turns, and waits for another CPU (IPIs, TLB shootdowns) get slow\n",
        if threads == 1 { "" } else { "s" }
    );
    assert_eq!(d.err.contains(&warning), 32 > threads, "{d:?}");
    // And with as many CPUs as threads, no warning.
    let n = threads.min(32).to_string();
    let mut a = tiny_args(&k);
    a.extend(["--cpus", &n]);
    let d = wait(host(&dir, &a).spawn().unwrap(), Duration::from_secs(30));
    assert!(!d.err.contains("warning"), "{d:?}");
}

/// The host in `dir` as its current folder, so that the snapshot files are named relative to it.
fn host_in(dir: &TempDir, args: &[&str]) -> Command {
    let mut c = host(dir, args);
    c.current_dir(&dir.0);
    c
}

fn real_kernel() -> Option<std::ffi::OsString> {
    let k = std::env::var_os("UNKERNEL_TEST_KERNEL");
    if k.is_none() {
        eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
    }
    k
}

/// `--distro none --no-net` on the real kernel, with `extra` flags and `input` typed at the console.
fn real_run(dir: &TempDir, k: &std::ffi::OsStr, extra: &[&str], input: &str) -> Done {
    let child = host_in(dir, &["--distro", "none", "--no-net", "--timeout", "120"])
        .args(extra)
        .args(["--input", input, "--kernel"])
        .arg(k)
        .spawn()
        .unwrap();
    wait(child, Duration::from_secs(300))
}

fn host_lines(d: &Done) -> Vec<&str> {
    d.err.lines().filter(|l| l.starts_with("[host]")).collect()
}

#[test]
fn help_lists_aslr() {
    let dir = TempDir::new();
    let d = wait(
        host(&dir, &["--help"]).spawn().unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(d.out.contains("[--aslr]"), "{d:?}");
}

/// `--aslr` turns the guest's randomization on: new bundles write 0 to randomize_va_space.
#[test]
fn aslr_turns_randomization_on() {
    let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
        eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
        return;
    };
    let Some(initrd) = base_test(&k) else {
        eprintln!("skipped: no initramfs/base-test.cpio beside the kernel's bundle");
        return;
    };
    let run = |aslr: bool| {
        let dir = TempDir::new();
        let mut h = host(&dir, &["--distro", "none", "--no-net", "--timeout", "120"]);
        if aslr {
            h.arg("--aslr");
        }
        let input = "{3}echo \"G=$(grep -c kw.aslr /init)\"; echo \"V=$(cat /proc/sys/kernel/randomize_va_space)\"; echo \"C=$(cat /proc/cmdline)\"\n{2}poweroff -f\n";
        let child = h
            .args(["--input", input, "--initrd"])
            .arg(&initrd)
            .arg("--kernel")
            .arg(&k)
            .spawn()
            .unwrap();
        let d = wait(child, Duration::from_secs(240));
        eprintln!("[test] aslr={aslr}: {}", d.out);
        d.out
    };
    let field = |out: &str, key: &str| {
        out.lines()
            .find_map(|l| l.trim_end().strip_prefix(key).map(str::to_string))
            .unwrap_or_default()
    };
    let off = run(false);
    let new_bundle = field(&off, "G=").parse::<u32>().unwrap_or(0) >= 1;
    assert_eq!(
        field(&off, "V="),
        if new_bundle { "0" } else { "2" },
        "{off}"
    );
    let on = run(true);
    assert_eq!(field(&on, "V="), "2", "{on}");
    assert!(field(&on, "C=").ends_with(" kw.aslr=1"), "{on}");
}

#[test]
fn help_lists_restore_and_the_tokens() {
    let dir = TempDir::new();
    let d = wait(
        host(&dir, &["--help"]).spawn().unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    for s in [
        "[--restore FILE]",
        "{save=FILE} in --input saves the running machine to FILE",
        "{suspend=FILE} saves it and stops it",
        "--restore FILE resumes one instead of booting",
    ] {
        assert!(d.out.contains(s), "{s}");
    }
    assert!(
        !d.out.contains("saved snapshots ({save}, --restore)"),
        "{d:?}"
    );
}

#[test]
fn a_missing_or_corrupt_restore_file_exits_1_with_nodes_line() {
    let dir = TempDir::new();
    let d = wait(
        host_in(&dir, &["k.wasm", "--restore", "x.kwsnap"])
            .spawn()
            .unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    let line = d.err.lines().next().unwrap();
    assert!(
        line.starts_with("[host] cannot load the snapshot x.kwsnap: ")
            && line.contains("No such file or directory"),
        "{d:?}"
    );
    assert_eq!(d.err.lines().count(), 1, "{d:?}");
    fs::write(dir.0.join("bad.kwsnap"), b"not a snapshot at all").unwrap();
    let d = wait(
        host_in(&dir, &["k.wasm", "--restore", "bad.kwsnap"])
            .spawn()
            .unwrap(),
        Duration::from_secs(20),
    );
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    assert_eq!(
        d.err,
        "[host] cannot load the snapshot bad.kwsnap: not an unkernel snapshot\n"
    );
}

/// `[host] snapshot: FILE, X.X MiB of Y MiB (F MiB free left out, parked and copied in T ms,
/// written in W ms)`, as Node prints it.
fn is_snapshot_line(l: &str, file: &str, mem: u32) -> bool {
    let Some(rest) = l.strip_prefix(&format!("[host] snapshot: {file}, ")) else {
        return false;
    };
    let Some((size, rest)) = rest.split_once(&format!(" MiB of {mem} MiB (")) else {
        return false;
    };
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let Some((whole, frac)) = size.split_once('.') else {
        return false;
    };
    let Some(rest) = rest.split_once(" MiB free left out, parked and copied in ") else {
        return false;
    };
    let (free, rest) = rest;
    let Some((t, rest)) = rest.split_once(" ms, written in ") else {
        return false;
    };
    let Some(w) = rest.strip_suffix(" ms)") else {
        return false;
    };
    digits(whole) && digits(frac) && frac.len() == 1 && [free, t, w].iter().all(|s| digits(s))
}

#[test]
fn suspend_then_restore() {
    let Some(k) = real_kernel() else { return };
    let dir = TempDir::new();
    let one = real_run(
        &dir,
        &k,
        &["--mem", "512"],
        r"{4}(while :; do sleep 1; done) & echo armed\n{2}{suspend=a.kwsnap}",
    );
    let lines = host_lines(&one);
    eprintln!("[test] run 1: {lines:#?}");
    assert_eq!(one.status.code(), Some(0), "{one:?}");
    assert!(one.out.contains("armed"), "{one:?}");
    let at = lines
        .iter()
        .position(|l| is_snapshot_line(l, "a.kwsnap", 512))
        .unwrap_or_else(|| panic!("{one:?}"));
    assert!(
        one.err.starts_with("\n[host] snapshot: a.kwsnap, "),
        "{one:?}"
    );
    assert_eq!(
        lines.last(),
        Some(&"[host] kernel exited: stopped after a snapshot (code 0)"),
        "{one:?}"
    );
    assert!(at + 1 == lines.len() - 1, "{lines:?}");
    let two = real_run(
        &dir,
        &k,
        &["--restore", "a.kwsnap"],
        r"{2}echo got-kept\n{1}jobs\n{2}poweroff -f\n",
    );
    let lines = host_lines(&two);
    eprintln!("[test] run 2: {lines:#?}");
    assert_eq!(two.status.code(), Some(0), "{two:?}");
    assert!(
        lines.contains(&"[host] restoring a.kwsnap (512 MiB)"),
        "{two:?}"
    );
    assert!(two.out.contains("got-kept"), "{two:?}");
    assert!(two.out.contains("Running"), "{two:?}");
}

#[test]
fn save_runs_on_and_saves_queue_in_order() {
    let Some(k) = real_kernel() else { return };
    let dir = TempDir::new();
    let d = real_run(
        &dir,
        &k,
        &["--mem", "512"],
        r"{4}{save=a.kwsnap}{save=b.kwsnap}echo after-saves\n{2}poweroff -f\n",
    );
    let lines = host_lines(&d);
    eprintln!("[test] {lines:#?}");
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    let a = lines
        .iter()
        .position(|l| is_snapshot_line(l, "a.kwsnap", 512));
    let b = lines
        .iter()
        .position(|l| is_snapshot_line(l, "b.kwsnap", 512));
    let (a, b) = (a.expect("a"), b.expect("b"));
    assert!(a < b, "{lines:?}");
    assert!(d.out.contains("after-saves"), "{d:?}");
    assert!(dir.0.join("a.kwsnap").is_file() && dir.0.join("b.kwsnap").is_file());
    let exit = lines
        .iter()
        .position(|l| l.starts_with("[host] kernel exited"));
    assert!(b < exit.unwrap(), "{lines:?}");
}

#[test]
fn a_failed_save_prints_nodes_line() {
    let Some(k) = real_kernel() else { return };
    let dir = TempDir::new();
    let d = real_run(
        &dir,
        &k,
        &["--mem", "512"],
        r"{4}{save=nowhere/a.kwsnap}echo still-here\n{2}poweroff -f\n",
    );
    let lines = host_lines(&d);
    eprintln!("[test] {lines:#?}");
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(
        d.err.contains("\n[host] snapshot failed: ") && d.err.contains("No such file or directory"),
        "{d:?}"
    );
    assert!(d.out.contains("still-here"), "{d:?}");
}

#[test]
fn a_failed_suspend_runs_on() {
    let Some(k) = real_kernel() else { return };
    let dir = TempDir::new();
    let d = real_run(
        &dir,
        &k,
        &["--mem", "512"],
        r"{4}{suspend=nowhere/a.kwsnap}{2}echo still-here\n{2}poweroff -f\n",
    );
    eprintln!("[test] {:#?}", host_lines(&d));
    assert!(d.err.contains("\n[host] snapshot failed: "), "{d:?}");
    assert!(d.out.contains("still-here"), "{d:?}");
    assert!(!d.err.contains("stopped after a snapshot"), "{d:?}");
}

#[test]
fn a_restore_with_cpus_above_the_host_warns_once() {
    let Some(k) = real_kernel() else { return };
    if thread::available_parallelism().map_or(1, |n| n.get()) >= 32 {
        return;
    }
    let dir = TempDir::new();
    let one = real_run(
        &dir,
        &k,
        &["--mem", "512"],
        r"{4}echo up\n{2}{suspend=a.kwsnap}",
    );
    assert_eq!(one.status.code(), Some(0), "{one:?}");
    let two = real_run(
        &dir,
        &k,
        &["--restore", "a.kwsnap", "--cpus", "32"],
        r"{2}poweroff -f\n",
    );
    let n = two
        .err
        .lines()
        .filter(|l| l.starts_with("[host] warning:"))
        .count();
    assert_eq!(n, 1, "{two:?}");
}

#[cfg(feature = "zstd")]
#[test]
fn a_zstd_snapshot_restores() {
    let Some(k) = real_kernel() else { return };
    let dir = TempDir::new();
    let one = real_run(
        &dir,
        &k,
        &["--mem", "512"],
        r"{4}echo up\n{2}{suspend=a.kwsnap}",
    );
    assert_eq!(one.status.code(), Some(0), "{one:?}");
    let snap = wasmkernel::Snapshot::read_file(&dir.0.join("a.kwsnap")).unwrap();
    snap.write_file_zstd(&dir.0.join("z.kwsnap"), 1).unwrap();
    let two = real_run(
        &dir,
        &k,
        &["--restore", "z.kwsnap"],
        r"{2}echo got-zstd\n{2}poweroff -f\n",
    );
    assert_eq!(two.status.code(), Some(0), "{two:?}");
    assert!(two.out.contains("got-zstd"), "{two:?}");
}

#[test]
fn mem_initrd_and_append_are_ignored_on_a_restore() {
    let Some(k) = real_kernel() else { return };
    let dir = TempDir::new();
    let one = real_run(
        &dir,
        &k,
        &["--mem", "512"],
        r"{4}echo up\n{2}{suspend=a.kwsnap}",
    );
    assert_eq!(one.status.code(), Some(0), "{one:?}");
    let two = real_run(
        &dir,
        &k,
        &[
            "--restore",
            "a.kwsnap",
            "--mem",
            "128",
            "--initrd",
            "none",
            "--append",
            "console=hvc0 rdinit=/nonexistent",
        ],
        r"{2}echo got-kept\n{2}poweroff -f\n",
    );
    eprintln!("[test] {:#?}", host_lines(&two));
    assert_eq!(two.status.code(), Some(0), "{two:?}");
    assert!(
        host_lines(&two).contains(&"[host] restoring a.kwsnap (512 MiB)"),
        "{two:?}"
    );
    assert!(two.out.contains("got-kept"), "{two:?}");
}

#[test]
fn cpus_defaults_to_the_snapshots_and_another_count_is_refused() {
    let Some(k) = real_kernel() else { return };
    let Some(smp) = std::env::var_os("UNKERNEL_TEST_SMP_KERNEL") else {
        eprintln!("skipped: set UNKERNEL_TEST_SMP_KERNEL");
        return;
    };
    let dir = TempDir::new();
    let one = real_run(
        &dir,
        &smp,
        &["--mem", "512", "--cpus", "2"],
        r"{6}echo smp-up\n{2}{suspend=s.kwsnap}",
    );
    assert_eq!(one.status.code(), Some(0), "{one:?}");
    let two = real_run(
        &dir,
        &smp,
        &["--restore", "s.kwsnap"],
        r"{2}echo got-smp-2\n{2}poweroff -f\n",
    );
    eprintln!("[test] {:#?}", host_lines(&two));
    assert_eq!(two.status.code(), Some(0), "{two:?}");
    assert!(
        host_lines(&two).contains(&"[host] restoring s.kwsnap (512 MiB, 2 CPUs)"),
        "{two:?}"
    );
    assert!(two.out.contains("got-smp-2"), "{two:?}");
    let three = real_run(&dir, &smp, &["--restore", "s.kwsnap", "--cpus", "1"], "");
    assert_eq!(three.status.code(), Some(1), "{three:?}");
    assert!(
        three
            .err
            .contains("snapshot: the snapshot has 2 CPUs, this machine has 1"),
        "{three:?}"
    );
    let _ = k;
}

/// A `{save=}` whose write (about 0.2 s) outlasts the run: the guest powers off once the copy
/// is taken, and `main` waits for the file before its exit line.
#[test]
fn the_exit_waits_for_the_file() {
    let Some(k) = real_kernel() else { return };
    let dir = TempDir::new();
    let d = real_run(
        &dir,
        &k,
        &["--mem", "2048"],
        r"{4}mkdir -p /mnt/t\nmount -t tmpfs -o size=400m tmpfs /mnt/t\nyes abcdefghijklmnopqrstuvwxyz | head -c 314572800 > /mnt/t/big\necho filled\n{40}{save=big.kwsnap}{0.1}poweroff -f\n",
    );
    let lines = host_lines(&d);
    eprintln!("[test] {lines:#?}");
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(d.out.contains("filled"), "{d:?}");
    let snap = lines
        .iter()
        .position(|l| l.starts_with("[host] snapshot: big.kwsnap, "))
        .unwrap_or_else(|| panic!("{d:?}"));
    let exit = lines
        .iter()
        .position(|l| l.starts_with("[host] kernel exited"))
        .unwrap_or_else(|| panic!("{d:?}"));
    assert!(snap < exit, "{lines:?}");
    let s = wasmkernel::Snapshot::read_file(&dir.0.join("big.kwsnap")).unwrap();
    assert_eq!(s.memory_bytes(), 2048 << 20);
    assert!(
        fs::metadata(dir.0.join("big.kwsnap")).unwrap().len() > 300 << 20,
        "the file is smaller than its tmpfs file"
    );
}

/// `--zram` and `--zswap` give the guest swap (kw.zram=, zswap.enabled=1 kw.swapfile=).
#[test]
fn swap_flags_give_the_guest_swap() {
    let Some(k) = real_kernel() else { return };
    let dir = TempDir::new();
    let d = real_run(
        &dir,
        &k,
        &["--zram"],
        r"{8}cat /proc/swaps\n{2}poweroff -f\n",
    );
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    assert!(d.out.contains("/dev/zram0"), "{d:?}");
    let img = dir.0.join("d.img");
    let input = r"{8}cat /proc/swaps; cat /sys/module/zswap/parameters/enabled\n{2}poweroff -f\n";
    let d = real_run(
        &dir,
        &k,
        &["--zswap=16", "--data", img.to_str().unwrap()],
        input,
    );
    assert_eq!(d.status.code(), Some(0), "{d:?}");
    let row = d.out.lines().find(|l| l.starts_with("/data/swapfile"));
    let size = row.and_then(|l| l.split_whitespace().nth(2));
    // 16 MiB less the swap header's page.
    assert_eq!(size, Some("16380"), "{d:?}");
    assert!(d.out.lines().any(|l| l.trim() == "Y"), "{d:?}");
}

/// A copy of the program signed ad hoc with no entitlements, as `cargo build` leaves one:
/// Hypervisor.framework refuses it (a copy with no signature at all is killed on arm64 macOS).
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn without_the_entitlement(dir: &TempDir) -> PathBuf {
    let copy = dir.0.join("wasmkernel-plain");
    fs::copy(BIN, &copy).unwrap();
    let signed = Command::new("codesign")
        .args(["-s", "-", "-f"])
        .arg(&copy)
        .stderr(Stdio::null())
        .status()
        .unwrap();
    assert!(signed.success(), "codesign: {signed}");
    copy
}

/// Whether a kernel file imports the lane's probe: set R's do, set Q's have no such name.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn imports_the_probe(kernel: &std::ffi::OsStr) -> bool {
    let name = b"\x16wasm_driver_wkcpu_init";
    fs::read(kernel)
        .unwrap()
        .windows(name.len())
        .any(|w| w == name)
}

/// `--cpu-engine auto` without the entitlement runs kwtest on kwemu, with the off line: on set R
/// after the SMP kernel is derived for the lane, on set Q (no lane support) with the UP kernel.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn auto_without_the_entitlement_runs_kwemu() {
    let Some(k) = real_kernel() else { return };
    let Some(initrd) = base_test(&k) else {
        eprintln!("skipped: no initramfs/base-test.cpio beside the kernel's bundle");
        return;
    };
    let dir = TempDir::new();
    let plain = without_the_entitlement(&dir);
    let child = host_bin(
        &plain,
        &dir,
        &["--distro", "none", "--no-net", "--timeout", "600"],
    )
    .args(["--cpu-engine", "auto"])
    .args([
        "--append",
        "console=hvc0 rdinit=/usr/bin/kwtest",
        "--initrd",
    ])
    .arg(&initrd)
    .arg("--kernel")
    .arg(&k)
    .spawn()
    .unwrap();
    let d = wait(child, Duration::from_secs(900));
    eprintln!("[test] {}", d.out);
    let lines = host_lines(&d);
    let derived = lines
        .iter()
        .any(|l| l.starts_with("[host] SMP kernel from the bundle's patch"));
    if imports_the_probe(&k) {
        let off = "[host] native lane: off (no hypervisor entitlement); kwemu runs user code";
        assert!(lines.contains(&off), "{d:?}");
        // The lane asks for the SMP kernel, which the bundle's patch gives on one CPU too.
        assert!(derived, "{d:?}");
        assert!(d.out.contains("wkcpu: native lane off"), "{d:?}");
    } else {
        // Refused before any kernel is swapped for the lane: the UP kernel, which has no wkcpu.
        let off = "[host] native lane: off (this kernel has no lane support); kwemu runs user code";
        assert!(lines.contains(&off), "{d:?}");
        assert!(!derived, "{d:?}");
        assert!(!d.out.contains("wkcpu:"), "{d:?}");
    }
    assert!(d.out.contains("kwtest: 0 failure(s)"), "{d:?}");
    assert_eq!(d.status.code(), Some(0), "{d:?}");
}

/// `--cpu-engine native` without the entitlement ends the start with exit 1 and the reason.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn native_without_the_entitlement_is_a_start_error() {
    let dir = TempDir::new();
    let probe = r#"(import "unkernel" "wasm_driver_wkcpu_init" (func $probe (result i32)))"#;
    let kernel = dir.kernel(&shared_tiny(
        probe,
        "(drop (call $probe)) (call $exit (i32.const 0))",
    ));
    let plain = without_the_entitlement(&dir);
    let child = host_bin(&plain, &dir, &tiny_args(&kernel))
        .args(["--cpu-engine", "native"])
        .spawn()
        .unwrap();
    let d = wait(child, Duration::from_secs(60));
    assert_eq!(d.status.code(), Some(1), "{d:?}");
    let want = "[host] kernel exited: native lane: no hypervisor entitlement (code 1)";
    assert_eq!(host_lines(&d).last(), Some(&want), "{d:?}");
}
