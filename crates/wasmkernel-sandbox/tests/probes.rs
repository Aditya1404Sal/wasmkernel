// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Measurements run by hand (`-- --ignored --nocapture`): the room between the host's task count
//! and the guest's (`headroom`, Ruling 10), the mappings of a busy sandbox (`maps_at_cpus`,
//! L17, Linux) and the acceptance numbers F1 to F9, F11 (`numbers`) and F12 (`numbers_idle`, in
//! its own process: run each with `--exact`). `WASMKERNEL_NUMBERS_DISK_MIB` gives `numbers`'
//! sandboxes a data disk of that size.

mod common;

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::thread;
use std::time::Duration;

use common::{config, test_set};
use wasmkernel_sandbox::{Cmd, Limits, Sandboxes, Stream};

/// A root bomb up to `threads-max` 480 (512 less the first headroom), printing the guest's thread
/// count (`/proc/loadavg`'s 4th field) before each fork; builtins only, so the count is the bomb's.
const HEADROOM_BOMB: &str = r#"echo 480 > /proc/sys/kernel/threads-max; i=0
while [ $i -lt 1000 ]; do read l < /proc/loadavg; echo "$l"; sleep 60 & i=$((i+1)); done"#;

/// The guest's thread count in a `/proc/loadavg` line: the total of its 4th field.
fn guest_threads(line: &str) -> Option<u32> {
    line.split_whitespace()
        .nth(3)?
        .split_once('/')?
        .1
        .parse()
        .ok()
}

#[test]
#[ignore = "a measurement, run by hand"]
fn headroom() {
    let Some(set) = test_set() else { return };
    for cpus in [1, 2, 4] {
        let mut c = config(&set);
        c.cpus = cpus;
        // Far above the bomb's 480, so the host's cap cannot end it.
        c.limits.max_tasks = 1024;
        let sbs = Sandboxes::new(c).unwrap();
        let sb = sbs.open("h").unwrap();
        let (refused, done, most) = (
            Arc::new(AtomicBool::new(false)),
            Arc::new(AtomicBool::new(false)),
            Arc::new(AtomicU32::new(0)),
        );
        // Samples the host's count every millisecond; a second after the refused fork, kills.
        let sampler = thread::spawn({
            let (sb, refused, done, most) =
                (sb.clone(), refused.clone(), done.clone(), most.clone());
            move || {
                let mut left = None;
                while !done.load(Ordering::Acquire) {
                    if let Ok(n) = sb.live_tasks() {
                        most.fetch_max(n, Ordering::AcqRel);
                    }
                    if refused.load(Ordering::Acquire) {
                        let left = left.get_or_insert(1000u32);
                        *left -= 1;
                        if *left == 0 {
                            let _ = sb.interrupt();
                            return;
                        }
                    }
                    thread::sleep(Duration::from_millis(1));
                }
            }
        });
        let mut running = sb
            .spawn(
                Cmd::new(HEADROOM_BOMB).root(),
                Limits::time(Duration::from_secs(120)),
            )
            .unwrap();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let exit = running.drive(|stream, bytes| match stream {
            Stream::Stdout => out.extend_from_slice(bytes),
            Stream::Stderr => {
                err.extend_from_slice(bytes);
                refused.store(true, Ordering::Release);
            }
        });
        done.store(true, Ordering::Release);
        sampler.join().unwrap();
        let out = String::from_utf8_lossy(&out);
        let g = out.lines().filter_map(guest_threads).max().unwrap_or(0);
        let h = most.load(Ordering::Acquire);
        println!("HEADROOM cpus={cpus} guest_threads={g} host_tasks={h}");
        println!(
            "  exit {exit:?}; stderr: {}",
            String::from_utf8_lossy(&err).trim()
        );
        assert!(g >= 470, "the bomb did not reach threads-max: {g}");
        sbs.shutdown();
    }
}

#[cfg(target_os = "linux")]
mod linux {
    use std::collections::BTreeSet;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::thread::{self, JoinHandle};
    use std::time::Duration;

    use wasmkernel_sandbox::Sandbox;

    /// Part 1's busy load (`integration_sandbox_maps`).
    pub const BUSY: &str = "i=0; while [ $i -lt 400000 ]; do i=$((i+1)); done; \
                            find / -xdev > /dev/null; sha256sum /bin/busybox";

    /// Part 1's many programs for `SECS` seconds, so kwemu compiles many blocks.
    pub const JIT: &str = r#"end=$(( $(date +%s) + SECS )); n=0
while [ "$(date +%s)" -lt "$end" ]; do
  n=$((n+1)); seq 1 4000 > /tmp/j
  awk '{s+=$1*$1; t=t substr($1,1,1)} END{print s, length(t)}' /tmp/j
  sort -rn /tmp/j | sort -n | uniq -c | tail -n 1
  sed -e 's/1/one/g' -e 's/[25]/x/g' /tmp/j | grep -c x
  gzip -9 -c /tmp/j | gunzip -c | md5sum
  base64 /tmp/j | base64 -d | sha1sum
  sha256sum /tmp/j; sha512sum /tmp/j; cksum /tmp/j
  tar cf - /etc /lib 2>/dev/null | od -A x -t x1 | tail -n 1
  find / -xdev -name '*.so*' | wc -l
  echo "2 $((100+n)) ^ p" | dc
  factor $((1000003 * (n+7)))
  head -c 2000 /dev/urandom | hexdump -C | tail -n 1
  ls -laR /usr | wc -l
  apk info -vv | wc -l
done > /dev/null 2>&1; echo $n"#;

    /// wasmtime's async stack size in wasmkernel (`engine.rs`).
    const FIBER_STACK: u64 = 4 << 20;

    /// One reading of `/proc/self/maps`, as part 1 parsed it, and the fiber stacks.
    #[derive(Debug, Clone, Copy, Default)]
    pub struct Maps {
        pub total: u64,
        /// Anonymous executable mappings: the code of each compiled module.
        pub code: u64,
        /// Those and the anonymous read-only pieces right beside them.
        pub code_with_image: u64,
        /// Fiber-stack mappings: each guard page and the stack above it.
        pub stacks: u64,
    }

    /// `(start, end, perms, anonymous)` of one line.
    fn parse(line: &str) -> Option<(u64, u64, &str, bool)> {
        let mut fields = line.split_whitespace();
        let (start, end) = fields.next()?.split_once('-')?;
        let perms = fields.next()?;
        let inode = fields.nth(2)?;
        Some((
            u64::from_str_radix(start, 16).ok()?,
            u64::from_str_radix(end, 16).ok()?,
            perms,
            inode == "0" && fields.next().is_none(),
        ))
    }

    pub fn maps() -> Maps {
        let text = std::fs::read_to_string("/proc/self/maps").unwrap();
        let lines: Vec<_> = text.lines().filter_map(parse).collect();
        let image_at = |j: usize, at: u64| {
            lines.get(j).is_some_and(|&(start, end, perms, anon)| {
                anon && perms == "r--p" && (end == at || start == at)
            })
        };
        // A piece between two modules counts once.
        let mut image = BTreeSet::new();
        let (mut code, mut stacks) = (0, 0);
        for (i, &(start, end, perms, anon)) in lines.iter().enumerate() {
            if anon && perms == "r-xp" {
                code += 1;
                image.insert(i);
                if let Some(j) = i.checked_sub(1).filter(|&j| image_at(j, start)) {
                    image.insert(j);
                }
                if image_at(i + 1, end) {
                    image.insert(i + 1);
                }
            }
            // wasmtime's fiber stack: a guard page, then the stack right above it.
            let stack_above = lines
                .get(i + 1)
                .is_some_and(|&(s, e, p, a)| a && p == "rw-p" && s == end && e - s == FIBER_STACK);
            if anon && perms == "---p" && stack_above {
                stacks += 2;
            }
        }
        Maps {
            total: text.lines().count() as u64,
            code,
            code_with_image: image.len() as u64,
            stacks,
        }
    }

    /// Reads `/proc/self/maps` and the sandbox's live tasks every 5 ms until finished.
    pub struct Sampler {
        stop: Arc<AtomicBool>,
        thread: JoinHandle<Vec<(Maps, u32)>>,
    }

    impl Sampler {
        pub fn start(sb: Sandbox) -> Sampler {
            let stop = Arc::new(AtomicBool::new(false));
            let flag = stop.clone();
            let thread = thread::spawn(move || {
                let mut samples = Vec::new();
                while !flag.load(Ordering::Acquire) {
                    let tasks = sb.live_tasks().unwrap_or(0);
                    samples.push((maps(), tasks));
                    thread::sleep(Duration::from_millis(5));
                }
                samples
            });
            Sampler { stop, thread }
        }

        pub fn finish(self) -> Vec<(Maps, u32)> {
            self.stop.store(true, Ordering::Release);
            self.thread.join().unwrap()
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "a measurement, run by hand (Linux)"]
fn maps_at_cpus() {
    use linux::{BUSY, JIT, Sampler, maps};
    use wasmkernel_sandbox::{Exit, maps::sandbox_budget};

    let Some(set) = test_set() else { return };
    let cpus = set.cpus;
    let sbs = Sandboxes::new(config(&set)).unwrap();
    sbs.prepare().unwrap();
    let host = maps();
    let sb = sbs.open("m").unwrap();
    let sampler = Sampler::start(sb.clone());
    let busy = sb
        .run(BUSY, Limits::time(Duration::from_secs(110)))
        .unwrap();
    assert_eq!(busy.exit, Exit::Status(0), "{busy:?}");
    let script = JIT.replace("SECS", "20");
    let jit = sb
        .run(script, Limits::time(Duration::from_secs(55)))
        .unwrap();
    assert_eq!(jit.exit, Exit::Status(0), "{jit:?}");
    let samples = sampler.finish();
    let (peak, tasks) = samples
        .iter()
        .copied()
        .max_by_key(|(m, _)| m.total)
        .unwrap();
    let code_with_image = peak.code_with_image.saturating_sub(host.code_with_image);
    let stacks = peak.stacks.saturating_sub(host.stacks);
    let over = peak.total.saturating_sub(host.total);
    let other = over.saturating_sub(code_with_image + stacks);
    println!(
        "MAPS cpus={cpus} host={} busy={} code_with_image={code_with_image} tasks={tasks} \
         other={other}",
        host.total, peak.total
    );
    println!(
        "  stacks={stacks} code={} samples={} most_tasks={} rounds={}",
        peak.code.saturating_sub(host.code),
        samples.len(),
        samples.iter().map(|(_, t)| *t).max().unwrap_or(0),
        String::from_utf8_lossy(&jit.stdout).trim()
    );
    assert!(over <= sandbox_budget(cpus, 2048, 512), "{over}");
    assert!(other <= 512u64.max(384 + 32 * u64::from(cpus)), "{other}");
    sbs.shutdown();
}

mod numbers {
    use std::fmt;
    use std::path::Path;
    use std::sync::{Mutex, MutexGuard, OnceLock, PoisonError};
    use std::time::Instant;

    use tracing::field::{Field, Visit};
    use tracing::span::{Attributes, Id, Record};
    use tracing::{Event, Level, Metadata, Subscriber};

    /// The INFO messages that hold a `fork` line.
    pub static LINES: Mutex<Vec<String>> = Mutex::new(Vec::new());

    struct Recorder;

    #[derive(Default)]
    struct Message(String);

    impl Visit for Message {
        fn record_debug(&mut self, field: &Field, value: &dyn fmt::Debug) {
            if field.name() == "message" {
                self.0 = format!("{value:?}");
            }
        }
    }

    impl Subscriber for Recorder {
        fn enabled(&self, metadata: &Metadata<'_>) -> bool {
            *metadata.level() <= Level::INFO
        }
        fn new_span(&self, _: &Attributes<'_>) -> Id {
            Id::from_u64(1)
        }
        fn record(&self, _: &Id, _: &Record<'_>) {}
        fn record_follows_from(&self, _: &Id, _: &Id) {}
        fn event(&self, event: &Event<'_>) {
            let mut m = Message::default();
            event.record(&mut m);
            if m.0.contains(": fork ") {
                lines().push(m.0);
            }
        }
        fn enter(&self, _: &Id) {}
        fn exit(&self, _: &Id) {}
    }

    pub fn lines() -> MutexGuard<'static, Vec<String>> {
        LINES.lock().unwrap_or_else(PoisonError::into_inner)
    }

    pub fn install() {
        static INSTALLED: OnceLock<()> = OnceLock::new();
        INSTALLED.get_or_init(|| tracing::subscriber::set_global_default(Recorder).unwrap());
    }

    /// `(snapshot ms, start ms)` of a fork line.
    pub fn fork_ms(line: &str) -> Option<(f64, f64)> {
        let rest = line.split(": snapshot ").nth(1)?;
        let (snap, rest) = rest.split_once(" ms, start ")?;
        let (start, _) = rest.split_once(" ms")?;
        Some((snap.parse().ok()?, start.parse().ok()?))
    }

    /// The data disk copy's ms at the point, in a fork line of a sandbox with a data disk.
    pub fn copy_ms(line: &str) -> Option<f64> {
        let rest = line.split(", disk copy ").nth(1)?;
        rest.split_once(" ms")?.0.parse().ok()
    }

    pub fn ms(since: Instant) -> f64 {
        since.elapsed().as_secs_f64() * 1000.0
    }

    /// `median / p90 / p95 / n` and the first value of a list of values.
    pub fn stat(label: &str, unit: &str, mut v: Vec<f64>) {
        let first = v[0];
        v.sort_by(f64::total_cmp);
        let at = |q: f64| v[(((v.len() - 1) as f64) * q).ceil() as usize];
        println!(
            "NUMBERS {label}: median {:.2} p90 {:.2} p95 {:.2} min {:.2} max {:.2} first {:.2} {unit} (n={})",
            at(0.5),
            at(0.9),
            at(0.95),
            v[0],
            v[v.len() - 1],
            first,
            v.len()
        );
    }

    /// `(RSS KiB, threads, maps)` of this process; maps only on Linux.
    pub fn proc() -> (u64, u64, Option<u64>) {
        if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
            let field = |k: &str| {
                status
                    .lines()
                    .find_map(|l| l.strip_prefix(k))
                    .and_then(|v| v.split_whitespace().next()?.parse().ok())
                    .unwrap_or(0)
            };
            let maps = std::fs::read_to_string("/proc/self/maps")
                .ok()
                .map(|m| m.lines().count() as u64);
            return (field("VmRSS:"), field("Threads:"), maps);
        }
        let pid = std::process::id().to_string();
        let ps = |args: &[&str]| {
            let out = std::process::Command::new("ps")
                .args(args)
                .arg("-p")
                .arg(&pid)
                .output()
                .unwrap();
            String::from_utf8_lossy(&out.stdout).into_owned()
        };
        let rss = ps(&["-o", "rss="]).trim().parse().unwrap_or(0);
        let threads = ps(&["-M"]).lines().count().saturating_sub(1) as u64;
        (rss, threads, None)
    }

    /// The `raw_bytes` of the sidecar `<name>.json` somewhere under `dir`.
    pub fn raw_bytes(dir: &Path, name: &str) -> Option<u64> {
        for entry in std::fs::read_dir(dir).ok()?.flatten() {
            let path = entry.path();
            if path.is_dir() {
                if let Some(n) = raw_bytes(&path, name) {
                    return Some(n);
                }
            } else if path.file_name()?.to_str()? == format!("{name}.json") {
                let v: serde_json::Value =
                    serde_json::from_slice(&std::fs::read(&path).ok()?).ok()?;
                return v.get("raw_bytes")?.as_u64();
            }
        }
        None
    }
}

#[test]
#[ignore = "F1 to F9, F11, F12: prints the numbers, run by hand"]
fn numbers() {
    use numbers::{copy_ms, fork_ms, install, lines, ms, proc, raw_bytes, stat};
    use std::time::Instant;

    let Some(set) = test_set() else { return };
    install();
    let cpus = set.cpus;
    let disk_mib = std::env::var("WASMKERNEL_NUMBERS_DISK_MIB")
        .ok()
        .and_then(|v| v.parse::<u32>().ok());
    println!("NUMBERS cpus={cpus} data_disk_mib={disk_mib:?}");
    let save_dir = common::TempDir::new();
    let mut c = config(&set);
    c.limits.max_sandboxes_per_owner = 16;
    c.save_dir = Some(save_dir.0.clone());
    c.data_disk_mib = disk_mib;
    let sbs = Sandboxes::new(c.clone()).unwrap();
    sbs.prepare().unwrap();
    let parent = sbs.open("parent").unwrap();
    parent.run("true", Limits::default()).unwrap();

    // F1 to F4 and F5: forks of a prepared sandbox.
    let (mut f1, mut f2, mut f3, mut f4, mut copies) = (vec![], vec![], vec![], vec![], vec![]);
    lines().clear();
    for i in 0..20 {
        let t = Instant::now();
        let child = parent.fork(&format!("c{i}")).unwrap();
        f1.push(ms(t));
        let t = Instant::now();
        child.run("true", Limits::default()).unwrap();
        f4.push(ms(t));
        child.close().unwrap();
    }
    for l in lines().iter() {
        if let Some((snap, start)) = fork_ms(l) {
            f2.push(snap);
            f3.push(start);
        }
        copies.extend(copy_ms(l));
    }
    stat("F1 fork call to return", "ms", f1);
    stat("F2 parent snapshot pause (logged)", "ms", f2);
    stat("F3 child start (logged)", "ms", f3);
    if !copies.is_empty() {
        stat("F2a data disk copy at the point (logged)", "ms", copies);
    }
    stat("F4 first true in a new child", "ms", f4);
    let (rss1, threads1, maps1) = proc();
    let child = parent.fork("idle-child").unwrap();
    child.run("true", Limits::default()).unwrap();
    std::thread::sleep(Duration::from_millis(500));
    let (rss2, threads2, maps2) = proc();
    println!(
        "NUMBERS F5 one idle child adds: rss {} KiB, threads {}, maps {:?} (process before {rss1} KiB, {threads1} threads, maps {maps1:?})",
        rss2 as i64 - rss1 as i64,
        threads2 as i64 - threads1 as i64,
        maps2.zip(maps1).map(|(a, b)| a as i64 - b as i64)
    );
    child.close().unwrap();

    // F6: open from the base in memory.
    let mut f6 = vec![];
    for i in 0..20 {
        let t = Instant::now();
        let sb = sbs.open(&format!("o{i}")).unwrap();
        f6.push(ms(t));
        sb.close().unwrap();
    }
    stat("F6 open from the base in memory", "ms", f6);

    // F7: warm true and echo.
    for (label, script) in [("true", "true"), ("echo", "echo x")] {
        let mut v = vec![];
        for _ in 0..100 {
            let t = Instant::now();
            parent.run(script, Limits::default()).unwrap();
            v.push(ms(t));
        }
        stat(&format!("F7 warm {label}"), "ms", v);
    }

    // F8: save time, stored and raw bytes.
    let (mut f8, mut stored, mut raw) = (vec![], vec![], vec![]);
    for _ in 0..5 {
        let t = Instant::now();
        let bytes = parent.save().unwrap();
        f8.push(ms(t));
        stored.push(bytes as f64);
        raw.push(raw_bytes(&save_dir.0, "parent").unwrap_or(0) as f64);
    }
    stat("F8 save time", "ms", f8);
    stat("F8 save stored bytes", "bytes", stored);
    stat("F8 save raw bytes", "bytes", raw);
    sbs.shutdown();
    drop(parent);
    drop(sbs);

    // F9: restore in a new Sandboxes (the base is not built).
    let mut f9 = vec![];
    for _ in 0..5 {
        let sbs = Sandboxes::new(c.clone()).unwrap();
        let t = Instant::now();
        let sb = sbs.open("parent").unwrap();
        f9.push(ms(t));
        assert_eq!(sb.opened(), Some(wasmkernel_sandbox::Opened::Restored));
        sbs.shutdown();
    }
    stat("F9 restore in a new Sandboxes", "ms", f9);

    // F11: new with a BYO set.
    let mut f11 = vec![];
    for _ in 0..5 {
        let t = Instant::now();
        let sbs = Sandboxes::new(config(&set)).unwrap();
        f11.push(ms(t));
        drop(sbs);
    }
    stat("F11 new with a BYO set", "ms", f11);
}

/// F12 has its own process (`--exact`): RSS after the other probes would show their leftovers.
#[test]
#[ignore = "F12: prints the idle footprint, run by hand in its own process"]
fn numbers_idle() {
    use numbers::proc;

    let Some(set) = test_set() else { return };
    println!("NUMBERS cpus={}", set.cpus);
    let mut c12 = config(&set);
    c12.limits.max_sandboxes_per_owner = 16;
    c12.limits.max_sandboxes = 16;
    let sbs = Sandboxes::new(c12).unwrap();
    sbs.prepare().unwrap();
    let mut held = Vec::new();
    for n in [0usize, 1, 16] {
        while held.len() < n {
            let sb = sbs.open(&format!("i{}", held.len())).unwrap();
            sb.run("true", Limits::default()).unwrap();
            held.push(sb);
        }
        std::thread::sleep(Duration::from_millis(500));
        let (rss, threads, maps) = proc();
        println!("NUMBERS F12 idle={n}: rss {rss} KiB, threads {threads}, maps {maps:?}");
    }
    sbs.shutdown();
}

#[test]
#[ignore = "a measurement, run by hand"]
fn forks_right_after_a_command() {
    let Some(set) = test_set() else { return };
    let n: usize = std::env::var("WASMKERNEL_FORK_LOOP_N")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(150);
    let mut c = config(&set);
    c.limits.max_sandboxes_per_owner = 16;
    let cpus = c.cpus;
    let sbs = Sandboxes::new(c).unwrap();
    sbs.prepare().unwrap();
    let (mut failed, mut slow) = (0, 0);
    for k in 0..n {
        let parent = sbs.open(&format!("p{k}")).unwrap();
        parent.run("true", Limits::default()).unwrap();
        let child = match parent.fork(&format!("c{k}")) {
            Ok(child) => child,
            Err(e) => {
                println!("fork {k} failed: {e}");
                failed += 1;
                parent.close().unwrap();
                continue;
            }
        };
        let t = std::time::Instant::now();
        let r = child.run("true", Limits::default());
        if t.elapsed() > Duration::from_millis(50) {
            slow += 1;
        }
        if let Err(e) = r {
            println!("fork {k}: the child's command failed: {e}");
            failed += 1;
        }
        let _ = child.close();
        let _ = parent.close();
    }
    println!("FORKLOOP cpus={cpus} forks={n} failed={failed} slow={slow}");
    assert_eq!(failed, 0);
}
