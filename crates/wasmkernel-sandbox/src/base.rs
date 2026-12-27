// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The base every sandbox starts from: its key, its one build per `Sandboxes`, its log (§6.9).

use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::task::{Context, Poll};
use std::time::{Duration, Instant};

use sha2::{Digest, Sha256};
use wasmkernel::{
    Command, Control, DataArg, End, Exit as MachineExit, KernelSet, Machine, Process, SessionError,
    Snapshot, StreamReader, User,
};

use crate::command::{READ_CHUNK, READS_PER_POLL, block_on_until, group_kill};
use crate::config::Config;
use crate::disk;
use crate::egress;
use crate::error::Error;
use crate::maps::{self, Reservation};
use crate::options::options;
use crate::save::snapshot_now;
use crate::slot::{LogLines, Ring, RingWriter, last_line, lock, split_lines};
use crate::store;

/// The guest's `threads-max` stays this far below `max_tasks`: at most 5 more host tasks than guest
/// threads were seen at 1, 2 and 4 CPUs, plus 16, rounded up to 16, at least 32 (Ruling 10).
pub(crate) const THREADS_MAX_HEADROOM: u32 = 32;
/// The base's first commands also wait for the guest's kwtty to come up.
const BASE_OPEN_TIMEOUT: Duration = Duration::from_secs(120);
/// How much of a failed `prepare`'s stderr its error keeps.
const PREPARE_STDERR_BYTES: usize = 4 << 10;
/// How long a `prepare` gets to end after its group was killed, before the hangup.
const PREPARE_KILL_WAIT: Duration = Duration::from_secs(10);
/// How long the hung-up `prepare`'s streams get to end.
const HANGUP_WAIT: Duration = Duration::from_secs(2);
/// Sets `kernel.threads-max` to `$1`, and RCU's first quiescent-state scan to wait no jiffy: at 2
/// or more CPUs a fork's park otherwise waits on a chain of grace periods after a command.
const THREADS_MAX: &str = r#"echo "$1" > /proc/sys/kernel/threads-max &&
f=/sys/module/rcutree/parameters/jiffies_till_first_fqs && { [ ! -e $f ] || echo 0 > $f; }"#;

/// The guest's `kernel.threads-max` for a host cap of `max_tasks`.
pub(crate) fn guest_threads_max(max_tasks: u32) -> u32 {
    max_tasks.saturating_sub(THREADS_MAX_HEADROOM)
}

/// The base's name: SHA-256 hex of §6.9's text.
pub(crate) fn base_key(cfg: &Config, set: &KernelSet) -> String {
    let text = format!(
        "wasmkernel-sandbox base v3\nkernel {}\nimage {}\ncpus {}\nmemory-mib {}\nstate-dir {}\n\
         threads-max {}\ndata-disk-mib {}\ndata-template {}\nprepare {}",
        set.kernel_sha256(),
        set.image_sha256(),
        cfg.cpus,
        cfg.memory_mib,
        cfg.guest_state_dir,
        guest_threads_max(cfg.limits.max_tasks),
        cfg.data_disk_mib
            .map_or_else(|| "none".to_string(), |n| n.to_string()),
        cfg.data_disk_mib
            .map_or_else(|| "none".to_string(), |_| disk::template_sha256()),
        cfg.prepare
    );
    Sha256::digest(text.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// The base of one `Sandboxes`: built once, by the first caller, while the others wait.
pub(crate) struct BaseCell {
    state: Mutex<Cell>,
    changed: Condvar,
}

enum Cell {
    Empty,
    Building,
    Ready(Arc<Snapshot>),
}

/// Fills the cell when the build ends, also by a panic; a failure leaves it empty.
struct Building<'a> {
    cell: &'a BaseCell,
    made: Option<Arc<Snapshot>>,
}

impl Drop for Building<'_> {
    fn drop(&mut self) {
        *lock(&self.cell.state) = match self.made.take() {
            Some(snap) => Cell::Ready(snap),
            None => Cell::Empty,
        };
        self.cell.changed.notify_all();
    }
}

impl BaseCell {
    pub(crate) fn new() -> BaseCell {
        BaseCell {
            state: Mutex::new(Cell::Empty),
            changed: Condvar::new(),
        }
    }

    /// The base, built by `build` on this thread unless another thread has it or builds it.
    pub(crate) fn get(
        &self,
        build: impl FnOnce() -> Result<Arc<Snapshot>, Error>,
    ) -> Result<Arc<Snapshot>, Error> {
        let mut state = lock(&self.state);
        loop {
            match &*state {
                Cell::Ready(snap) => return Ok(snap.clone()),
                Cell::Building => {
                    state = self
                        .changed
                        .wait(state)
                        .unwrap_or_else(PoisonError::into_inner);
                }
                Cell::Empty => break,
            }
        }
        *state = Cell::Building;
        drop(state);
        let mut building = Building {
            cell: self,
            made: None,
        };
        let made = build();
        building.made = made.as_ref().ok().cloned();
        made
    }

    /// Returns once no build runs.
    pub(crate) fn wait_built(&self) {
        let mut state = lock(&self.state);
        while matches!(*state, Cell::Building) {
            state = self
                .changed
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }
}

fn root() -> User {
    User::Name("root".into())
}

fn end_text(end: &End) -> String {
    match end {
        End::Exited(code) => format!("exit {code}"),
        End::Signaled { signal, .. } => format!("signal {signal}"),
        End::Closed => "closed".into(),
        End::Lost => "lost".into(),
    }
}

/// Boots the base, runs its three steps, and takes a stop snapshot with the caches dropped.
/// Blocks for the boot and `prepare`, or until `control` is stopped. `covered`: the caller holds
/// a map budget for its machine. `disk`: where the base's data disk goes, when the config has one.
pub(crate) fn build(
    cfg: &Config,
    set: &KernelSet,
    control: Arc<Control>,
    covered: bool,
    disk: Option<BaseDisk<'_>>,
) -> Result<Arc<Snapshot>, Error> {
    let prefix = cfg.log_prefix.as_str();
    let began = Instant::now();
    tracing::info!("{prefix}: building the base (first open): boot, prepare, save");
    let ring = Arc::new(Ring::default());
    // The base belongs to no owner and is no sandbox: its egress requests name neither.
    let net = egress::net(cfg, "", "");
    // Its machine maps as much as a sandbox's until its stop below returns.
    let _maps = match covered {
        true => None,
        false => Some(Reservation::take(maps::budget_of(cfg))?),
    };
    let (data, template) = match (&disk, cfg.data_disk_mib) {
        (Some(disk), Some(mib)) => {
            let template = prepare_disk(disk, mib)?;
            let data = DataArg {
                file: disk.file.to_path_buf(),
                template: Some(template.clone()),
            };
            (Some(data), Some(template))
        }
        _ => (None, None),
    };
    let started = Machine::start(
        options(cfg, set, net, None, data),
        control,
        Box::new(RingWriter(ring.clone())),
        Box::new(LogLines::new("-", "base")),
    )
    .map_err(|e| {
        Error::Other(format!(
            "base: the boot failed: exit {}: {}",
            e.exit.code, e.exit.reason
        ))
    });
    // The machine has made its disk from the template by now, or the boot failed.
    if let Some(template) = &template {
        let _ = std::fs::remove_file(template);
    }
    // A base that fails leaves no half-made disk for a later start to find.
    let discard = || {
        if let Some(disk) = &disk {
            disk::remove(disk.file);
        }
    };
    let machine = started.inspect_err(|_| discard())?;
    let made = make(cfg, &machine);
    machine.stop(MachineExit {
        code: 0,
        reason: "the base is made".into(),
    });
    match made {
        Ok(snap) => {
            let secs = began.elapsed().as_secs_f64();
            tracing::info!("{prefix}: the base is ready after {secs:.1} s");
            Ok(snap)
        }
        Err(e) => {
            discard();
            Err(Error::Other(format!(
                "{e}; the console's end: {}",
                last_line(&ring.text())
            )))
        }
    }
}

/// Where the base's data disk goes, and the saved base state that belongs to the disk it replaces.
pub(crate) struct BaseDisk<'a> {
    pub(crate) file: &'a Path,
    pub(crate) snapshot: &'a Path,
}

/// Clears the old base state and disk and writes the template for one of `mib` MiB beside the
/// disk; its path. The state goes first: left behind, it would pair with the rebuilt disk and
/// every start would fail with no rebuild.
fn prepare_disk(disk: &BaseDisk<'_>, mib: u32) -> Result<PathBuf, Error> {
    let fail = |e: std::io::Error| Error::Other(format!("base: the data disk was not made: {e}"));
    if let Some(dir) = disk.file.parent() {
        std::fs::create_dir_all(dir).map_err(fail)?;
    }
    for old in [disk.snapshot.to_path_buf(), store::sidecar(disk.snapshot)] {
        std::fs::remove_file(&old)
            .or_else(|e| match e.kind() {
                std::io::ErrorKind::NotFound => Ok(()),
                _ => Err(e),
            })
            .map_err(fail)?;
    }
    disk::remove(disk.file);
    let template = disk.file.with_extension("kwsparse");
    disk::make(&template, mib).map_err(fail)?;
    Ok(template)
}

/// `install -d`, the silent `threads-max` and RCU writes, `prepare`, then the snapshot (C1).
fn make(cfg: &Config, machine: &Machine) -> Result<Arc<Snapshot>, String> {
    let dir = cfg.guest_state_dir.as_str();
    let install = Command::new("install")
        .args(["-d", "-m", "1777", dir])
        .user(root())
        .open_timeout(BASE_OPEN_TIMEOUT);
    let made = machine
        .exec(&install)
        .map_err(|e| format!("base: install -d {dir}: {e}"))?;
    if made.status != End::Exited(0) {
        return Err(format!(
            "base: install -d {dir} ended with {}: {}",
            end_text(&made.status),
            String::from_utf8_lossy(&made.stderr).trim_end()
        ));
    }
    let t = guest_threads_max(cfg.limits.max_tasks);
    let write = Command::new("/bin/sh")
        .args(["-c", THREADS_MAX, "sh"])
        .arg(t.to_string())
        .user(root())
        .open_timeout(BASE_OPEN_TIMEOUT);
    let written = machine
        .exec(&write)
        .map_err(|e| format!("base: threads-max {t}, jiffies_till_first_fqs 0: {e}"))?;
    if written.status != End::Exited(0) {
        return Err(format!(
            "base: threads-max {t}, jiffies_till_first_fqs 0 ended with {}: {}",
            end_text(&written.status),
            String::from_utf8_lossy(&written.stderr).trim_end()
        ));
    }
    if cfg.data_disk_mib.is_some() {
        remount_noinit(machine)?;
    }
    if !cfg.prepare.is_empty() {
        run_prepare(cfg, machine)?;
    }
    // Retried while work is in flight, as a save's and a fork's snapshot are.
    snapshot_now(machine, true, true, "snapshot").map_err(|e| match e {
        Error::Other(text) => format!("base: {text}"),
        e => format!("base: the snapshot failed: {e}"),
    })
}

/// Stops ext4's lazy inode table zeroing on `/data`: it runs in the background after the guest
/// grew the disk, and a snapshot taken while it writes fails. The tables lie in the image's holes,
/// which read as zeros, so nothing is lost.
fn remount_noinit(machine: &Machine) -> Result<(), String> {
    let cmd = Command::new("mount")
        .args(["-o", "remount,noinit_itable", "/data"])
        .user(root())
        .open_timeout(BASE_OPEN_TIMEOUT);
    let done = machine
        .exec(&cmd)
        .map_err(|e| format!("base: remount noinit_itable: {e}"))?;
    if done.status != End::Exited(0) {
        return Err(format!(
            "base: remount noinit_itable ended with {}: {}",
            end_text(&done.status),
            String::from_utf8_lossy(&done.stderr).trim_end()
        ));
    }
    Ok(())
}

/// One stream of `prepare`, logged line by line as it comes; stderr keeps its tail.
struct Lines<'a> {
    reader: Option<StreamReader>,
    stream: &'static str,
    prefix: &'a str,
    partial: Vec<u8>,
    tail: Vec<u8>,
}

impl<'a> Lines<'a> {
    fn new(reader: Option<StreamReader>, stream: &'static str, prefix: &'a str) -> Lines<'a> {
        Lines {
            reader,
            stream,
            prefix,
            partial: Vec::new(),
            tail: Vec::new(),
        }
    }

    /// Reads and logs what is there; true at the stream's end.
    fn poll(&mut self, cx: &mut Context<'_>, scratch: &mut [u8]) -> bool {
        for _ in 0..READS_PER_POLL {
            let Some(reader) = self.reader.as_mut() else {
                return true;
            };
            match reader.poll_read(cx, scratch) {
                Poll::Ready(Ok(0) | Err(_)) => {
                    self.reader = None;
                    self.flush();
                    return true;
                }
                Poll::Ready(Ok(n)) => self.take(scratch.get(..n).unwrap_or_default()),
                Poll::Pending => return false,
            }
        }
        cx.waker().wake_by_ref();
        false
    }

    fn take(&mut self, got: &[u8]) {
        let (stream, prefix) = (self.stream, self.prefix);
        split_lines(&mut self.partial, got, |line| {
            log_line(prefix, stream, line)
        });
        self.tail.extend_from_slice(got);
        let skip = self.tail.len().saturating_sub(PREPARE_STDERR_BYTES);
        self.tail.drain(..skip);
    }

    /// Logs a last line that had no newline.
    fn flush(&mut self) {
        if !self.partial.is_empty() {
            log_line(self.prefix, self.stream, &std::mem::take(&mut self.partial));
        }
    }
}

fn log_line(prefix: &str, stream: &'static str, line: &[u8]) {
    let line = String::from_utf8_lossy(line);
    tracing::info!(stream, "{prefix}: base: prepare: {line}");
}

/// A running `prepare`: both streams and the end, polled on the building thread.
struct Prepare<'a> {
    process: Process,
    out: Lines<'a>,
    err: Lines<'a>,
    end: Option<Result<End, SessionError>>,
    scratch: Vec<u8>,
}

impl Prepare<'_> {
    /// Ready once both streams and the program have ended.
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        let out = self.out.poll(cx, &mut self.scratch);
        let err = self.err.poll(cx, &mut self.scratch);
        if self.end.is_none()
            && let Poll::Ready(end) = self.process.poll_wait(cx)
        {
            self.end = Some(end);
        }
        if out && err && self.end.is_some() {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    }
}

/// Runs exactly `/bin/sh -c <prepare>` as root; past its time limit the group is killed, and
/// the session is hung up 10 s later.
fn run_prepare(cfg: &Config, machine: &Machine) -> Result<(), String> {
    let prefix = cfg.log_prefix.as_str();
    let cmd = Command::new("/bin/sh")
        .args(["-c", cfg.prepare.as_str()])
        .user(root());
    let mut process = machine
        .spawn(&cmd)
        .map_err(|e| format!("base: prepare failed: {e}"))?;
    drop(process.stdin.take());
    let pid = process.pid();
    let (out, err) = (process.stdout.take(), process.stderr.take());
    let mut p = Prepare {
        process,
        out: Lines::new(out, "stdout", prefix),
        err: Lines::new(err, "stderr", prefix),
        end: None,
        scratch: vec![0; READ_CHUNK],
    };
    let limit = cfg.prepare_time_limit;
    let timed_out = block_on_until(Instant::now() + limit, |cx| p.poll(cx)).is_none();
    if timed_out {
        if let Err(e) = group_kill(machine, pid) {
            tracing::warn!("{prefix}: base: the prepare group kill failed: {e}");
        }
        let killed = Instant::now() + PREPARE_KILL_WAIT;
        if block_on_until(killed, |cx| p.poll(cx)).is_none() {
            p.process.close();
            let _ = block_on_until(Instant::now() + HANGUP_WAIT, |cx| p.poll(cx));
        }
    }
    p.out.flush();
    p.err.flush();
    let tail = String::from_utf8_lossy(&p.err.tail);
    let tail = tail.trim_end();
    match p.end {
        Some(Ok(End::Exited(0))) => Ok(()),
        _ if timed_out => Err(format!(
            "base: prepare failed (time limit {} s): {tail}",
            limit.as_secs()
        )),
        Some(Ok(end)) => Err(format!("base: prepare failed ({}): {tail}", end_text(&end))),
        Some(Err(e)) => Err(format!("base: prepare failed: {e}")),
        None => Err(format!("base: prepare failed (no end): {tail}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_new_base_disk_clears_the_old_state_and_disk() {
        let dir = std::env::temp_dir().join(format!("wks-prep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (file, snapshot) = (dir.join("k.kwdisk"), dir.join("k.kwsnap.zst"));
        let old = [
            file.clone(),
            dir.join("k.kwdisk.kwsnap"),
            snapshot.clone(),
            dir.join("k.json"),
        ];
        for f in &old {
            std::fs::write(f, b"old").unwrap();
        }
        let template = prepare_disk(
            &BaseDisk {
                file: &file,
                snapshot: &snapshot,
            },
            1024,
        )
        .unwrap();
        assert!(old.iter().all(|f| !f.exists()), "{old:?}");
        assert!(template.is_file());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_base_key_text_is_the_specs() {
        let dir = std::env::temp_dir().join(format!("wks-key-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (k, i) = (dir.join("k.wasm"), dir.join("i.erofs"));
        std::fs::write(&k, b"k").unwrap();
        std::fs::write(&i, b"i").unwrap();
        let (ka, ia) = ("a".repeat(64), "b".repeat(64));
        let set = KernelSet::new(&k, &ka, &i, &ia).unwrap();
        let cfg = Config {
            prepare: "apk add x".into(),
            ..Config::default()
        };
        let text = format!(
            "wasmkernel-sandbox base v3\nkernel {ka}\nimage {ia}\ncpus 2\nmemory-mib 512\n\
             state-dir /run/wasmkernel-sandbox\nthreads-max 480\ndata-disk-mib none\n\
             data-template none\nprepare apk add x"
        );
        let hex: String = Sha256::digest(text.as_bytes())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let key = base_key(&cfg, &set);
        assert_eq!(key, hex);
        // The public name is the key, from the listed hashes: the files are not hashed.
        let named = Config {
            kernels: crate::Kernels::Set(set.clone()),
            ..cfg.clone()
        };
        assert_eq!(crate::Sandboxes::base_name(&named).unwrap(), key);
        let bad = Config { cpus: 0, ..named };
        assert!(crate::Sandboxes::base_name(&bad).is_err());

        let other = KernelSet::new(&k, &"c".repeat(64), &i, &ia).unwrap();
        assert_ne!(base_key(&cfg, &other), key, "kernel");
        let other = KernelSet::new(&k, &ka, &i, &"c".repeat(64)).unwrap();
        assert_ne!(base_key(&cfg, &other), key, "image");
        type Edit = fn(&mut Config);
        let edits: [(&str, Edit); 6] = [
            ("data-disk-mib", |c| c.data_disk_mib = Some(2048)),
            ("cpus", |c| c.cpus = 4),
            ("memory", |c| c.memory_mib = 1024),
            ("state-dir", |c| c.guest_state_dir = "/run/x".into()),
            ("threads-max", |c| c.limits.max_tasks = 1024),
            ("prepare", |c| c.prepare = "apk add y".into()),
        ];
        for (what, edit) in edits {
            let mut c = cfg.clone();
            edit(&mut c);
            assert_ne!(base_key(&c, &set), key, "{what}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn threads_max_is_the_cap_less_the_headroom() {
        assert_eq!(guest_threads_max(512), 480);
        assert_eq!(guest_threads_max(128), 96);
    }
}
