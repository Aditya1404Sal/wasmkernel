// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! What all CPUs share, and `run`: load the kernel, boot CPU 0, run it to its exit, then end
//! the other CPUs.

use std::fmt::Display;
use std::io::Write;
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use crate::api::{StartError, StartErrorKind};
use crate::block::{BlockHost, BlockStats, MAX_DISKS};
use crate::chanloop::{self, ChanApi, ChanHandle, ChanLoop};
use crate::clock::MachineClock;
use crate::console::{Control, Exit, Output};
use crate::cpu::{self, Begin, Counts, Cpu, CpuParts, Devices, Ran};
use crate::disk::{Completions, Disk, FileDisk, Log, Overlay, Ticket};
use crate::http::{HttpConfig, HttpDisk};
use crate::images::Finder;
use crate::jit::{self, DEFAULT_JIT_BUDGET, JitBudget, JitConfig, JitHost, JitStats, JitTuning};
use crate::net::{Net, NetDevice, NetStats};
use crate::release::Lookup;
use crate::shm::{Shm, ShmDevice, ShmShared};
use crate::smp::{self, CpuEnd, Smp, SmpParts};
use crate::snapshot::{self, MemImage, Present, Snapshot};
use crate::tasks::LiveTasks;
use crate::vsock::{Vsock, VsockDevice, VsockDeviceStats, VsockShared};
use crate::wasi::WasiState;
use crate::wasiexec::WasiCore;
use crate::{commands, engine, images, kpatch, kwsparse, load, mounts, netroutes};
use wasmkernel_lane::{Kicker, Lane, Off, RingMode, Stats};

/// The command line without `Options::append`, unless the bundle's initramfs is used and the
/// bundle has a command line, or there are disks and no initramfs.
const DEFAULT_CMDLINE: &str = "console=hvc0 rdinit=/init";
/// The command line with disks and `Initrd::None`, without `Options::append` (js/cli.ts:409-411).
const DISK_CMDLINE: &str = "console=hvc0 root=/dev/wda rw";
/// `DISK_CMDLINE` with a distro: its image is the root, read-only.
const DISTRO_CMDLINE: &str = "console=hvc0 root=/dev/wda ro";

/// Where the initramfs comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Initrd {
    /// The kernel file's bundle section `unkernel.initrd`.
    Bundled,
    None,
    File(PathBuf),
}

/// The distro image, disk 0 (/dev/wda), read-only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Distro {
    None,
    /// `vendor/build/distro/NAME.{erofs,ext4}` under `Options::cwd`, else, outside a source
    /// checkout, the release's image, downloaded once.
    Name(String),
    /// An image file; `sha256` (64 lowercase hex digits) is its identity in a snapshot, so the
    /// snapshot restores from any copy of the image. It is the caller's word, not checked.
    File {
        path: PathBuf,
        sha256: Option<String>,
    },
    Url(String),
}

impl Distro {
    /// An image file known by its size and mtime, as a snapshot records it without a hash.
    pub fn file(path: impl Into<PathBuf>) -> Distro {
        Distro::File {
            path: path.into(),
            sha256: None,
        }
    }
}

/// A `--disk`: a file path or an http(s) URL, with its `:ro` suffix already removed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiskArg {
    pub path: String,
    pub read_only: bool,
}

/// `--data FILE` and `--data-template TPL`: FILE as written (`:ro` included).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataArg {
    pub file: PathBuf,
    pub template: Option<PathBuf>,
}

const KW_ASLR: &str = " kw.aslr=1";

/// Swap for the guest: zram, or a swap file on the data disk behind zswap. `None`: Node's default
/// size (half of the memory for zram, the whole memory for zswap), else MiB. A size below 1 MiB
/// means no swap, as in Node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Swap {
    Zram(Option<u64>),
    Zswap(Option<u64>),
}

/// What runs the guest's user code. The kernel keeps every decision either way.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CpuEngine {
    /// kwemu, the kernel's own interpreter and JIT.
    #[default]
    Kwemu,
    /// The native lane when it can run here, else kwemu with one line saying why.
    Auto,
    /// The native lane, or a start error naming why it cannot run (tests, measurements).
    Native,
}

/// The command-line words that ask the base initramfs for `swap`.
fn swap_args(swap: Option<Swap>) -> String {
    match swap {
        None | Some(Swap::Zram(Some(0)) | Swap::Zswap(Some(0))) => String::new(),
        Some(Swap::Zram(None)) => " kw.zram=50%".into(),
        Some(Swap::Zram(Some(m))) => format!(" kw.zram={m}"),
        Some(Swap::Zswap(None)) => " zswap.enabled=1 kw.swapfile=100%".into(),
        Some(Swap::Zswap(Some(m))) => format!(" zswap.enabled=1 kw.swapfile={m}"),
    }
}

/// How to boot; what the flags of `cli.rs` set.
#[derive(Clone, Debug)]
pub struct Options {
    /// None: the default kernel, `vendor/build/bundle/unkernel.wasm` under `cwd` when it is
    /// there or `cwd` is a source checkout, else the release's `unkernel-up.wasm`, downloaded once.
    pub kernel: Option<PathBuf>,
    pub initrd: Initrd,
    /// The whole command line. Else the bundle's (`Initrd::Bundled` only); with `Initrd::None`,
    /// `console=hvc0 root=/dev/wda ro` (distro) or `rw` (disks); else `console=hvc0 rdinit=/init`.
    pub append: Option<String>,
    /// Appends ` kw.user=NAME` to the command line.
    pub user: Option<String>,
    /// Appends ` kw.aslr=1` after `kw.user`: new bundles boot with guest ASLR off.
    pub aslr: bool,
    /// Appends the swap words after `kw.user` and before `kw.aslr`; the data disk holds a
    /// zswap file. A restore ignores it with the rest of the command line.
    pub swap: Option<Swap>,
    pub mem_mib: u64,
    /// Offers the JIT to the kernel. Without it kwemu runs everything on its interpreter.
    pub jit: bool,
    /// How many JIT modules the host compiles before it refuses more. None: the default.
    pub jit_budget: Option<u32>,
    /// The `KW_JIT_*` variables; `Options::default()` reads them from the process.
    pub jit_tuning: JitTuning,
    /// Prints the counters line on the log at exit.
    pub stats: bool,
    /// Where the compiled kernel is kept. None: compile the kernel on every start.
    pub cache_dir: Option<PathBuf>,
    /// The first disk; the default is none (the CLI's default is alpine).
    pub distro: Distro,
    /// `distro` is the CLI's default, not a `--distro`: the messages say which (js/cli.ts:427).
    pub distro_is_default: bool,
    /// The disks, in order, after the distro (/dev/wda without one).
    pub disks: Vec<DiskArg>,
    /// The data disk, after `disks`.
    pub data: Option<DataArg>,
    /// Keeps the guest's writes to the writable files in memory (discarded at exit); a missing
    /// data disk is still made.
    pub snapshot: bool,
    /// The source checkout where `vendor/build/disk/kwdata.kwsparse.gz` and a distro NAME are
    /// looked up; empty: the current directory.
    pub cwd: PathBuf,
    /// The network device; None: no device, as Node's SDK.
    pub net: Option<Net>,
    /// The guest channel; None: no device (`--no-vsock`). `Options::default()` has it with the
    /// closed limits and nothing listening, as Node's SDK, and reads its clock hook's switch.
    pub vsock: Option<Vsock>,
    /// The kwshm device; None: no device, as Node's default.
    pub shm: Option<Shm>,
    /// The CPUs to run the kernel on: an SMP kernel takes up to 16, another kernel runs on one
    /// (`Machine::cpus` tells what it got). 0 is not given (1 at a boot, the snapshot's at a restore).
    pub cpus: u32,
    /// Restores this snapshot instead of booting: `cpus` 0 takes its count; `mem_mib`, `initrd`, `append` do not apply.
    /// `Machine::start` drops its reference once the restore is done, before it returns.
    pub restore: Option<Arc<Snapshot>>,
    /// At the JIT budget, restart the kernel's code from a copy of its memory (D3.11). Default true.
    pub jit_reset: bool,
    /// The most guest task stacks the CPUs hold at once: a new task past it ends the machine with
    /// 255, `the guest has more than N tasks (max_tasks)`. None: no cap.
    pub max_tasks: Option<u32>,
    /// What runs user code: kwemu (the default) or the native lane.
    pub cpu_engine: CpuEngine,
    /// The lane compares its shadow tables with the kernel's at every entry (slow; tests).
    pub lane_check: bool,
    /// How the lane's CPUs reach the kernel: exits only (`Off`, the default), polled rings for
    /// busy CPUs (`Auto`), or rings only (`On`).
    pub lane_rings: RingMode,
    /// That CPU's next `sched_yield` once every CPU runs panics with "test panic".
    #[cfg(test)]
    pub(crate) panic_on_yield: Option<u32>,
    /// The lane's shadow pool per vCPU (`LaneOptions::pool_bytes`); None: the lane's default.
    #[cfg(test)]
    pub(crate) lane_pool_bytes: Option<usize>,
    /// `LaneOptions::test_flip_every_slices`.
    #[cfg(test)]
    pub(crate) lane_flip_every_slices: Option<u32>,
}

impl Options {
    /// Refuses more disks than the kernel takes: the distro, `disks` and the data disk.
    pub fn check_disk_count(&self) -> Result<(), String> {
        let count = usize::from(self.distro != Distro::None)
            + self.disks.len()
            + usize::from(self.data.is_some());
        if count > MAX_DISKS {
            return Err(format!(
                "--distro, --disk, --data: {count} disks, but the kernel takes at most {MAX_DISKS}"
            ));
        }
        Ok(())
    }
}

impl Default for Options {
    /// Reads `KW_JIT_*` and `UNKERNEL_VSOCK_CLOCK_HOOK` from the process's environment; set
    /// `jit_tuning: JitTuning::default()` and `vsock: Some(Vsock::closed())` to read none.
    fn default() -> Self {
        Self {
            kernel: None,
            initrd: Initrd::Bundled,
            append: None,
            user: None,
            aslr: false,
            swap: None,
            mem_mib: 512,
            jit: true,
            jit_budget: None,
            jit_tuning: JitTuning::from_env(|k| std::env::var(k).ok()),
            stats: false,
            cache_dir: engine::default_cache_dir(),
            distro: Distro::None,
            distro_is_default: false,
            disks: Vec::new(),
            data: None,
            snapshot: false,
            cwd: PathBuf::new(),
            net: None,
            vsock: Some(Vsock::closed().with_env(|k| std::env::var(k).ok())),
            shm: None,
            cpus: 0,
            restore: None,
            jit_reset: true,
            max_tasks: None,
            cpu_engine: CpuEngine::Kwemu,
            lane_check: false,
            lane_rings: lane_rings_default(),
            #[cfg(test)]
            panic_on_yield: None,
            #[cfg(test)]
            lane_pool_bytes: None,
            #[cfg(test)]
            lane_flip_every_slices: None,
        }
    }
}

/// `Off`; tests take `WASMKERNEL_TEST_LANE_RINGS` (auto, off or on), so a suite runs in each mode.
fn lane_rings_default() -> RingMode {
    #[cfg(test)]
    match std::env::var("WASMKERNEL_TEST_LANE_RINGS").as_deref() {
        Ok("auto") => return RingMode::Auto,
        Ok("on") => return RingMode::On,
        Ok("off") | Err(_) => {}
        Ok(v) => panic!("WASMKERNEL_TEST_LANE_RINGS={v}: auto, off or on"),
    }
    RingMode::Off
}

/// What all CPUs share: the console, the clock, the exit (first exit wins), the host's log.
pub(crate) struct Shared {
    pub control: Arc<Control>,
    pub output: Output,
    pub clock: MachineClock,
    /// Past a snapshot's copy that the machine must not run beyond: every CPU's run until its
    /// next stop point is thrown away (discard mode).
    pub discard: AtomicBool,
    /// Every CPU's task stacks, and `Options::max_tasks`.
    pub live: Arc<LiveTasks>,
    /// The CPUs that did not stop at the end and were left running.
    pub left_running: Arc<AtomicU32>,
    /// The start failed because the restore does not fit this machine.
    restore_refused: AtomicBool,
    /// `Options::cpu_engine`, `Options::lane_check` and `Options::lane_rings`.
    pub cpu_engine: CpuEngine,
    pub lane_check: bool,
    pub lane_rings: RingMode,
    /// The native lane: opened at CPU 0's probe, let go at the machine's end.
    lane: Mutex<LaneSlot>,
    exit: Mutex<Option<Exit>>,
    log: Mutex<Box<dyn Write + Send>>,
    /// `Options::panic_on_yield`.
    #[cfg(test)]
    pub panic_on_yield: Option<u32>,
    /// `Options::lane_pool_bytes`.
    #[cfg(test)]
    pub lane_pool_bytes: Option<usize>,
    /// `Options::lane_flip_every_slices`.
    #[cfg(test)]
    pub lane_flip_every_slices: Option<u32>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Shared {
    pub(crate) fn new(
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        log: Box<dyn Write + Send>,
    ) -> Self {
        Self {
            control,
            output: Output::new(out),
            clock: MachineClock::new(),
            discard: AtomicBool::new(false),
            live: LiveTasks::new(None),
            left_running: Arc::default(),
            restore_refused: AtomicBool::new(false),
            cpu_engine: CpuEngine::Kwemu,
            lane_check: false,
            lane_rings: RingMode::Off,
            lane: Mutex::new(LaneSlot::Unasked),
            exit: Mutex::new(None),
            log: Mutex::new(log),
            #[cfg(test)]
            panic_on_yield: None,
            #[cfg(test)]
            lane_pool_bytes: None,
            #[cfg(test)]
            lane_flip_every_slices: None,
        }
    }

    /// Records `e` unless an exit came first; true when `e` is the exit.
    pub(crate) fn exit_once(&self, e: Exit) -> bool {
        let mut exit = lock(&self.exit);
        if exit.is_some() {
            return false;
        }
        *exit = Some(e);
        true
    }

    pub(crate) fn exited(&self) -> Option<Exit> {
        lock(&self.exit).clone()
    }

    /// The host's log; a line written to it goes out at once.
    pub(crate) fn log(&self) -> MutexGuard<'_, Box<dyn Write + Send>> {
        lock(&self.log)
    }

    pub(crate) fn log_line(&self, line: &str) {
        let _ = writeln!(self.log(), "{line}");
    }

    pub(crate) fn lane(&self) -> MutexGuard<'_, LaneSlot> {
        lock(&self.lane)
    }
}

/// A machine's native lane.
pub(crate) enum LaneSlot {
    /// Not opened: kwemu runs user code, or CPU 0 has not probed yet.
    Unasked,
    /// The VM, its kicker, and the memory it maps, which the slot keeps alive past the Lane.
    Open(Arc<Lane>, Kicker, wasmtime::SharedMemory),
    /// Why it cannot run here: the probe answers its errno.
    Refused(Off),
}

/// Boots the kernel and returns once it exits; `out` gets the console, `log` the host's lines as
/// they happen. A NAME's or the default kernel's release is the environment's (`Lookup::from_env`).
/// `control` runs one machine, as with `Machine::start`.
pub fn run(
    opts: &Options,
    control: Arc<Control>,
    out: Box<dyn Write + Send>,
    log: Box<dyn Write + Send>,
) -> Exit {
    let lookup = Lookup {
        cwd: opts.cwd.clone(),
        ..Lookup::from_env()
    };
    run_in(opts, &lookup, control, out, log)
}

/// `run` with the release lookup `l`, whose `cwd` is `opts.cwd`.
pub(crate) fn run_in(
    opts: &Options,
    l: &Lookup,
    control: Arc<Control>,
    out: Box<dyn Write + Send>,
    log: Box<dyn Write + Send>,
) -> Exit {
    if let Err(e) = control.claim() {
        return e.exit;
    }
    run_machine(opts.clone(), l, control, out, log, |_| {}, |_| {})
}

/// What a started machine hands its embedder: the channel's API and the shm device's shared part
/// (each None without the device), and the CPUs the kernel runs on.
#[derive(Clone)]
pub(crate) struct Boot {
    pub chan: Option<ChanApi>,
    pub shm: Option<Arc<ShmShared>>,
    pub cpus: u32,
    /// Some when a distro boots over the vsock channel: where to warn that its image has no account `user`.
    pub watch_user: Option<Log>,
    /// The task count of `Machine::live_tasks`.
    pub live: Arc<LiveTasks>,
    /// `Machine::cpus_left_running`.
    pub left_running: Arc<AtomicU32>,
}

/// Starts the channel, boots, runs and ends one machine on the calling thread. `on_boot` is called once: with the `Boot`
/// when the kernel is loaded, compiled and instantiated, or with the exit when the start failed.
/// `on_exit` is called once with the exit when the CPUs have ended, before the channel stops.
pub(crate) fn run_machine(
    mut opts: Options,
    l: &Lookup,
    control: Arc<Control>,
    out: Box<dyn Write + Send>,
    log: Box<dyn Write + Send>,
    on_boot: impl FnOnce(Result<Boot, StartError>),
    on_exit: impl FnOnce(&Exit),
) -> Exit {
    let mut on_boot = Some(on_boot);
    let shared = Shared {
        live: LiveTasks::new(opts.max_tasks),
        cpu_engine: opts.cpu_engine,
        lane_check: opts.lane_check,
        lane_rings: opts.lane_rings,
        ..Shared::new(control.clone(), out, log)
    };
    #[cfg(test)]
    let shared = Shared {
        panic_on_yield: opts.panic_on_yield,
        lane_pool_bytes: opts.lane_pool_bytes,
        lane_flip_every_slices: opts.lane_flip_every_slices,
        ..shared
    };
    let shared = Arc::new(shared);
    let mut shm = None;
    // Outside the catch: the channel stops after the exit is told, on every path.
    let mut chan: Option<Channel> = None;
    // A host panic off a CPU's run (the boot, a JIT reset, the end) ends the machine as one on it does.
    let ran = panic::catch_unwind(AssertUnwindSafe(|| {
        // Before the kernel is read: listeners and forwards exist before it runs (M2).
        chan = match check_restore(&opts, &shared)
            .and_then(|()| start_channel(&opts, &control, thread_log(&shared)))
        {
            Err(reason) => return (Exit { code: 1, reason }, None),
            Ok(chan) => chan,
        };
        let hook = opts.vsock.as_ref().is_some_and(|v| v.clock_hook);
        let api = chan.as_ref().map(|c| c.api.clone());
        // A restore's given mounts go to the channel with the saved ones (D3.6 step 12).
        let given = match (&opts.restore, &opts.vsock) {
            (Some(_), Some(v)) => v.mounts.clone(),
            _ => Vec::new(),
        };
        let vsock = VsockDevice::new(chan.as_ref().map(|c| c.shared.clone()), hook)
            .with_channel(api.clone(), given);
        let watch_user =
            (opts.distro != Distro::None && api.is_some()).then(|| thread_log(&shared));
        let (live, left_running) = (shared.live.clone(), shared.left_running.clone());
        let booted = |s: Option<Arc<ShmShared>>, cpus: u32| {
            shm = s.clone();
            if let Some(f) = on_boot.take() {
                f(Ok(Boot {
                    chan: api,
                    shm: s,
                    cpus,
                    watch_user,
                    live,
                    left_running,
                }));
            }
        };
        boot_and_run(&mut opts, l, &shared, vsock, booted)
    }));
    // Armed until the exit is told: a panic in the steps before (a log writer) still tells it.
    let mut end = EndGuard {
        control: &control,
        shared: &shared,
        on_exit: Some(on_exit),
        exit: None,
        why: None,
        done: false,
    };
    let (exit, stats) = ran.unwrap_or_else(|p| {
        let why = format!("host panic: {}", cpu::panic_text(&*p));
        end.why = Some(why.clone());
        (fatal(&shared, why), None)
    });
    // Every CPU has dropped its lane: the VM goes before the exit is told, so the next machine
    // of the process can take it.
    drop(std::mem::replace(&mut *shared.lane(), LaneSlot::Unasked));
    end.told(&exit);
    // After the exit is told, as Node's `exited` settles before vsock and shm close.
    if let Some(c) = &mut chan {
        c.handle.stop();
    }
    if let Some(s) = &shm {
        s.close();
    }
    for line in stats.into_iter().flatten() {
        shared.log_line(&line);
    }
    // A failed start is told once the machine is over, its channel thread ended.
    if let Some(f) = on_boot.take() {
        let kind = match shared.restore_refused.load(Ordering::Relaxed) {
            true => StartErrorKind::RestoreRefused,
            false => StartErrorKind::Other,
        };
        let exit = exit.clone();
        f(Err(StartError { kind, exit }));
    }
    exit
}

/// The end of a machine: the Control stopped (a thread blocked in push_input returns, later
/// input is dropped), the exit told and the snapshots not taken failed. Dropped before `told`
/// ended (a panic), it does that with the exit known, else 255 and the first panic's text.
struct EndGuard<'a, F: FnOnce(&Exit)> {
    control: &'a Control,
    shared: &'a Shared,
    on_exit: Option<F>,
    exit: Option<Exit>,
    why: Option<String>,
    done: bool,
}

impl<F: FnOnce(&Exit)> EndGuard<'_, F> {
    fn told(&mut self, exit: &Exit) {
        self.exit = Some(exit.clone());
        self.control.stop(exit.clone());
        if let Some(f) = self.on_exit.take() {
            f(exit);
        }
        // After the exit is told: a snapshot's caller that sees this end sees the exit too.
        self.control.end_snapshots(exit);
        self.done = true;
    }
}

impl<F: FnOnce(&Exit)> Drop for EndGuard<'_, F> {
    fn drop(&mut self) {
        if self.done {
            return;
        }
        let why = self.why.take();
        let fallback = self.exit.take().unwrap_or_else(|| Exit {
            code: 255,
            reason: why.unwrap_or_else(|| "host panic: in the machine's end".into()),
        });
        // As `fatal`: a stop or an exit that came first wins.
        cpu::record(self.shared, fallback.clone());
        let exit = self.shared.exited().unwrap_or(fallback);
        self.control.stop(exit.clone());
        if let Some(f) = self.on_exit.take() {
            f(&exit);
        }
        self.control.end_snapshots(&exit);
    }
}

/// Boots CPU 0 with `vsock` and runs it to its exit, then ends the other CPUs: the exit, and the
/// `--stats` lines when asked. `booted` is called before the first task runs, with the CPU count.
/// A JIT reset ends one core and makes the next (D3.11); the counters add up over the cores.
fn boot_and_run(
    opts: &mut Options,
    l: &Lookup,
    shared: &Arc<Shared>,
    vsock: VsockDevice,
    booted: impl FnOnce(Option<Arc<ShmShared>>, u32),
) -> (Exit, Option<Vec<String>>) {
    let Booted {
        cpu,
        smp,
        compile,
        kernel,
        shm,
        cpus,
        next,
    } = match boot(opts, l, shared, vsock) {
        Ok(booted) => booted,
        Err(reason) => return (Exit { code: 1, reason }, None),
    };
    // The restore has copied the snapshot in and no CPU reads it again: drop the machine's reference.
    opts.restore = None;
    // The CLI's --timeout and --input clocks start here, as in js/cli.ts.
    shared.control.mark_started();
    booted(shm, cpus);
    let ran = Instant::now();
    let mut carry = Carry::new(cpus);
    let mut core = Some((cpu, smp));
    let exit = loop {
        let Some((mut cpu, smp)) = core.take() else {
            break fatal(shared, "jit reset: no core".into());
        };
        // A panic ends the machine; the end below still stops and joins the other CPUs (T5).
        let ran = match panic::catch_unwind(AssertUnwindSafe(|| cpu.run_core())) {
            Ok(ran) => ran,
            Err(p) => Ran::Exit(fatal(
                shared,
                format!("CPU 0: host panic: {}", cpu::panic_text(&*p)),
            )),
        };
        match ran {
            Ran::Exit(exit) => {
                core = Some((cpu, smp));
                break exit;
            }
            Ran::Reset(image, began) => match reset(cpu, smp, &image, &next, shared, &mut carry) {
                Ok(c) => {
                    core = Some(c);
                    shared.log_line(&format!(
                        "[host] jit reset: the budget of {} modules was used up; the kernel's code restarted from a copy of {:.1} MiB in {} ms",
                        next.budget.limit(),
                        image.data.len() as f64 / (1 << 20) as f64,
                        began.elapsed().as_millis()
                    ));
                }
                Err(why) => break fatal(shared, why),
            },
        }
    };
    let ran = ran.elapsed();
    let (c, ends) = match &mut core {
        Some((cpu, smp)) => {
            let ends = smp.as_ref().map(|s| s.end()).unwrap_or_default();
            (cpu.counts(), ends)
        }
        None => (Counts::default(), Vec::new()),
    };
    let name = kernel.file_name().unwrap_or(kernel.as_os_str());
    let stats = format!(
        "[host] {} (32-bit memory), compile {:.0} ms, ran {:.2} s, switches {}, idles {}, yields {}",
        name.to_string_lossy(),
        compile.as_secs_f64() * 1e3,
        ran.as_secs_f64(),
        carry.switches + c.switches,
        c.idles,
        carry.yields + c.yields
    );
    let lines = opts.stats.then(|| {
        let per_cpu: Vec<JitStats> = (0..cpus)
            .map(|n| {
                let now = match n {
                    0 => Some(&c.jit),
                    n => ends.iter().find(|e| e.cpu == n).map(|e| &e.counts.jit),
                };
                carry.total(n, now)
            })
            .collect();
        let total = sum_jit_stats(&per_cpu[0], &per_cpu[1..]);
        let resets = next.budget.resets().then_some(carry.resets);
        let mut lines = vec![stats, jit_line("jit", opts.jit, &total, resets)];
        if cpus > 1 {
            for (n, j) in per_cpu.iter().enumerate() {
                lines.push(jit_line(&format!("jit cpu{n}"), opts.jit, j, None));
            }
        }
        lines.extend(c.block.as_ref().map(block_line));
        lines.extend(c.net.as_ref().map(net_line));
        lines.extend(c.vsock.as_ref().map(vsock_line));
        if let LaneSlot::Open(lane, ..) = &*shared.lane() {
            lines.push(lane_line(&lane.stats(), shared.lane_check));
        }
        lines
    });
    (exit, lines)
}

/// `Auto`'s line when the lane cannot run this machine.
pub(crate) fn lane_off_line(off: &Off) -> String {
    format!("[host] native lane: off ({off}); kwemu runs user code")
}

/// `Native`'s start error when the lane cannot run this machine.
pub(crate) fn lane_refused(off: &Off) -> String {
    format!("native lane: {off}")
}

/// The line of a machine whose user code runs on the lane, on `cpus` CPUs.
pub(crate) fn lane_on_line(cpus: u32) -> String {
    let backend = match cfg!(target_os = "macos") {
        true => "Hypervisor.framework",
        false => "KVM",
    };
    let s = if cpus == 1 { "" } else { "s" };
    format!("[host] native lane: on ({backend}, {cpus} CPU{s})")
}

/// The lane line of `--stats`, with the rings' switches, events, withdraws and thread time; check
/// mode adds its confirmed mismatches and stale leaves.
pub(crate) fn lane_line(s: &Stats, check: bool) -> String {
    let secs = |ns: u64| to_fixed(ns, 1_000_000_000, 3);
    let mut line = format!(
        "[host] lane: exits {} (syscall {}, fault {}, fill {}, emulate {}, preempt {}, kick {}, \
         other {}), fills {}, batch-filled {}, re-levels {}, flushes {}, TLBI {}, icache pages {}, guest time \
         {} s, exit time {} s, ring on {}, ring off {}, ring events {}, exit events {}, \
         withdrawn {}, ring thread {} s",
        s.exits,
        s.exits_syscall,
        s.exits_fault,
        s.exits_fill,
        s.exits_emulate,
        s.exits_preempt,
        s.exits_kick,
        s.exits_other,
        s.fills,
        s.batch_filled,
        s.relevels,
        s.flushes,
        s.tlbi,
        s.icache_pages,
        secs(s.guest_ns),
        secs(s.exit_ns),
        s.ring_on,
        s.ring_off,
        s.events_ring,
        s.events_exit,
        s.withdrawn,
        secs(s.ring_thread_ns)
    );
    if check {
        let (m, stale) = (s.check_mismatches, s.check_stale);
        line.push_str(&format!(", check: {m} mismatches, {stale} stale"));
    }
    line
}

/// The lane cannot run this machine: `Native`'s start error, else `Auto`'s line, and the probe
/// answers why from now on.
pub(crate) fn lane_off(shared: &Shared, slot: &mut LaneSlot, off: Off) -> Result<(), String> {
    if shared.cpu_engine == CpuEngine::Native {
        return Err(lane_refused(&off));
    }
    shared.log_line(&lane_off_line(&off));
    *slot = LaneSlot::Refused(off);
    Ok(())
}

/// The selection's checks that need no VM, before the kernel runs: a host with a backend,
/// a kernel that imports the probe, over a shared memory, with no `kw.isa=` mask. The rest is
/// known at CPU 0's probe.
fn check_lane_kernel(kind: load::KernelKind, cmdline: &str, shared: &Shared) -> Result<(), String> {
    let mut slot = shared.lane();
    if shared.cpu_engine == CpuEngine::Kwemu || !matches!(*slot, LaneSlot::Unasked) {
        return Ok(());
    }
    let off = if let Some(off) = Lane::no_backend() {
        off
    } else if !kind.lane {
        Off::NoLaneKernel
    } else if !kind.shared {
        Off::NotShared
    } else if isa_masked(cmdline) {
        Off::IsaMasked
    } else {
        return Ok(());
    };
    lane_off(shared, &mut slot, off)
}

/// Whether a `kw.isa=` of the kernel's command line can turn a feature off (`armv8` or `-feat`):
/// the kernel then keeps user code on kwemu. Words after `--` are init's.
pub(crate) fn isa_masked(cmdline: &str) -> bool {
    cmdline
        .split_whitespace()
        .take_while(|w| *w != "--")
        .filter_map(|w| w.strip_prefix("kw.isa="))
        .flat_map(|v| v.split(','))
        .any(|t| t == "armv8" || t.starts_with('-'))
}

/// A JIT reset's new memory under the machine's lane, in place of the old.
fn remap_lane(shared: &Shared, memory: &wasmtime::SharedMemory) {
    if let LaneSlot::Open(lane, _, old) = &mut *shared.lane() {
        let (base, len) = cpu::lane_memory(memory);
        // SAFETY: every CPU of the old core has ended and dropped its Store with its LaneCpu; the
        // slot keeps the old memory until the remap returns, then the new one as `open` asks.
        unsafe { lane.remap(base, len) };
        *old = memory.clone();
    }
}

/// Fills the memory the lane maps with 0xff: after the remap only the new memory is right. Notes
/// the lane's system calls so far, so a test sees user code run on the lane after the reset.
#[cfg(test)]
fn poison_lane_memory(shared: &Shared) {
    if let LaneSlot::Open(lane, _, old) = &*shared.lane() {
        shared.control.reset_probe().lane_syscalls = Some(lane.stats().exits_syscall);
        let (base, len) = cpu::lane_memory(old);
        // SAFETY: every CPU of the old core has ended and the copy is taken: nothing reads it.
        unsafe { std::ptr::write_bytes(base, 0xff, len) };
    }
}

/// A JIT reset that cannot go on, or a panic of CPU 0, ends the machine: Node's fatal line, exit
/// 255; the machine's exit, which an earlier one keeps.
fn fatal(shared: &Shared, why: String) -> Exit {
    shared.log_line(&format!("[host] fatal: {why}"));
    let exit = Exit {
        code: 255,
        reason: why,
    };
    cpu::record(shared, exit.clone());
    shared.exited().unwrap_or(exit)
}

/// The counters of the cores a JIT reset ended, for `--stats`.
struct Carry {
    /// By CPU.
    jit: Vec<JitStats>,
    switches: u64,
    yields: u64,
    resets: u64,
}

impl Carry {
    fn new(cpus: u32) -> Carry {
        Carry {
            jit: vec![JitStats::default(); cpus as usize],
            switches: 0,
            yields: 0,
            resets: 0,
        }
    }

    /// CPU 0's counts and the other CPUs' ends of a core that a reset ended.
    fn add(&mut self, cpu0: Counts, ends: &[CpuEnd]) {
        self.switches += cpu0.switches;
        self.yields += cpu0.yields;
        self.resets += 1;
        let ends = ends.iter().map(|e| (e.cpu, &e.counts.jit));
        for (n, j) in std::iter::once((0, &cpu0.jit)).chain(ends) {
            if let Some(kept) = self.jit.get_mut(n as usize) {
                *kept = over_cores(kept, j);
            }
        }
    }

    /// CPU `n`'s counts over every core, `now` the running core's.
    fn total(&self, n: u32, now: Option<&JitStats>) -> JitStats {
        let kept = self.jit.get(n as usize).cloned().unwrap_or_default();
        match now {
            Some(now) => over_cores(&kept, now),
            None => kept,
        }
    }
}

/// One CPU's counts of an earlier core and a later one: the live modules are the later core's.
fn over_cores(before: &JitStats, after: &JitStats) -> JitStats {
    JitStats {
        asked: before.asked || after.asked,
        compiled: before.compiled + after.compiled,
        live: after.live,
        max_live: before.max_live.max(after.max_live),
        freed: before.freed + after.freed,
        failed: before.failed + after.failed,
        refused: before.refused + after.refused,
        compile_ns: before.compile_ns + after.compile_ns,
        max_compile_ns: before.max_compile_ns.max(after.max_compile_ns),
        bytes: before.bytes + after.bytes,
    }
}

/// What every core of the machine is made from, beyond CPU 0's parts: whether its memory is
/// shared, the JIT's setup and the machine's budget.
struct NextCore {
    shared_memory: bool,
    jit: JitConfig,
    budget: Arc<JitBudget>,
}

/// A JIT reset (D3.11): the other CPUs end, CPU 0's Store goes with every JIT module, and the
/// next core resumes from `image` on a fresh memory. Err is the text of a fatal.
fn reset(
    mut cpu: Cpu,
    smp: Option<Arc<Smp>>,
    image: &MemImage,
    next: &NextCore,
    shared: &Arc<Shared>,
    carry: &mut Carry,
) -> Result<(Cpu, Option<Arc<Smp>>), String> {
    let cpus = smp.as_ref().map_or(1, |s| s.cpus());
    let ends = match &smp {
        Some(s) => s.end_for_reset()?,
        None => Vec::new(),
    };
    drop(smp);
    #[cfg(test)]
    if std::mem::take(&mut shared.control.reset_probe().panic) {
        let first = shared.control.reset_probe().stop_first.take();
        if let Some(stop) = first {
            shared.control.stop(stop);
        }
        panic!("test panic in the reset");
    }
    carry.add(cpu.counts(), &ends);
    let mut parts = cpu.into_parts();
    // kwvsock resets every connection not kept: the channel's go on (S4: at most 2 s).
    if !parts.devices.vsock.keep_all() {
        shared.log_line(
            "[host] jit reset: the guest channel did not answer; the guest resets its connections",
        );
    }
    next.budget.reset();
    if next.shared_memory {
        let pages = parts.pages;
        let ty = wasmtime::MemoryType::shared(pages, pages);
        let memory = wasmtime::SharedMemory::new(&parts.engine, ty).map_err(|e| {
            format!(
                "jit reset: cannot make {} MiB of guest memory: {e:#}",
                pages / 16
            )
        })?;
        #[cfg(test)]
        if std::mem::take(&mut shared.control.reset_probe().poison_old_memory) {
            poison_lane_memory(shared);
        }
        remap_lane(shared, &memory);
        parts.memory = Some(memory);
    }
    let memory = parts.memory.clone();
    shared.discard.store(false, Ordering::Relaxed);
    let mut cpu = Cpu::boot(parts, Begin::Reset(image)).map_err(|e| format!("jit reset: {e}"))?;
    let smp = memory.filter(|_| cpus > 1).map(|memory| {
        shared.control.reopen_watch();
        other_cpus(&mut cpu, shared, next, memory, cpus, true)
    });
    Ok((cpu, smp))
}

/// The other CPUs of the core whose CPU 0 is `cpu`, on `memory`; `resume`: they resume a
/// restored or reset kernel (`kw_secondary_resume`).
fn other_cpus(
    cpu: &mut Cpu,
    shared: &Arc<Shared>,
    next: &NextCore,
    memory: wasmtime::SharedMemory,
    cpus: u32,
    resume: bool,
) -> Arc<Smp> {
    let (word0, init_flag, prof) = cpu.smp_addresses();
    let (engine, module) = cpu.kernel();
    let smp = Smp::new(SmpParts {
        shared: shared.clone(),
        engine,
        module,
        memory,
        cpus,
        clock: shared.clock.clone(),
        jit: next.jit,
        budget: next.budget.clone(),
        word0,
        init_flag,
        prof,
        resume,
    });
    cpu.attach_smp(smp.clone());
    smp
}

/// The CPU count asked: `Options::cpus`, or when that is 0 the snapshot's at a restore, else 1.
fn asked_cpus(opts: &Options) -> u32 {
    match (opts.cpus, &opts.restore) {
        (0, Some(s)) => s.cpus,
        (0, None) => 1,
        (n, _) => n,
    }
}

/// A restore that does not fit: Node's text, and the start's kind.
pub(crate) fn refused(shared: &Shared, why: String) -> String {
    shared.restore_refused.store(true, Ordering::Relaxed);
    format!("snapshot: {why}")
}

/// A restore's checks before anything starts (Node's `createKernelOn`): the CPU count asked,
/// then the mounts.
fn check_restore(opts: &Options, shared: &Shared) -> Result<(), String> {
    let Some(s) = &opts.restore else {
        return Ok(());
    };
    let given = opts.vsock.as_ref().map_or(&[][..], |v| &v.mounts);
    let saved = s.devices.0.get("vsock").and_then(|v| v.get("mounts"));
    snapshot::cpu_mismatch(s.cpus, asked_cpus(opts))
        .or_else(|| mounts::mount_mismatch(saved, given))
        .map_or(Ok(()), |why| Err(refused(shared, why)))
}

/// The guest channel of a machine: the CPU's queues, the API's end and the running thread.
pub(crate) struct Channel {
    pub shared: Arc<VsockShared>,
    pub api: ChanApi,
    pub handle: ChanHandle,
}

/// The channel loop of `opts.vsock` with its forwards bound, running; None without the device.
pub(crate) fn start_channel(
    opts: &Options,
    control: &Arc<Control>,
    log: Log,
) -> Result<Option<Channel>, String> {
    let Some(v) = &opts.vsock else {
        return Ok(None);
    };
    // Node's createKernel checks the names before it boots (`parseCommands`).
    for c in &v.commands {
        commands::check_command_name(&c.name).map_err(|e| e.message)?;
    }
    let cannot = |e: std::io::Error| format!("cannot start the guest channel: {e}");
    let (mut lp, shared, api) =
        ChanLoop::new(&v.limits, control.clone(), log.clone()).map_err(cannot)?;
    boot_channel(&mut lp, v, opts.restore.is_some(), &api, &log)?;
    let handle = chanloop::start(lp).map_err(cannot)?;
    Ok(Some(Channel {
        shared,
        api,
        handle,
    }))
}

/// What the loop serves before the kernel runs: the forwards bound, the boot's mounts (a restore's
/// come with `RestoreState`), the host commands and the WASI server.
fn boot_channel(
    lp: &mut ChanLoop,
    v: &Vsock,
    restore: bool,
    api: &ChanApi,
    log: &Log,
) -> Result<(), String> {
    // Before anything here can connect: a forward's client or the commands' sync.
    let mut b = [0u8; 4];
    if restore && crate::entropy::fill(&mut b).is_ok() {
        lp.host.restored(u32::from_ne_bytes(b));
    }
    for f in &v.forwards {
        let g = f.guest_port;
        let (_, addr) = lp
            .forward(f)
            .map_err(|e| format!("cannot forward {} to guest port {g}: {e}", f.host))?;
        log(&format!(
            "[host] forwarding {addr} to the guest's 127.0.0.1:{g}"
        ));
    }
    if !restore {
        lp.boot_mounts(v.mounts.clone());
    }
    lp.boot_commands(v.commands.clone());
    if let Some(w) = &v.wasi {
        let core = WasiCore::new(w, log.clone())
            .map_err(|e| format!("cannot start the WASI engine: {e}"))?;
        lp.serve_port(w.port, core.sink(api.clone())).map_err(|e| {
            format!(
                "cannot serve WASI programs on vsock port {}: {}",
                w.port, e.message
            )
        })?;
    }
    Ok(())
}

/// A log for the network and channel threads: they write the host's log from their own thread.
fn thread_log(shared: &Arc<Shared>) -> Log {
    let shared = shared.clone();
    Arc::new(move |l: &str| shared.log_line(l))
}

/// `n / div` with `digits` decimals, as JavaScript's `toFixed` prints the quotient: a half
/// rounds up (Rust's `{:.N}` rounds it to even). Exact for integers, as these counters are.
fn to_fixed(n: u64, div: u64, digits: u32) -> String {
    let scale = 10_u128.pow(digits);
    let (n, div) = (u128::from(n) * scale, u128::from(div));
    let q = n / div + u128::from(2 * (n % div) >= div);
    match digits {
        0 => q.to_string(),
        d => format!("{}.{:0w$}", q / scale, q % scale, w = d as usize),
    }
}

/// The CPUs' counters summed as `js/core/jit.ts` does: the longest compile is the largest one.
fn sum_jit_stats(first: &JitStats, rest: &[JitStats]) -> JitStats {
    let mut s = first.clone();
    for o in rest {
        s.asked |= o.asked;
        s.compiled += o.compiled;
        s.live += o.live;
        s.max_live += o.max_live;
        s.freed += o.freed;
        s.failed += o.failed;
        s.refused += o.refused;
        s.compile_ns += o.compile_ns;
        s.bytes += o.bytes;
        s.max_compile_ns = s.max_compile_ns.max(o.max_compile_ns);
    }
    s
}

/// The JIT line of `--stats`, in the format of `js/cli.ts` where both hosts have the number;
/// with `resets`, the machine's JIT resets at its end.
fn jit_line(who: &str, on: bool, j: &JitStats, resets: Option<u64>) -> String {
    if !j.asked {
        return format!("[host] {who}: not in this kernel");
    }
    if !on {
        return format!("[host] {who}: off");
    }
    let line = format!(
        "[host] {who}: {} compiled, {} live (max {}), {} freed, {} failed, {} ms compiling {} KiB (longest {} ms); {} refused",
        j.compiled,
        j.live,
        j.max_live,
        j.freed,
        j.failed,
        to_fixed(j.compile_ns, 1_000_000, 0),
        to_fixed(j.bytes, 1024, 0),
        to_fixed(j.max_compile_ns, 1_000_000, 2),
        j.refused
    );
    match resets {
        Some(n) => format!("{line}, resets {n}"),
        None => line,
    }
}

/// The block line of `--stats`, as `js/cli.ts` prints it for a machine with disks.
fn block_line(b: &BlockStats) -> String {
    let mib = |n: u64| to_fixed(n, 1 << 20, 1);
    format!(
        "[host] block: {} reads ({} MiB), {} writes ({} MiB), {} flushes, {} discards, {} async",
        b.reads,
        mib(b.bytes_read),
        b.writes,
        mib(b.bytes_written),
        b.flushes,
        b.discards,
        b.asyncs
    )
}

/// The network line of `--stats`, which `js/cli.ts` does not have: frames the guest sent and
/// took, frames dropped either way, and the TCP connections and UDP flows it opened.
fn net_line(n: &NetStats) -> String {
    format!(
        "[host] net: {} frames out, {} frames in, {} dropped, {} TCP connections, {} UDP flows",
        n.frames_out, n.frames_in, n.dropped, n.tcp, n.udp
    )
}

/// The vsock line of `--stats`, which `js/cli.ts` does not have: packets the guest sent and took,
/// sends answered -EAGAIN, and the connections the host accepted or made.
fn vsock_line(v: &VsockDeviceStats) -> String {
    format!(
        "[host] vsock: {} packets out, {} packets in, {} refused, {} connections",
        v.packets_out, v.packets_in, v.refused, v.connections
    )
}

/// A machine ready to run, with its other CPUs, the compile time, the kernel file, the shm
/// device's shared part and the CPU count.
struct Booted {
    cpu: Cpu,
    smp: Option<Arc<Smp>>,
    compile: Duration,
    kernel: PathBuf,
    shm: Option<Arc<ShmShared>>,
    cpus: u32,
    next: NextCore,
}

/// The bundle's SMP kernel when `smp` is asked, the file is not SMP and it carries the patch;
/// else the file.
fn derive_smp(bytes: Vec<u8>, smp: bool, log: &dyn Fn(&str)) -> Result<Vec<u8>, String> {
    // A file `kernel_kind` cannot read is left to `read_kernel_file`'s error.
    let up = load::kernel_kind(&bytes).is_ok_and(|k| !k.smp);
    if !smp || !up || !kpatch::has_smp_patch(&bytes) {
        return Ok(bytes);
    }
    let t = Instant::now();
    match kpatch::smp_kernel_from_bundle(&bytes) {
        Ok(Some(smp)) => {
            log(&format!(
                "[host] SMP kernel from the bundle's patch ({:.0} ms)",
                t.elapsed().as_secs_f64() * 1e3
            ));
            Ok(smp)
        }
        Ok(None) => Ok(bytes),
        Err(e) => Err(format!(
            "Deriving the SMP kernel from the bundle failed: {e}"
        )),
    }
}

/// Whether a machine of `opts` asks for the native lane, which `lane_unavailable` can refuse.
fn wants_lane(opts: &Options) -> bool {
    opts.cpu_engine != CpuEngine::Kwemu && opts.restore.is_none()
}

/// Why the lane cannot run the kernel file `bytes` here: no backend, or no probe in the kernel.
fn lane_unavailable(bytes: &[u8]) -> Option<Off> {
    let no_probe = load::kernel_kind(bytes).is_ok_and(|k| !k.lane);
    Lane::no_backend().or(no_probe.then_some(Off::NoLaneKernel))
}

/// As js/cli.ts: with more than one CPU, a UP kernel that carries the patch becomes the SMP one.
/// So it does for the lane, which runs a shared memory, also on one CPU; a restore takes the
/// kernel its snapshot names (the banner), so a 1-CPU lane machine's save gets the SMP one. The
/// banner is read only when the CPU count and the lane leave the kernel open.
fn wants_smp(opts: &Options, bytes: &[u8], lane: bool) -> bool {
    asked_cpus(opts) > 1
        || lane
        || (opts.restore.as_deref())
            .is_some_and(|s| !load::data_holds(bytes, s.fingerprint.as_bytes()))
}

/// The kernel wasm that a start of `opts` compiles, and where it came from: `boot`'s steps,
/// with the lane's refusal as an error instead of the machine's log line.
pub(crate) fn kernel_wasm(opts: &Options) -> Result<(Vec<u8>, Option<engine::Origin>), String> {
    let l = Lookup {
        cwd: opts.cwd.clone(),
        ..Lookup::from_env()
    };
    let log = |_: &str| {};
    let kernel = match &opts.kernel {
        Some(k) => k.clone(),
        None => Finder::new(&l)
            .kernel(&log)
            .map_err(|e| format!("the default kernel: {e}"))?,
    };
    let cannot = |e: &dyn Display| format!("cannot load the kernel {}: {e}", kernel.display());
    let (bytes, file) = engine::read_with_id(&kernel).map_err(|e| cannot(&e))?;
    let mut lane = wants_lane(opts);
    if lane && let Some(off) = lane_unavailable(&bytes) {
        if opts.cpu_engine == CpuEngine::Native {
            return Err(lane_refused(&off));
        }
        lane = false;
    }
    let smp = wants_smp(opts, &bytes, lane);
    let bytes = derive_smp(bytes, smp, &log)?;
    let origin = file.map(|file| engine::Origin { file, smp });
    let wasm = load::read_kernel_file(bytes).map_err(|e| cannot(&e))?.wasm;
    Ok((wasm, origin))
}

/// Compiles the kernel that a machine of `opts` runs into `opts.cache_dir`, under the name its
/// start loads, as a file of mode 0644 in folders of mode 0755 (made when missing), so that other
/// uids can read it; the cache file. A file of that mode that loads is kept.
pub fn precompile(opts: &Options) -> Result<PathBuf, String> {
    let dir = (opts.cache_dir.as_deref()).ok_or("precompile needs a cache folder (cache_dir)")?;
    engine::make_shared_dir(dir)
        .map_err(|e| format!("cannot make the cache folder {}: {e}", dir.display()))?;
    if !engine::dir_is_safe(dir) {
        return Err(format!(
            "the cache folder {} is a symlink, not ours or root's, or others can write it",
            dir.display()
        ));
    }
    let (wasm, origin) = kernel_wasm(opts)?;
    let engine = wasmtime::Engine::new(&engine::config())
        .map_err(|e| format!("cannot set up wasmtime: {e:#}"))?;
    engine::precompile_into(&engine, &wasm, origin.as_ref(), dir)
}

/// Set once a start said that the cache cannot store the kernel: one line per process.
static UNSTORED_SAID: AtomicBool = AtomicBool::new(false);

/// Everything before the first task runs; an error is the reason of exit code 1.
fn boot(
    opts: &Options,
    l: &Lookup,
    shared: &Arc<Shared>,
    vsock: VsockDevice,
) -> Result<Booted, String> {
    opts.check_disk_count()?;
    if let Some(net) = &opts.net {
        netroutes::check_routes(&net.routes)?;
    }
    let log = |line: &str| shared.log_line(line);
    let mut find = Finder::new(l);
    let kernel = match &opts.kernel {
        Some(k) => k.clone(),
        None => find
            .kernel(&log)
            .map_err(|e| format!("the default kernel: {e}"))?,
    };
    let path = match &opts.kernel {
        Some(k) => k.display(),
        None => kernel.strip_prefix(&l.cwd).unwrap_or(&kernel).display(),
    };
    let cannot = |e: &dyn Display| format!("cannot load the kernel {path}: {e}");
    let t = Instant::now();
    let (bytes, file) = engine::read_with_id(&kernel).map_err(|e| {
        // js/cli.ts:391: a missing default kernel says how to make one.
        let missing = e.kind() == std::io::ErrorKind::NotFound && opts.kernel.is_none();
        let hint = if missing {
            " (build it with kernel/build.sh base, or pass --kernel)"
        } else {
            ""
        };
        format!("{}{hint}", cannot(&e))
    })?;
    let restore = opts.restore.as_deref();
    let asked = asked_cpus(opts);
    let mut lane = wants_lane(opts);
    // A host with no backend, then a file without the probe, is refused before any kernel is
    // swapped for the lane.
    if lane && let Some(off) = lane_unavailable(&bytes) {
        lane_off(shared, &mut shared.lane(), off)?;
        lane = false;
    }
    let smp = wants_smp(opts, &bytes, lane);
    let bytes = derive_smp(bytes, smp, &log)?;
    let origin = file.map(|file| engine::Origin { file, smp });
    let load::KernelFile {
        wasm,
        initrd: bundled_initrd,
        cmdline: bundled_cmdline,
        datadisk,
    } = load::read_kernel_file(bytes).map_err(|e| cannot(&e))?;
    let read = t.elapsed();
    // Before the disks, so that a missing file makes no data disk (js/cli.ts:414). A restore
    // has no initrd.
    let initrd = match &opts.initrd {
        _ if restore.is_some() => None,
        Initrd::Bundled => Some(bundled_initrd.ok_or_else(|| {
            format!("the kernel {path} has no bundled initramfs: pass --initrd FILE (or none)")
        })?),
        Initrd::None => None,
        Initrd::File(f) => Some(
            std::fs::read(f).map_err(|e| format!("cannot load the initrd {}: {e}", f.display()))?,
        ),
    };
    // A restore checks the count the kernel grants before the disks, as Node's boot does.
    let granted = match restore {
        Some(s) => {
            let kind = load::kernel_kind(&wasm).map_err(|e| cannot(&e))?;
            let cpus = smp::cpu_count(asked, kind, &log);
            if let Some(why) = snapshot::cpu_mismatch(s.cpus, cpus) {
                return Err(refused(shared, why));
            }
            Some(cpus)
        }
        None => None,
    };
    // Before the compile, so a bad disk fails at once.
    let block = open_disks(opts, &mut find, &wasm, datadisk, shared)?;
    if let Some(s) = restore {
        let present = Present {
            vsock: opts.vsock.is_some(),
            shm: opts.shm.is_some(),
            network: opts.net.is_some(),
        };
        let mac = opts.net.as_ref().map(|n| n.mac);
        let why = snapshot::disk_mismatch(&s.disks, &block.states())
            .or_else(|| snapshot::device_mismatch(&s.devices, &present, mac));
        if let Some(why) = why {
            return Err(refused(shared, why));
        }
    }
    let kind = load::kernel_kind(&wasm).map_err(|e| cannot(&e))?;
    let cpus = granted.unwrap_or_else(|| smp::cpu_count(asked, kind, &log));
    // A build that dropped the fences leaves smp_mb() and the like ordering nothing between CPUs.
    if cpus > 1 && !load::code_may_fence(&wasm) {
        log(&format!(
            "[host] warning: the kernel {path} has no atomic.fence, so its memory barriers order nothing across its {cpus} CPUs (see kernel/README.md)"
        ));
    }
    let t = Instant::now();
    let engine = wasmtime::Engine::new(&engine::config())
        .map_err(|e| format!("cannot set up wasmtime: {e:#}"))?;
    if let Some(dir) = &opts.cache_dir {
        engine::make_cache_dir(dir);
        if !engine::dir_is_safe(dir) {
            shared.log_line(&format!(
                "[host] cache directory {} not used: it is missing, a symlink, not ours, or writable by others",
                dir.display()
            ));
        }
    }
    let (module, source) =
        engine::kernel_module(&engine, &wasm, origin.as_ref(), opts.cache_dir.as_deref())
            .map_err(|e| cannot(&format_args!("{e:#}")))?;
    match source {
        engine::Source::Refused(file) => shared.log_line(&format!(
            "[host] cache file {} not used: not a regular file of ours, or others can write it; compiled again",
            file.display()
        )),
        engine::Source::Unstored(why) if !UNSTORED_SAID.swap(true, Ordering::Relaxed) => {
            let dir = opts.cache_dir.as_deref().unwrap_or(Path::new(""));
            shared.log_line(&format!(
                "[host] cache directory {} cannot store the compiled kernel ({why}): each start compiles it again",
                dir.display()
            ));
        }
        _ => {}
    }
    drop(wasm);
    let compile = read + t.elapsed();
    // A restore's memory is the snapshot's size, whatever `mem_mib` says.
    let pages = match restore {
        Some(s) => load::check_pages(&module, s.memory_bytes() / 65_536),
        None => load::memory_pages(&module, opts.mem_mib),
    }
    .map_err(|e| cannot(&e))?;
    let memory = kind
        .shared
        .then(|| wasmtime::SharedMemory::new(&engine, wasmtime::MemoryType::shared(pages, pages)))
        .transpose()
        .map_err(|e| format!("cannot make {} MiB of guest memory: {e:#}", pages / 16))?;

    // An empty initrd is no initrd, as in js/core/kernel.ts.
    let initrd = initrd.filter(|i| !i.is_empty()).map(Arc::<[u8]>::from);
    // The bundle's command line only with the bundle's initramfs (js/cli.ts:346-347).
    let bundled_cmdline =
        bundled_cmdline.filter(|c| !c.is_empty() && opts.initrd == Initrd::Bundled);
    let default = match (
        &opts.initrd,
        opts.distro != Distro::None,
        opts.disks.is_empty(),
    ) {
        (Initrd::None, true, _) => DISTRO_CMDLINE,
        (Initrd::None, false, false) => DISK_CMDLINE,
        _ => DEFAULT_CMDLINE,
    };
    let mut cmdline = opts
        .append
        .clone()
        .or(bundled_cmdline)
        .unwrap_or_else(|| default.into());
    if let Some(user) = &opts.user {
        cmdline.push_str(" kw.user=");
        cmdline.push_str(user);
    }
    cmdline.push_str(&swap_args(opts.swap));
    if opts.aslr {
        cmdline.push_str(KW_ASLR);
    }
    check_lane_kernel(kind, &cmdline, shared)?;
    let wasi = WasiState::new(&cmdline, initrd, shared.clock.clone());
    // Before the kernel starts: the probe is a Store of its own, never run inside an import.
    let fma = opts.jit && jit::fma_fused(&engine);
    let wide_mul = opts.jit && jit::wide_mul(&engine);
    let jit_cfg = JitConfig {
        enabled: opts.jit,
        tuning: opts.jit_tuning,
        fma,
        wide_mul,
    };
    // One budget for every CPU of the machine; its end resets the kernel's code when the kernel
    // can resume one (`kw_resume`).
    let limit = opts.jit_budget.unwrap_or(DEFAULT_JIT_BUDGET) as usize;
    let resets = opts.jit_reset && module.get_export("kw_resume").is_some();
    let budget = JitBudget::with_resets(limit, resets.then(|| shared.control.clone()));
    let jit = JitHost::new(jit_cfg, budget.clone());
    let net = NetDevice::new(opts.net.clone(), shared.control.clone(), thread_log(shared));
    // The kernel asks for kwshm by importing its init; without that import every request is ENODEV.
    let shm = opts.shm.as_ref().map(|cfg| {
        let driver = module
            .imports()
            .any(|i| i.module() == "unkernel" && i.name() == "wasm_driver_shm_init");
        ShmShared::new(cfg, driver, shared.control.clone(), thread_log(shared))
    });
    // A kernel that reports its syncs gets a sync answered at the end of one (js/core/kernel.ts).
    let reports = module
        .imports()
        .any(|i| i.module() == "unkernel" && i.name() == "wasm_sync_end");
    shared.control.set_sync_reports(reports);
    let hook = opts.shm.as_ref().is_some_and(|s| s.clock_hook);
    let next = NextCore {
        shared_memory: kind.shared,
        jit: jit_cfg,
        budget: budget.clone(),
    };
    let mut cpu = Cpu::boot(
        CpuParts {
            shared: shared.clone(),
            engine: engine.clone(),
            module: module.clone(),
            pages,
            memory: memory.clone(),
            wasi,
            jit,
            devices: Devices {
                block,
                net,
                vsock,
                shm: ShmDevice::new(shm.clone(), hook),
            },
        },
        restore.map_or(Begin::Start, Begin::Restore),
    )?;
    // `cpu_count` gives more than one only to a kernel with a shared memory.
    let smp = memory
        .filter(|_| cpus > 1)
        .map(|memory| other_cpus(&mut cpu, shared, &next, memory, cpus, restore.is_some()));
    Ok(Booted {
        cpu,
        smp,
        compile,
        kernel,
        shm,
        cpus,
        next,
    })
}

/// The disks in order, /dev/wda first: the distro, the `--disk` disks, then the data disk.
/// `find` finds a distro NAME, `kernel` is the kernel file, `bundled` its data disk template.
fn open_disks(
    opts: &Options,
    find: &mut Finder,
    kernel: &[u8],
    bundled: Option<Vec<u8>>,
    shared: &Arc<Shared>,
) -> Result<BlockHost, String> {
    let done = Completions::new(shared.control.clone());
    let mut open = Vec::with_capacity(opts.disks.len() + 2);
    let log = |l: &str| shared.log_line(l);
    // HTTP disks log from their fetch threads.
    let http_log: Log = {
        let shared = shared.clone();
        Arc::new(move |l: &str| shared.log_line(l))
    };
    if let Distro::Url(url) = &opts.distro {
        open.push(open_distro_url(url, &done, &http_log)?);
    } else if let Some((file, shown)) =
        images::distro_file(&opts.distro, opts.distro_is_default, find, kernel, &log)?
    {
        let sha256 = match &opts.distro {
            Distro::File { sha256, .. } => sha256.as_deref(),
            _ => None,
        };
        open.push(open_distro(&file, &shown, sha256, &done, &log)?);
    }
    for d in &opts.disks {
        open.push(open_disk(d, opts.snapshot, &http_log)?);
    }
    let data_at = open.len();
    if let Some(data) = &opts.data {
        open.push(open_disk(
            &data_disk(data, bundled, &opts.cwd, shared)?,
            opts.snapshot,
            &http_log,
        )?);
    }
    let block = BlockHost::new(open, done)?;
    if let Some(data) = &opts.data {
        let name = char::from(b'a' + data_at as u8);
        shared.log_line(&format!(
            "[host] data disk: {} is /dev/wd{name}",
            data.file.display()
        ));
    }
    Ok(block)
}

/// The distro image `file`: read-only (`--snapshot` has nothing to keep), checked by its head.
fn open_distro(
    file: &Path,
    shown: &str,
    sha256: Option<&str>,
    done: &Arc<Completions>,
    log: &dyn Fn(&str),
) -> Result<Box<dyn Disk>, String> {
    let mut disk = FileDisk::open(file, true)?;
    let mut head = vec![0; disk.size().min(images::HEAD) as usize];
    disk.read(0, &mut head, Ticket(0), done)
        .map_err(|e| format!("cannot read the distro {shown}: {e}"))?;
    images::check_distro(&head, shown, log)?;
    images::distro_disk(Box::new(disk), shown, None, sha256, done)
}

/// A distro URL: strict and without an overlay, checked by the probe's chunk 0.
fn open_distro_url(url: &str, done: &Arc<Completions>, log: &Log) -> Result<Box<dyn Disk>, String> {
    // Its errors start with the URL.
    let disk = HttpDisk::open(url, true, &HttpConfig::default(), log.clone())
        .map_err(|e| format!("cannot open the distro {e}"))?;
    images::check_distro(disk.head(), url, &**log)?;
    // Node's `info.name` for a URL is the URL alone.
    images::distro_disk(Box::new(disk), url, Some(url), None, done)
}

/// With `snapshot`, a writable file is opened read-only under an in-memory overlay. A URL is
/// never written: without `:ro` it always has the overlay.
fn open_disk(d: &DiskArg, snapshot: bool, log: &Log) -> Result<Box<dyn Disk>, String> {
    if d.path.starts_with("http://") || d.path.starts_with("https://") {
        // Its errors start with the URL.
        let http = HttpDisk::open(&d.path, d.read_only, &HttpConfig::default(), log.clone())
            .map_err(|e| format!("cannot open the disk {e}"))?;
        return Ok(if d.read_only {
            Box::new(http)
        } else {
            Box::new(Overlay::new(Box::new(http)))
        });
    }
    let wrap = snapshot && !d.read_only;
    let file = FileDisk::open(Path::new(&d.path), d.read_only || wrap)?;
    Ok(if wrap {
        Box::new(Overlay::new(Box::new(file)))
    } else {
        Box::new(file)
    })
}

/// `V:ro` is V read-only, unless a file has the whole name (js/cli.ts:481-484).
pub fn disk_of(arg: &str, exists: impl Fn(&str) -> bool) -> DiskArg {
    match arg.strip_suffix(":ro") {
        Some(path) if !exists(arg) => DiskArg {
            path: path.into(),
            read_only: true,
        },
        _ => DiskArg {
            path: arg.into(),
            read_only: false,
        },
    }
}

/// A source checkout's data disk template, under `Options::cwd`.
const CHECKOUT_TEMPLATE: &str = "vendor/build/disk/kwdata.kwsparse.gz";

/// `--data V` (js/cli.ts:490-503): the disk V names by `--disk`'s rule; when that file is
/// missing, V is made from the template.
fn data_disk(
    data: &DataArg,
    bundled: Option<Vec<u8>>,
    cwd: &Path,
    shared: &Shared,
) -> Result<DiskArg, String> {
    let shown = data.file.display();
    let v = data
        .file
        .to_str()
        .ok_or_else(|| format!("--data: {shown} is not a UTF-8 path"))?;
    let exists = |p: &str| Path::new(p).exists();
    let disk = disk_of(v, exists);
    if exists(&disk.path) {
        return Ok(disk);
    }
    // `what` for the messages; Node's log line says `from` (a file, or "the bundled template").
    let (bytes, what, from) = match (&data.template, bundled) {
        (Some(t), _) => {
            let from = t.display().to_string();
            (
                read_template(t, &from, v)?,
                format!("the template {from}"),
                from,
            )
        }
        (None, Some(b)) => {
            let from = "the bundled template".to_string();
            (b, from.clone(), from)
        }
        (None, None) => {
            let t = cwd.join(CHECKOUT_TEMPLATE);
            (
                read_template(&t, CHECKOUT_TEMPLATE, v)?,
                format!("the template {CHECKOUT_TEMPLATE}"),
                CHECKOUT_TEMPLATE.to_string(),
            )
        }
    };
    let img = kwsparse::read(&bytes).map_err(|e| format!("--data: {what}: {e}"))?;
    kwsparse::create_image(&data.file, &img)
        .map_err(|e| format!("--data: cannot create {shown}: {e}"))?;
    shared.log_line(&format!(
        "[host] data disk: created {shown} ({} MiB) from {from}",
        img.size as f64 / 1048576.0
    ));
    Ok(disk_of(v, exists))
}

/// The template file `path`, which the messages call `shown`; `v` is the `--data` value.
fn read_template(path: &Path, shown: &str, v: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| match e.kind() {
        std::io::ErrorKind::NotFound => {
            format!("--data: no {v} and no template {shown} (kernel/build.sh datadisk)")
        }
        _ => format!("--data: cannot read the template {shown}: {e}"),
    })
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use std::fs;
    use std::io::{self, Write};
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, Mutex};
    use std::thread;
    use std::time::{Duration, Instant};

    use crate::commands::{CommandContext, CommandExit, CommandFailure, CommandSpec};
    use crate::console::{Control, Exit, SyncEnd};
    use crate::disk::{F_FLUSH, F_RO};
    use crate::images::Fs;
    use crate::images::tests::head;
    use crate::kwsparse::tests::{gz, img, tmp_files};
    use crate::limits::ChannelLimits;
    use crate::net::NetBackendKind;
    use crate::netloop::Probe;
    use crate::netpolicy::Policy;
    use crate::netstack::{DEFAULT_MAC, GATEWAY, GATEWAY_MAC};
    use crate::nettest;
    use crate::release;
    use crate::testdir::{NoWrites, SMP_BOOT, TempDir};
    use crate::testhttp::{self, Reply, Server};
    use crate::testwisp::{Mode, WispServer};
    use crate::vsock::{ForwardSpec, Vsock};
    use crate::vsockhost::{FIRST_HOST_PORT, OP_REQUEST};
    use crate::vsocktest::{GuestSock, LoopRig, kept_log};
    use sha2::Digest;
    use std::net::SocketAddr;

    #[test]
    fn first_exit_wins() {
        let s = Shared::new(Control::new(), Box::new(io::sink()), Box::new(io::sink()));
        let e = |code| Exit {
            code,
            reason: "x".into(),
        };
        assert_eq!(s.exited(), None);
        assert!(s.exit_once(e(0)));
        assert!(!s.exit_once(e(124)));
        assert_eq!(s.exited(), Some(e(0)));
    }

    #[derive(Clone, Default)]
    pub(crate) struct Sink {
        pub(crate) buf: Arc<Mutex<Vec<u8>>>,
        echo: bool,
    }
    impl Write for Sink {
        fn write(&mut self, b: &[u8]) -> io::Result<usize> {
            if self.echo {
                print!("{}", String::from_utf8_lossy(b));
            }
            self.buf.lock().unwrap().extend_from_slice(b);
            Ok(b.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    impl Sink {
        pub(crate) fn text(&self) -> String {
            String::from_utf8_lossy(&self.buf.lock().unwrap()).into_owned()
        }
    }

    struct Broken;
    impl Write for Broken {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::ErrorKind::BrokenPipe.into())
        }
        fn flush(&mut self) -> io::Result<()> {
            Err(io::ErrorKind::BrokenPipe.into())
        }
    }

    #[derive(Debug)]
    pub(crate) struct Run {
        pub(crate) exit: Exit,
        pub(crate) out: String,
        pub(crate) log: String,
    }

    /// `super::run` with the lookup `lookup` makes: the tests never read the environment.
    pub(crate) fn run(
        opts: &Options,
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        log: Box<dyn Write + Send>,
    ) -> Exit {
        run_in(opts, &lookup(opts), control, out, log)
    }

    /// A release that nobody serves, kept beside the compile cache (a temporary folder).
    pub(crate) fn lookup(opts: &Options) -> Lookup {
        Lookup {
            cwd: opts.cwd.clone(),
            release_url: Some("http://127.0.0.1:1/".into()),
            build_tag: None,
            cache: opts.cache_dir.as_ref().map(|d| d.join("release")),
            temp: None,
            latest: "http://127.0.0.1:1/page.json".into(),
            downloads: "http://127.0.0.1:1/download/".into(),
            http: HttpConfig::default(),
        }
    }

    /// Options for a tiny kernel: no initrd, 64 MiB (an initrd needs 32 MiB free), a temporary cache directory.
    pub(crate) fn options(kernel: PathBuf, cache: &Path) -> Options {
        Options {
            kernel: Some(kernel),
            initrd: Initrd::None,
            append: None,
            user: None,
            aslr: false,
            swap: None,
            mem_mib: 64,
            jit: true,
            jit_budget: None,
            jit_tuning: JitTuning::default(),
            stats: false,
            cache_dir: Some(cache.to_path_buf()),
            distro: Distro::None,
            distro_is_default: false,
            disks: Vec::new(),
            data: None,
            snapshot: false,
            cwd: cache.parent().unwrap().to_path_buf(),
            net: None,
            // Tests that want the devices set them.
            vsock: None,
            shm: None,
            cpus: 1,
            restore: None,
            jit_reset: true,
            max_tasks: None,
            cpu_engine: CpuEngine::Kwemu,
            lane_check: false,
            lane_rings: lane_rings_default(),
            panic_on_yield: None,
            lane_pool_bytes: None,
            lane_flip_every_slices: None,
        }
    }

    /// `options` for `wasm`, written into `dir` beside the cache.
    pub(crate) fn kernel_options(dir: &TempDir, wasm: &[u8]) -> Options {
        let kernel = dir.0.join("kernel.wasm");
        fs::write(&kernel, wasm).unwrap();
        options(kernel, &dir.cache())
    }

    fn run_with(
        wasm: &[u8],
        control: Arc<Control>,
        out: Box<dyn Write + Send>,
        tune: impl FnOnce(&mut Options, &TempDir),
    ) -> (Exit, String) {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, wasm);
        tune(&mut opts, &dir);
        let log = Sink::default();
        let exit = run(&opts, control, out, Box::new(log.clone()));
        (exit, log.text())
    }

    pub(crate) fn run_wasm(wasm: &[u8], tune: impl FnOnce(&mut Options)) -> Run {
        let out = Sink::default();
        let (exit, log) = run_with(wasm, Control::new(), Box::new(out.clone()), |o, _| tune(o));
        Run {
            exit,
            out: out.text(),
            log,
        }
    }

    pub(crate) fn wat(text: &str) -> Vec<u8> {
        wat::parse_str(text).unwrap()
    }

    fn run_file(text: &str) -> Exit {
        run_wasm(&wat(text), |_| {}).exit
    }

    fn run_bytes(b: &[u8]) -> Exit {
        run_wasm(b, |_| {}).exit
    }

    /// A tiny "kernel": the exports the host needs, with `extra` imports or data beside the two
    /// imports every kernel has. `addr` is the type of the address globals.
    fn kernel(addr: &str, extra: &str, start: &str, ret_from_fork: &str) -> String {
        format!(
            r#"(module
              (import "env" "memory" (memory 1 65536))
              (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
              (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
              {extra}
              (table (export "__indirect_function_table") 1 funcref)
              (global (export "wasm_host_irqs") {addr} ({addr}.const 1024))
              (global (export "_end") {addr} ({addr}.const 4096))
              (func (export "ret_from_fork") (param i64 i64) {ret_from_fork})
              (func (export "_start") {start}))"#
        )
    }

    pub(crate) fn tiny(extra: &str, start: &str) -> String {
        kernel("i32", extra, start, "unreachable")
    }

    const WRITE: &str = r#"(import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))"#;
    const YIELD: &str =
        r#"(import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))"#;

    /// Adds the custom section `name` at the end of a module, as `kernel/tools/bundle.mjs` does.
    fn with_section(wasm: &[u8], name: &str, data: &[u8]) -> Vec<u8> {
        fn leb(mut n: usize, out: &mut Vec<u8>) {
            loop {
                let b = (n & 0x7f) as u8;
                n >>= 7;
                if n == 0 {
                    out.push(b);
                    return;
                }
                out.push(b | 0x80);
            }
        }
        let mut body = Vec::new();
        leb(name.len(), &mut body);
        body.extend_from_slice(name.as_bytes());
        body.extend_from_slice(data);
        let mut v = wasm.to_vec();
        v.push(0);
        leb(body.len(), &mut v);
        v.extend_from_slice(&body);
        v
    }

    #[test]
    fn rejects_module_without_kernel_exports() {
        let e = run_file(r#"(module (import "env" "memory" (memory 151 65536)))"#);
        assert_eq!(e.code, 1);
        assert!(e.reason.contains("_start"), "{}", e.reason);
    }

    #[test]
    fn rejects_a_file_that_is_not_wasm() {
        let e = run_bytes(b"hello");
        assert_eq!(e.code, 1);
        assert!(!e.reason.is_empty());
        let r = run_wasm(b"", |o| {
            o.kernel = Some(PathBuf::from("/nonexistent/kernel.wasm"))
        });
        assert_eq!(r.exit.code, 1);
        assert!(r.exit.reason.contains("/nonexistent/kernel.wasm"), "{r:?}");
    }

    #[test]
    fn a_shared_memory_kernel_boots_on_one_cpu() {
        let k = tiny("", "(call $exit (i32.const 0))")
            .replace("(memory 1 65536)", "(memory 1 65536 shared)");
        let r = run_wasm(&wat(&k), |_| {});
        assert_eq!(r.exit.code, 0, "{r:?}");
    }

    /// The lane's probe: the kernel exits with its answer negated.
    pub(crate) const PROBE: &str =
        r#"(import "unkernel" "wasm_driver_wkcpu_init" (func $probe (result i32)))"#;
    pub(crate) const EXIT_PROBE: &str = "(call $exit (i32.sub (i32.const 0) (call $probe)))";

    #[test]
    fn default_engine_is_kwemu() {
        assert_eq!(Options::default().cpu_engine, CpuEngine::Kwemu);
        assert!(!Options::default().lane_check);
        // kwemu answers the probe -ENODEV, as a host without an engine (Node) does, and says nothing.
        let k = tiny(PROBE, EXIT_PROBE).replace("(memory 1 65536)", "(memory 1 65536 shared)");
        let r = run_wasm(&wat(&k), |_| {});
        assert_eq!(r.exit.code, 19, "{r:?}");
        assert!(!r.log.contains("native lane"), "{r:?}");
    }

    #[test]
    fn a_lane_call_without_the_lane_ends_the_machine_255() {
        let calls = [
            (
                "select",
                "(drop (call $f (i32.const 1) (i64.const 0)))",
                "(param i32 i64) (result i32)",
            ),
            (
                "run",
                "(drop (call $f (i64.const 0) (i64.const 0)))",
                "(param i64 i64) (result i32)",
            ),
            (
                "set-pgd",
                "(call $f (i64.const 0) (i64.const 0))",
                "(param i64 i64)",
            ),
            (
                "flush",
                "(call $f (i64.const 0) (i64.const 0) (i64.const 0))",
                "(param i64 i64 i64)",
            ),
            ("kick", "(call $f (i32.const 0))", "(param i32)"),
            ("reset", "(call $f (i64.const 0))", "(param i64)"),
            (
                "time-map",
                "(drop (call $f (i64.const 0)))",
                "(param i64) (result i32)",
            ),
        ];
        for (name, call, ty) in calls {
            let import = format!(r#"(import "wasmkernel:cpu" "{name}" (func $f {ty}))"#);
            let k = tiny(&import, &format!("{call} (call $exit (i32.const 0))"));
            let r = run_wasm(&wat(&k), |_| {});
            let why = format!("the kernel called wasmkernel:cpu.{name} with the native lane off");
            assert_eq!((r.exit.code, &r.exit.reason), (255, &why), "{r:?}");
            assert!(r.log.contains(&format!("[host] fatal: {why}")), "{r:?}");
        }
    }

    /// An SMP kernel as `kpatch/fixtures/smp.wat` builds one: a shared memory and the four SMP
    /// imports. It prints `count=1 start=-38 flag=2048` when the host answers so, else exits 1.
    fn smp_one_cpu_kernel(flag_export: &str, want_flag: i64) -> String {
        format!(
            r#"(module
              (import "env" "memory" (memory 1 65536 shared))
              (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
              (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
              (import "unkernel" "wasm_cpu_count" (func $count (result i32)))
              (import "unkernel" "wasm_cpu_start" (func $start (param i32 i64) (result i32)))
              (import "unkernel" "wasm_init_flag" (func $flag (result i64)))
              (import "unkernel" "wasm_stack_drop" (func $drop (param i64)))
              {flag_export}
              (table (export "__indirect_function_table") 1 funcref)
              (global (export "wasm_host_irqs") i32 (i32.const 1024))
              (global (export "_end") i32 (i32.const 4096))
              (data (i32.const 100) "count=1 start=-38 flag=2048\0a")
              (func (export "ret_from_fork") (param i64 i64) unreachable)
              (func (export "_start")
                (if (i32.ne (call $count) (i32.const 1)) (then (call $exit (i32.const 1))))
                (if (i32.ne (call $start (i32.const 1) (i64.const 0)) (i32.const -38))
                  (then (call $exit (i32.const 1))))
                (if (i64.ne (call $flag) (i64.const {want_flag})) (then (call $exit (i32.const 1))))
                (call $drop (i64.const 5))
                (i32.store (i32.const 0) (i32.const 100))
                (i32.store (i32.const 4) (i32.const 28))
                (drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
                (call $exit (i32.const 0))))"#
        )
    }

    #[test]
    fn an_smp_kernel_on_one_cpu_counts_1_and_cannot_start_cpu_1() {
        let with = smp_one_cpu_kernel(
            r#"(global (export "__wasm_init_memory_flag") i32 (i32.const 2048))"#,
            2048,
        );
        let r = run_wasm(&wat(&with), |_| {});
        assert_eq!(
            (r.exit.code, r.out.as_str()),
            (0, "count=1 start=-38 flag=2048\n"),
            "{r:?}"
        );
        // Without the export the flag's address is 0.
        let without = smp_one_cpu_kernel("", 0);
        let r = run_wasm(&wat(&without), |_| {});
        assert_eq!(r.exit.code, 0, "{r:?}");
    }

    /// Runs `UNKERNEL_TEST_SMP_KERNEL` on `cpus` CPUs with `initramfs/<cpio>` from beside
    /// `UNKERNEL_TEST_KERNEL`'s bundle and the command line `append`, stopped after 900 s.
    /// Without them, None and the skip line.
    fn run_real_smp(cpus: u32, cpio: &str, append: &str) -> Option<Run> {
        run_real_smp_stopped(cpus, cpio, append, 900, "the test gave up")
    }

    /// `run_real_smp`, stopped with 124 and `reason` `secs` after the start, as `--timeout` does.
    fn run_real_smp_stopped(
        cpus: u32,
        cpio: &str,
        append: &str,
        secs: u64,
        reason: &str,
    ) -> Option<Run> {
        run_real_smp_with(cpus, cpio, append, secs, reason, |_| {})
    }

    /// The options of `run_real_smp` in `dir`; without the kernels, None and the skip line.
    pub(crate) fn real_smp_options(
        cpus: u32,
        cpio: &str,
        append: &str,
        dir: &TempDir,
    ) -> Option<Options> {
        // Words after ` -- ` go to init, not the kernel: the flag goes before them.
        let append = match append.split_once(" -- ") {
            Some((kernel, init)) => format!("{kernel}{SMP_BOOT} -- {init}"),
            None => format!("{append}{SMP_BOOT}"),
        };
        let (Some(k), Some(smp)) = (
            std::env::var_os("UNKERNEL_TEST_KERNEL"),
            std::env::var_os("UNKERNEL_TEST_SMP_KERNEL"),
        ) else {
            eprintln!("skipped: set UNKERNEL_TEST_SMP_KERNEL (and UNKERNEL_TEST_KERNEL)");
            return None;
        };
        let initrd = PathBuf::from(k)
            .parent()
            .and_then(Path::parent)
            .map(|b| b.join("initramfs").join(cpio));
        let Some(initrd) = initrd.filter(|i| i.is_file()) else {
            eprintln!("skipped: no initramfs/{cpio} beside the kernel's bundle");
            return None;
        };
        Some(Options {
            kernel: Some(smp.into()),
            initrd: Initrd::File(initrd),
            append: Some(append),
            cache_dir: Some(dir.cache()),
            cpus,
            ..Options::default()
        })
    }

    /// `run_real_smp_stopped` with the options `tune` changes.
    pub(crate) fn run_real_smp_with(
        cpus: u32,
        cpio: &str,
        append: &str,
        secs: u64,
        reason: &str,
        tune: impl FnOnce(&mut Options),
    ) -> Option<Run> {
        let dir = TempDir::new();
        let mut opts = real_smp_options(cpus, cpio, append, &dir)?;
        tune(&mut opts);
        let control = Control::new();
        let (out, log) = (Sink::default(), Sink::default());
        let (giver, (done, ran)) = (control.clone(), std::sync::mpsc::channel::<()>());
        let reason = reason.to_string();
        let guard = thread::spawn(move || {
            let gave_up = Err(std::sync::mpsc::RecvTimeoutError::Timeout);
            if giver.wait_started() && ran.recv_timeout(Duration::from_secs(secs)) == gave_up {
                giver.stop(Exit { code: 124, reason });
            }
        });
        let exit = run(&opts, control, Box::new(out.clone()), Box::new(log.clone()));
        drop(done);
        guard.join().unwrap();
        let (out, log) = (out.text(), log.text());
        eprintln!("{out}\n[test] log:\n{log}[test] exit: {exit:?}");
        Some(Run { exit, out, log })
    }

    const KWTEST: &str = "console=hvc0 rdinit=/usr/bin/kwtest";

    #[test]
    fn kwtest_passes_on_the_smp_kernel_on_one_cpu() {
        let Some(r) = run_real_smp(1, "base-test.cpio", KWTEST) else {
            return;
        };
        assert!(r.out.contains("kwtest: 0 failure(s)"), "{r:?}");
        assert_eq!(r.exit.code, 0, "{r:?}");
    }

    /// kwtest prints `one CPU online (...skipped)` for an SMP check when the others are not up.
    fn assert_no_smp_check_skipped(r: &Run, what: &str) {
        let skipped: Vec<_> = r
            .out
            .lines()
            .filter(|l| l.contains("one CPU online"))
            .collect();
        assert!(skipped.is_empty(), "{what}: {skipped:?} {r:?}");
    }

    #[test]
    fn kwtest_smp_checks_never_skip() {
        let append = format!("{KWTEST} -- smp");
        for cpus in [2, 4] {
            let Some(r) = run_real_smp(cpus, "base-test.cpio", &append) else {
                return;
            };
            assert!(r.out.contains("kwtest: 0 failure(s)"), "{cpus} CPUs: {r:?}");
            assert_no_smp_check_skipped(&r, &format!("{cpus} CPUs"));
        }
    }

    #[test]
    fn kwtest_passes_on_2_and_4_cpus() {
        for cpus in [2, 4] {
            let Some(r) = run_real_smp(cpus, "base-test.cpio", KWTEST) else {
                return;
            };
            assert!(r.out.contains("kwtest: 0 failure(s)"), "{cpus} CPUs: {r:?}");
            assert_no_smp_check_skipped(&r, &format!("{cpus} CPUs"));
            assert_eq!(r.exit.code, 0, "{cpus} CPUs: {r:?}");
        }
    }

    #[test]
    fn kwtest_smp_checks_pass_5_times_on_2_cpus() {
        let append = format!("{KWTEST} -- smp");
        for run in 1..=5 {
            let Some(r) = run_real_smp(2, "base-test.cpio", &append) else {
                return;
            };
            assert!(r.out.contains("kwtest: 0 failure(s)"), "run {run}: {r:?}");
            assert_no_smp_check_skipped(&r, &format!("run {run}"));
            assert_eq!(r.exit.code, 0, "run {run}: {r:?}");
        }
    }

    #[test]
    fn nproc_is_the_cpu_count() {
        let append = r#"console=hvc0 rdinit=/bin/sh -- -c "nproc; poweroff -f""#;
        for cpus in [2, 4] {
            let Some(r) = run_real_smp(cpus, "base.cpio", append) else {
                return;
            };
            let want = cpus.to_string();
            assert!(
                r.out.lines().any(|l| l.trim() == want),
                "{cpus} CPUs: {r:?}"
            );
            assert_eq!(r.exit.code, 0, "{cpus} CPUs: {r:?}");
            assert_every_cpu_stopped(&r);
        }
    }

    /// Shell lines that put the shell into a cgroup of CPU `cpu` alone: the initramfs's busybox
    /// has no taskset. `/usr/bin/kwtest cpu` then says where its children run.
    fn on_cpu(cpu: u32) -> String {
        format!(
            "mkdir -p /mnt/c{cpu}; echo {cpu} > /mnt/c{cpu}/cpuset.cpus; echo $$ > /mnt/c{cpu}/cgroup.procs"
        )
    }

    const CPUSETS: &str = "mount -t cgroup2 none /mnt; echo +cpuset > /mnt/cgroup.subtree_control";

    #[test]
    fn poweroff_from_cpu_1_exits_0() {
        let pin = on_cpu(1);
        let append = format!(
            r#"console=hvc0 rdinit=/bin/sh -- -c "{CPUSETS}; {pin}; /usr/bin/kwtest cpu; echo on-cpu-$?; poweroff -f""#
        );
        for cpus in [2, 4] {
            let Some(r) = run_real_smp(cpus, "base-test.cpio", &append) else {
                return;
            };
            assert!(r.out.contains("on-cpu-1"), "{cpus} CPUs: {r:?}");
            assert_eq!(r.exit.code, 0, "{cpus} CPUs: {r:?}");
            assert_every_cpu_stopped(&r);
        }
    }

    #[test]
    fn a_timeout_with_busy_cpus_exits_124() {
        // A busy loop on CPU 0 and one on CPU 1; at 4 CPUs the others idle.
        let busy = |cpu: u32| {
            let pin = on_cpu(cpu);
            format!(
                "sh -c '{pin}; /usr/bin/kwtest cpu; echo busy-on-cpu-$?; while :; do :; done' &"
            )
        };
        let (b0, b1) = (busy(0), busy(1));
        let append =
            format!(r#"console=hvc0 rdinit=/bin/sh -- -c "{CPUSETS}; {b0} {b1} sleep 1000""#);
        for cpus in [2, 4] {
            let Some(r) =
                run_real_smp_stopped(cpus, "base-test.cpio", &append, 10, "timeout after 10s")
            else {
                return;
            };
            for cpu in [0, 1] {
                let line = format!("busy-on-cpu-{cpu}");
                assert!(r.out.contains(&line), "{cpus} CPUs: {r:?}");
            }
            let got = (r.exit.code, r.exit.reason.as_str());
            assert_eq!(got, (124, "timeout after 10s"), "{cpus} CPUs: {r:?}");
            assert_every_cpu_stopped(&r);
        }
    }

    /// The store that marks the data as initialised, first in `smp_kernel`'s `_start`.
    const INIT_FLAG_2: &str = "(i32.atomic.store (i32.const 2048) (i32.const 2))";
    /// Starts CPU 1 with the idle argument 0, else exit 10.
    pub(crate) const START_1: &str = r#"
        (if (i32.ne (call $start (i32.const 1) (i64.const 0)) (i32.const 0))
          (then (call $exit (i32.const 10))))"#;
    /// CPU 0 tries to start CPU 1 (it cannot on one CPU) and exits 0.
    const START_1_THEN_EXIT: &str = r#"
        (drop (call $start (i32.const 1) (i64.const 0)))
        (call $exit (i32.const 0))"#;
    /// The bit the test kernels' CPUs raise in CPU 0's word to say they are done.
    pub(crate) const DONE: u32 = 1 << 16;
    /// Another CPU reads its clock until the machine ends, as an idle CPU does between waits.
    pub(crate) const CLOCK_LOOP: &str = r#"
        (loop $clock
          (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 1608)))
          (br $clock))"#;

    /// A many-CPU kernel: a shared memory, the SMP imports, `__wasm_init_memory_flag` at 2048
    /// (set to 2 first in `_start`), `kw_prof` at 3072 (version 2, CPU N's word at 1024 + 64 N,
    /// so CPU 0's is `wasm_host_irqs`). `_start` runs `cpu0`; `kw_secondary_entry(idle)` runs
    /// `secondary`, then waits on CPU 1's word and yields, until the machine ends.
    /// `ret_from_fork` switches back to its parent and dies. Text: "idle=" at 256, "\n" at 261,
    /// "line from cpu 0\n" at 262, "line from cpu 1\n" at 278, "no stop bit\n" at 294. It holds an
    /// `atomic.fence`, as a real SMP kernel does, so the host does not warn about it.
    pub(crate) fn smp_kernel(cpu0: &str, secondary: &str) -> String {
        format!(
            r#"(module
              (import "env" "memory" (memory 1 65536 shared))
              (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
              (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
              (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
              (import "wasi_snapshot_preview1" "poll_oneoff" (func $poll (param i32 i32 i32 i32) (result i32)))
              (import "wasi_snapshot_preview1" "clock_time_get" (func $clock (param i32 i64 i32) (result i32)))
              (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
              (import "unkernel" "kw_host_jit_compile" (func $compile (param i64 i64 i32 i32) (result i32)))
              (import "unkernel" "wasm_cpu_count" (func $count (result i32)))
              (import "unkernel" "wasm_cpu_start" (func $start (param i32 i64) (result i32)))
              (import "unkernel" "wasm_init_flag" (func $flag (result i64)))
              (import "unkernel" "wasm_stack_drop" (func $drop (param i64)))
              (table (export "__indirect_function_table") 1 funcref)
              (global (export "wasm_host_irqs") i32 (i32.const 1024))
              (global (export "__wasm_init_memory_flag") i32 (i32.const 2048))
              (global (export "kw_prof") i32 (i32.const 3072))
              (global (export "_end") i32 (i32.const 8192))
              (data (i32.const 256) "idle=\0aline from cpu 0\0aline from cpu 1\0ano stop bit\0a")
              (func $print (param $iov i32) (param $p i32) (param $n i32)
                (i32.store (local.get $iov) (local.get $p))
                (i32.store offset=4 (local.get $iov) (local.get $n))
                (drop (call $write (i32.const 1) (local.get $iov) (i32.const 1)
                  (i32.add (local.get $iov) (i32.const 8)))))
              ;; v in decimal, through the iovec at iov; the 20 bytes below iov are its buffer.
              (func $num (param $iov i32) (param $v i64) (local $p i32)
                (local.set $p (local.get $iov))
                (loop $digit
                  (local.set $p (i32.sub (local.get $p) (i32.const 1)))
                  (i32.store8 (local.get $p)
                    (i32.wrap_i64 (i64.add (i64.const 48) (i64.rem_u (local.get $v) (i64.const 10)))))
                  (local.set $v (i64.div_u (local.get $v) (i64.const 10)))
                  (br_if $digit (i64.ne (local.get $v) (i64.const 0))))
                (call $print (local.get $iov) (local.get $p) (i32.sub (local.get $iov) (local.get $p))))
              ;; CPU 0 idles until the machine stops it: ten waits of 1 s at most, then exit 3.
              (func $idle0 (local $n i32)
                (i32.store (i32.const 16) (i32.const 1))
                (i64.store (i32.const 24) (i64.const 1000000000))
                (loop $wait
                  (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
                  (local.set $n (i32.add (local.get $n) (i32.const 1)))
                  (br_if $wait (i32.lt_u (local.get $n) (i32.const 10))))
                (call $exit (i32.const 3)))
              ;; Waits in wasm until `bit` is up in CPU 0's word; 5 s without a wake is exit 4.
              (func $wait0 (param $bit i32)
                (block $up
                  (loop $wait
                    (br_if $up (i32.and (i32.atomic.load (i32.const 1024)) (local.get $bit)))
                    (br_if $wait (i32.ne (memory.atomic.wait32 (i32.const 1024) (i32.const 0)
                      (i64.const 5000000000)) (i32.const 2)))
                    (call $exit (i32.const 4)))))
              ;; CPU 0 spins in wasm, with no stop point, until `bit` is up in its word: 1; after 5 s
              ;; of its clock (no stop point on CPU 0), 0.
              (func $spin0 (param $bit i32) (result i32) (local $end i64)
                (local.set $end (i64.add (call $now0) (i64.const 5000000000)))
                (loop $spin
                  (if (i32.and (i32.atomic.load (i32.const 1024)) (local.get $bit))
                    (then (return (i32.const 1))))
                  (br_if $spin (i64.lt_u (call $now0) (local.get $end))))
                (i32.const 0))
              (func $now0 (result i64)
                (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 1600)))
                (i64.load (i32.const 1600)))
              (func $raise0 (param $bit i32)
                (drop (i32.atomic.rmw.or (i32.const 1024) (local.get $bit)))
                (drop (memory.atomic.notify (i32.const 1024) (i32.const 1))))
              (func (export "ret_from_fork") (param i64 i64)
                (drop (call $switch (local.get 1) (local.get 0) (i32.const 0) (i32.const 1)))
                unreachable)
              (func (export "_start")
                {INIT_FLAG_2}
                (i32.store (i32.const 3072) (i32.const 2))
                (i32.store (i32.const 3128) (i32.const 1024))
                (i32.store (i32.const 3132) (i32.const 1088))
                (i32.store (i32.const 3136) (i32.const 1152))
                (i32.store (i32.const 3140) (i32.const 1216))
                {cpu0})
              (func (export "kw_secondary_entry") (param $idle i64)
                {secondary}
                (loop $idle
                  (drop (memory.atomic.wait32 (i32.const 1088) (i32.const 0) (i64.const -1)))
                  (drop (call $yield))
                  (br $idle)))
              (func $fence atomic.fence))"#
        )
    }

    /// `run_wasm` of `smp_kernel(cpu0, secondary)` on `cpus` CPUs.
    fn run_smp(cpus: u32, cpu0: &str, secondary: &str) -> Run {
        run_wasm(&wat(&smp_kernel(cpu0, secondary)), |o| o.cpus = cpus)
    }

    /// Boots `wasm` on `cpus` CPUs without running it.
    fn boot_smp(wasm: &[u8], cpus: u32) -> (Booted, Sink, TempDir) {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, wasm);
        opts.cpus = cpus;
        let log = Sink::default();
        let shared = Arc::new(Shared::new(
            Control::new(),
            Box::new(io::sink()),
            Box::new(log.clone()),
        ));
        let vsock = VsockDevice::new(None, false);
        let booted = boot(&opts, &lookup(&opts), &shared, vsock).unwrap();
        (booted, log, dir)
    }

    fn assert_every_cpu_stopped(r: &Run) {
        assert!(!r.log.contains("did not stop"), "{r:?}");
    }

    #[test]
    fn cpu_1_starts_and_gets_its_idle_argument() {
        let cpu0 = format!(
            r#"
            (if (i32.ne (call $start (i32.const 1) (i64.const 1234)) (i32.const 0))
              (then (call $exit (i32.const 10))))
            (call $wait0 (i32.const {DONE}))
            (call $print (i32.const 512) (i32.const 256) (i32.const 5))
            (call $num (i32.const 600) (i64.load (i32.const 1280)))
            (call $print (i32.const 512) (i32.const 261) (i32.const 1))
            (call $exit (i32.const 0))"#
        );
        let cpu1 = format!(
            "(i64.store (i32.const 1280) (local.get $idle)) (call $raise0 (i32.const {DONE}))"
        );
        let r = run_smp(2, &cpu0, &cpu1);
        assert_eq!((r.exit.code, r.out.as_str()), (0, "idle=1234\n"), "{r:?}");
        assert_every_cpu_stopped(&r);
    }

    #[test]
    fn cpu_start_is_enosys_out_of_range_twice_or_while_ending() {
        let start = |cpu: i32, want: i32, code: i32| {
            format!(
                "(if (i32.ne (call $start (i32.const {cpu}) (i64.const 0)) (i32.const {want}))
                   (then (call $exit (i32.const {code}))))"
            )
        };
        let cpu0 = [
            start(0, -38, 11),
            start(2, -38, 12),
            start(-1, -38, 13),
            start(1, 0, 14),
            start(1, -38, 15),
            "(call $exit (i32.const 0))".into(),
        ]
        .concat();
        let r = run_smp(2, &cpu0, "");
        assert_eq!(r.exit.code, 0, "{r:?}");
        let again = "[host] cannot start CPU 1: it was started before";
        assert_eq!(r.log.matches(again).count(), 1, "{r:?}");
        assert_eq!(r.log.matches("[host]").count(), 1, "{r:?}");
        // A machine that is ending starts no CPU.
        let k = smp_kernel(
            &[start(1, -38, 16), "(call $exit (i32.const 0))".into()].concat(),
            "",
        );
        let (mut b, log, _dir) = boot_smp(&wat(&k), 2);
        assert!(b.smp.as_ref().unwrap().end().is_empty());
        let exit = b.cpu.run();
        assert_eq!(exit.code, 0, "{exit:?} {}", log.text());
    }

    #[test]
    fn cpu_start_in_discard_answers_enosys() {
        use crate::smpsnaptest::snap_kernel;
        // CPU 1 is started only past a stop snapshot's copy; 0x1B04 keeps the answer.
        let cpu0 = "(i32.store (i32.const 0x1B04) (i32.const 7)) (call $run)";
        let start = "(i32.store (i32.const 0x1B04) (call $start (i32.const 1) (i64.const 4321)))";
        let (mut b, log, _dir) = boot_smp(&wat(&snap_kernel(cpu0, start)), 2);
        let smp = b.smp.clone().unwrap();
        let ctl = smp.parts.shared.control.clone();
        ctl.mark_started();
        let asker = thread::spawn(move || {
            let stop = crate::snapshot::SnapshotOptions {
                stop: true,
                ..Default::default()
            };
            ctl.snapshot(stop).map(|s| s.cpus())
        });
        let exit = b.cpu.run();
        let ends = smp.end();
        assert_eq!(asker.join().unwrap().ok(), Some(2), "{}", log.text());
        assert_eq!(
            (exit.code, exit.reason.as_str()),
            (0, "stopped after a snapshot")
        );
        let (ram, mut store) = (
            crate::mem::Ram::Shared(smp.parts.memory.clone()),
            wasmtime::Store::new(&smp.parts.engine, ()),
        );
        let answer = ram.view(&mut store).load_u32(0x1B04).map(|v| v as i32);
        assert_eq!(answer, Ok(-38), "{}", log.text());
        assert!(ends.is_empty(), "{}", log.text());
    }

    /// The reason and the log line of a fatal on CPU 1, as `js/core/cpu.ts` and
    /// `js/core/kernel.ts` make them.
    fn assert_fatal_on_cpu_1(r: &Run, why: &str) {
        let reason = format!("CPU 1: {why}");
        assert_eq!(
            (r.exit.code, r.exit.reason.as_str()),
            (255, reason.as_str()),
            "{r:?}"
        );
        let line = format!("[host] fatal: {reason}\n");
        assert_eq!(r.log.matches(&line).count(), 1, "{r:?}");
        assert_every_cpu_stopped(r);
    }

    #[test]
    fn a_device_import_on_cpu_1_ends_the_machine_255() {
        let poll =
            "(drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))";
        let r = run_smp(2, &format!("{START_1} (call $idle0)"), poll);
        let why =
            "the kernel called wasi_snapshot_preview1.poll_oneoff, which only CPU 0's host serves";
        assert_fatal_on_cpu_1(&r, why);
    }

    #[test]
    fn a_secondary_without_kw_secondary_entry_ends_the_machine_255() {
        let k = smp_kernel(&format!("{START_1} (call $idle0)"), "")
            .replace(r#"(export "kw_secondary_entry")"#, "");
        let r = run_wasm(&wat(&k), |o| o.cpus = 2);
        assert_fatal_on_cpu_1(&r, "this kernel has no kw_secondary_entry export");
    }

    #[test]
    fn cpu_start_before_the_init_flag_is_2_ends_the_machine_255() {
        let k = smp_kernel(&format!("{START_1} (call $idle0)"), "").replace(INIT_FLAG_2, "");
        let r = run_wasm(&wat(&k), |o| o.cpus = 2);
        let why = "the data-segment flag at 2048 is not 2: a new instance would initialise the memory again";
        assert_fatal_on_cpu_1(&r, why);
    }

    #[test]
    fn a_kernel_without_smp_imports_runs_on_one_with_nodes_line() {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &wat(&tiny("", "(call $exit (i32.const 0))")));
        opts.cpus = 4;
        let log = Sink::default();
        let (out, l) = (Box::new(io::sink()), Box::new(log.clone()));
        let m = crate::api::Machine::start_in(opts.clone(), lookup(&opts), Control::new(), out, l)
            .unwrap();
        assert_eq!(m.cpus(), 1);
        assert_eq!(m.wait().code, 0);
        assert_eq!(
            log.text(),
            "[host] this kernel is not SMP: 4 CPUs asked, it runs on one\n"
        );
    }

    fn uleb(mut n: usize) -> Vec<u8> {
        let mut o = Vec::new();
        loop {
            let b = (n & 0x7f) as u8;
            n >>= 7;
            if n == 0 {
                o.push(b);
                return o;
            }
            o.push(b | 0x80);
        }
    }

    fn custom(name: &str, payload: &[u8]) -> Vec<u8> {
        let mut body = uleb(name.len());
        body.extend_from_slice(name.as_bytes());
        body.extend_from_slice(payload);
        let mut s = vec![0];
        s.extend(uleb(body.len()));
        s.extend(body);
        s
    }

    /// `kpatch/fixtures/boot-up.wat` as a bundle: an initramfs section and the patch to the SMP kernel.
    fn tiny_bundle(patch: &[u8]) -> Vec<u8> {
        [
            wat(include_str!("kpatch/fixtures/boot-up.wat")),
            custom("unkernel.initrd", b"x"),
            custom(crate::kpatch::SMP_PATCH_SECTION, patch),
        ]
        .concat()
    }

    const SMP_LINE: &str = "[host] SMP kernel from the bundle's patch (";

    fn run_bundle(bundle: &[u8], cpus: u32) -> Run {
        run_wasm(bundle, |o| {
            o.cpus = cpus;
            o.initrd = Initrd::Bundled;
        })
    }

    #[test]
    fn cpus_2_with_a_bundle_that_carries_the_patch_boots_its_smp_kernel() {
        let bundle = tiny_bundle(include_bytes!("kpatch/fixtures/boot-up-smp.kwpatch"));
        let r = run_bundle(&bundle, 2);
        assert_eq!((r.exit.code, r.out.as_str()), (0, "smp 2\n"), "{r:?}");
        assert_eq!(r.log.matches(SMP_LINE).count(), 1, "{r:?}");
        assert!(r.log.contains(" ms)\n"), "{r:?}");
        assert!(!r.log.contains("not SMP"), "{r:?}");
        let dir = TempDir::new();
        let opts = {
            let mut o = kernel_options(&dir, &bundle);
            o.cpus = 2;
            o.initrd = Initrd::Bundled;
            o
        };
        let m = crate::api::Machine::start_in(
            opts.clone(),
            lookup(&opts),
            Control::new(),
            Box::new(io::sink()),
            Box::new(io::sink()),
        )
        .unwrap();
        assert_eq!(m.cpus(), 2);
        assert_eq!(m.wait().code, 0);
    }

    #[test]
    fn cpus_1_with_the_same_bundle_boots_the_up_kernel() {
        let bundle = tiny_bundle(include_bytes!("kpatch/fixtures/boot-up-smp.kwpatch"));
        let r = run_bundle(&bundle, 1);
        assert_eq!(
            (r.exit.code, r.out.as_str(), r.log.as_str()),
            (0, "up\n", ""),
            "{r:?}"
        );
    }

    /// The lane asks for the SMP kernel on one CPU only of a file that imports its probe.
    #[test]
    fn the_lane_on_a_bundle_without_the_probe_keeps_the_up_kernel() {
        let bundle = tiny_bundle(include_bytes!("kpatch/fixtures/boot-up-smp.kwpatch"));
        // A host with no backend says so first.
        let off = Lane::no_backend().unwrap_or(Off::NoLaneKernel);
        let r = run_wasm(&bundle, |o| {
            o.initrd = Initrd::Bundled;
            o.cpu_engine = CpuEngine::Auto;
        });
        assert_eq!((r.exit.code, r.out.as_str()), (0, "up\n"), "{r:?}");
        assert_eq!(r.log, format!("{}\n", lane_off_line(&off)), "{r:?}");
        let r = run_wasm(&bundle, |o| {
            o.initrd = Initrd::Bundled;
            o.cpu_engine = CpuEngine::Native;
        });
        assert_eq!(
            (r.exit.code, &r.exit.reason),
            (1, &lane_refused(&off)),
            "{r:?}"
        );
        assert!(!r.log.contains(SMP_LINE), "{r:?}");
    }

    /// A KWP1 patch that carries the whole target in its extra bytes: one control, no differences.
    fn whole_patch(base: &[u8], target: &[u8]) -> Vec<u8> {
        let mut p = b"KWP1\0".to_vec();
        p.extend(uleb(base.len()));
        p.extend(uleb(target.len()));
        p.extend(sha2::Sha256::digest(base));
        p.extend(sha2::Sha256::digest(target));
        p.extend([uleb(1), uleb(0), uleb(target.len()), uleb(0)].concat());
        p.extend_from_slice(target);
        p
    }

    /// `tiny_bundle` with the lane's probe imported by both kernels, as set R's bundle.
    fn probe_bundle() -> Vec<u8> {
        let at = r#"(import "unkernel" "wasm_switch_to""#;
        let probe = |w: &str| wat(&w.replacen(at, &format!("{PROBE}\n  {at}"), 1));
        let up = probe(include_str!("kpatch/fixtures/boot-up.wat"));
        let smp = probe(include_str!("kpatch/fixtures/boot-smp.wat"));
        let patch = whole_patch(&up, &smp);
        [
            up,
            custom("unkernel.initrd", b"x"),
            custom(crate::kpatch::SMP_PATCH_SECTION, &patch),
        ]
        .concat()
    }

    /// A host with no lane backend refuses the lane before a kernel is picked, so `auto` keeps the
    /// UP kernel of a bundle that imports the probe; an arm64 Mac derives the SMP one for the lane.
    #[test]
    fn a_host_without_a_lane_backend_keeps_the_up_kernel() {
        let bundle = probe_bundle();
        let run = |engine| {
            run_wasm(&bundle, |o| {
                o.initrd = Initrd::Bundled;
                o.cpu_engine = engine;
            })
        };
        let r = run(CpuEngine::Auto);
        let Some(off) = Lane::no_backend() else {
            assert_eq!((r.exit.code, r.out.as_str()), (0, "smp 1\n"), "{r:?}");
            assert_eq!(r.log.matches(SMP_LINE).count(), 1, "{r:?}");
            return;
        };
        assert_eq!((r.exit.code, r.out.as_str()), (0, "up\n"), "{r:?}");
        assert_eq!(r.log, format!("{}\n", lane_off_line(&off)), "{r:?}");
        let r = run(CpuEngine::Native);
        assert_eq!(
            (r.exit.code, &r.exit.reason),
            (1, &lane_refused(&off)),
            "{r:?}"
        );
        assert!(!r.log.contains(SMP_LINE), "{r:?}");
    }

    #[test]
    fn a_bundle_whose_patch_does_not_match_ends_the_boot_with_nodes_text() {
        let mut patch = include_bytes!("kpatch/fixtures/boot-up-smp.kwpatch").to_vec();
        patch.truncate(patch.len() / 2);
        let r = run_bundle(&tiny_bundle(&patch), 2);
        assert_eq!(r.exit.code, 1, "{r:?}");
        assert!(
            r.exit
                .reason
                .starts_with("Deriving the SMP kernel from the bundle failed: kernel patch: "),
            "{r:?}"
        );
        assert_eq!(r.out, "");
    }

    #[test]
    fn a_kernel_without_the_patch_and_cpus_2_runs_on_one_with_nodes_line() {
        let up = wat(include_str!("kpatch/fixtures/boot-up.wat"));
        let r = run_wasm(&up, |o| o.cpus = 2);
        assert_eq!((r.exit.code, r.out.as_str()), (0, "up\n"), "{r:?}");
        assert_eq!(
            r.log,
            "[host] this kernel is not SMP: 2 CPUs asked, it runs on one\n"
        );
    }

    #[test]
    fn cpus_2_with_the_release_bundle_derives_nodes_kernel() {
        let (Some(bundle), Some(smp)) = (
            std::env::var_os("UNKERNEL_TEST_SMP_BUNDLE"),
            std::env::var_os("UNKERNEL_TEST_SMP_KERNEL"),
        ) else {
            eprintln!("skipped: set UNKERNEL_TEST_SMP_BUNDLE and UNKERNEL_TEST_SMP_KERNEL");
            return;
        };
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(bundle.into()),
            cpus: 2,
            cache_dir: Some(dir.cache()),
            ..Options::default()
        };
        // Typed at the console: wait for the CPUs that the kernel brings up at its first idle.
        let line = "i=0; while [ $(nproc) -lt 2 ] && [ $i -lt 1000 ]; do usleep 10000; i=$((i+1)); done; echo n-$(nproc)\n";
        let r = in_the_shell_for(&opts, line, "n-2", Duration::from_secs(300));
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert_eq!(r.log.matches(SMP_LINE).count(), 1, "{}", r.log);
        assert!(r.out.contains("n-2"), "{}", r.out);
        use sha2::Digest;
        let sha: String = sha2::Sha256::digest(fs::read(smp).unwrap())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let cached = fs::read_dir(dir.cache())
            .unwrap()
            .filter_map(Result::ok)
            .any(|e| e.file_name().to_string_lossy().starts_with(&sha));
        assert!(cached, "no cache entry for {sha}");
    }

    /// Prints `wasm_cpu_count` and exits 0.
    const PRINT_COUNT: &str = r#"
        (call $num (i32.const 600) (i64.extend_i32_u (call $count)))
        (call $print (i32.const 512) (i32.const 261) (i32.const 1))
        (call $exit (i32.const 0))"#;

    #[test]
    fn more_than_16_cpus_count_16_with_nodes_line() {
        let r = run_smp(17, PRINT_COUNT, "");
        assert_eq!((r.exit.code, r.out.as_str()), (0, "16\n"), "{r:?}");
        assert_eq!(
            r.log,
            "[host] 17 CPUs asked: the SMP kernel runs on at most 16\n"
        );
        let r = run_smp(4, PRINT_COUNT, "");
        assert_eq!((r.out.as_str(), r.log.as_str()), ("4\n", ""), "{r:?}");
    }

    #[test]
    fn cpus_0_is_taken_as_1() {
        let r = run_smp(0, PRINT_COUNT, "");
        assert_eq!(
            (r.exit.code, r.out.as_str(), r.log.as_str()),
            (0, "1\n", ""),
            "{r:?}"
        );
        let up = run_wasm(&wat(&tiny("", "(call $exit (i32.const 0))")), |o| {
            o.cpus = 0
        });
        assert_eq!((up.exit.code, up.log.as_str()), (0, ""), "{up:?}");
    }

    #[test]
    fn a_kernel_without_kw_prof_words_starts_its_cpus_with_one_line() {
        let cpu0 = format!("{START_1} (call $wait0 (i32.const {DONE})) (call $exit (i32.const 0))");
        let cpu1 = format!("(call $raise0 (i32.const {DONE}))");
        // CPU 1 then yields until the end, which cannot wake a word it does not know.
        let k = smp_kernel(&cpu0, &cpu1).replace(
            "(memory.atomic.wait32 (i32.const 1088) (i32.const 0) (i64.const -1))",
            "(i32.const 0)",
        );
        let line =
            "[host] this kernel's kw_prof has no interrupt words: the end may wait for CPU 1\n";
        for k in [
            k.replace(r#"(export "kw_prof")"#, ""),
            k.replace("(i32.store (i32.const 3072) (i32.const 2))", ""),
        ] {
            let r = run_wasm(&wat(&k), |o| o.cpus = 2);
            assert_eq!((r.exit.code, r.log.as_str()), (0, line), "{r:?}");
        }
    }

    #[test]
    fn a_trap_on_cpu_1_exits_254_with_the_cpu_in_the_reason() {
        let r = run_smp(2, &format!("{START_1} (call $idle0)"), "unreachable");
        assert_eq!(r.exit.code, 254, "{r:?}");
        assert!(r.exit.reason.starts_with("CPU 1: "), "{r:?}");
        assert!(r.exit.reason.contains("unreachable"), "{r:?}");
        let line = format!("[host] wasm trap: {}\n", r.exit.reason);
        assert_eq!(r.log.matches(&line).count(), 1, "{r:?}");
        assert_every_cpu_stopped(&r);
    }

    #[test]
    fn both_cpus_write_to_the_one_console() {
        let cpu0 = format!(
            r#"{START_1}
            (call $print (i32.const 512) (i32.const 262) (i32.const 16))
            (call $wait0 (i32.const {DONE}))
            (call $exit (i32.const 0))"#
        );
        let cpu1 = format!(
            "(call $print (i32.const 544) (i32.const 278) (i32.const 16)) (call $raise0 (i32.const {DONE}))"
        );
        let r = run_smp(2, &cpu0, &cpu1);
        assert_eq!(r.exit.code, 0, "{r:?}");
        let mut lines: Vec<&str> = r.out.lines().collect();
        lines.sort();
        assert_eq!(lines, ["line from cpu 0", "line from cpu 1"], "{r:?}");
    }

    #[test]
    fn cpu_1_counts_reach_the_stats() {
        let cpu0 = format!("{START_1} (call $wait0 (i32.const {DONE})) (call $exit (i32.const 0))");
        // The entry (task id 10) starts id 11 on a fresh stack, whose ret_from_fork switches back.
        let cpu1 = format!(
            r#"(drop (call $switch (i64.const 10) (i64.const 11) (i32.const 1) (i32.const 0)))
               (call $raise0 (i32.const {DONE}))"#
        );
        let (mut b, log, _dir) = boot_smp(&wat(&smp_kernel(&cpu0, &cpu1)), 2);
        let exit = b.cpu.run();
        assert_eq!(exit.code, 0, "{exit:?} {}", log.text());
        let ends = b.smp.as_ref().unwrap().end();
        assert_eq!(ends.len(), 1, "{}", log.text());
        assert_eq!((ends[0].cpu, ends[0].counts.switches), (1, 2));
        assert!(!log.text().contains("did not stop"), "{}", log.text());
    }

    #[test]
    fn an_ipi_from_cpu_1_ends_cpu_0s_idle_wait() {
        // CPU 0 idles in one poll_oneoff of 10 s; CPU 1 raises DONE 100 ms after its start.
        let cpu0 = format!(
            r#"{START_1}
            (i32.store (i32.const 16) (i32.const 1))
            (i64.store (i32.const 24) (i64.const 10000000000))
            (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
            (if (i32.and (i32.atomic.load (i32.const 1024)) (i32.const {DONE}))
              (then (call $exit (i32.const 0))))
            (call $exit (i32.const 5))"#
        );
        let cpu1 = format!(
            r#"(drop (memory.atomic.wait32 (i32.const 1344) (i32.const 0) (i64.const 100000000)))
               (call $raise0 (i32.const {DONE}))"#
        );
        let t = Instant::now();
        let r = run_smp(2, &cpu0, &cpu1);
        let took = t.elapsed();
        assert_eq!((r.exit.code, r.log.as_str()), (0, ""), "{r:?}");
        assert!(took < Duration::from_secs(5), "{took:?}");
    }

    /// CPU 0 spins with no stop point for the stop bit (5 s at most, then "no stop bit"), then
    /// yields: only the stop bit gets it to a stop point.
    fn spin_for_the_stop_bit() -> String {
        let stop = smp::IPI_STOP;
        format!(
            r#"(if (i32.eqz (call $spin0 (i32.const {stop})))
              (then (call $print (i32.const 512) (i32.const 294) (i32.const 12))))
            (drop (call $yield))
            (call $exit (i32.const 3))"#
        )
    }

    #[test]
    fn a_secondary_exit_raises_the_stop_bit_on_cpu_0_and_ends_the_machine() {
        let cpu0 = format!("{START_1} {}", spin_for_the_stop_bit());
        let r = run_smp(2, &cpu0, "(call $exit (i32.const 7))");
        let got = (r.exit.code, r.exit.reason.as_str(), r.out.as_str());
        assert_eq!((got, r.log.as_str()), ((7, "halt", ""), ""), "{r:?}");
    }

    #[test]
    fn a_secondary_idle_without_a_timeout_ends_at_the_machine_end() {
        let cpu0 = format!("{START_1} (call $wait0 (i32.const {DONE})) (call $exit (i32.const 0))");
        // CPU 1 waits on its word with no timeout, then reads its clock, as an idle CPU does.
        let cpu1 = format!(
            r#"(call $raise0 (i32.const {DONE}))
               (loop $idle
                 (drop (memory.atomic.wait32 (i32.const 1088) (i32.const 0) (i64.const -1)))
                 (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 1608)))
                 (br $idle))"#
        );
        let (mut b, log, _dir) = boot_smp(&wat(&smp_kernel(&cpu0, &cpu1)), 2);
        let exit = b.cpu.run();
        assert_eq!(exit.code, 0, "{exit:?} {}", log.text());
        let t = Instant::now();
        let ends = b.smp.as_ref().unwrap().end();
        let cpus: Vec<u32> = ends.iter().map(|e| e.cpu).collect();
        assert_eq!((cpus, log.text()), (vec![1], String::new()));
        assert!(t.elapsed() < Duration::from_secs(1), "{:?}", t.elapsed());
    }

    #[test]
    fn a_secondary_idle_with_no_timer_ends_at_the_machine_end() {
        let cpu0 = format!("{START_1} (call $wait0 (i32.const {DONE})) (call $exit (i32.const 0))");
        // The kernel's idle with no timer armed: it waits while its word is 0 and reads its
        // clock only to take what is pending there, so a notify alone leaves it waiting.
        let cpu1 = format!(
            r#"(call $raise0 (i32.const {DONE}))
               (loop $idle
                 (if (i32.eqz (i32.atomic.load (i32.const 1088)))
                   (then (drop (memory.atomic.wait32 (i32.const 1088) (i32.const 0) (i64.const -1))))
                   (else
                     (drop (i32.atomic.rmw.xchg (i32.const 1088) (i32.const 0)))
                     (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 1608)))))
                 (br $idle))"#
        );
        let (mut b, log, _dir) = boot_smp(&wat(&smp_kernel(&cpu0, &cpu1)), 2);
        let exit = b.cpu.run();
        assert_eq!(exit.code, 0, "{exit:?} {}", log.text());
        let ends = b.smp.as_ref().unwrap().end();
        let cpus: Vec<u32> = ends.iter().map(|e| e.cpu).collect();
        assert_eq!((cpus, log.text()), (vec![1], String::new()));
    }

    #[test]
    fn a_stop_ends_a_secondary_spinning_on_the_clock() {
        // CPU 0 spins once CPU 1 runs, so the stop reaches CPU 1's clock alone; CPU 1's end
        // then raises the stop bit on CPU 0.
        let cpu0 = format!(
            r#"{START_1}
            (call $wait0 (i32.const {DONE}))
            (call $print (i32.const 512) (i32.const 262) (i32.const 16))
            {}"#,
            spin_for_the_stop_bit()
        );
        let cpu1 = format!("(call $raise0 (i32.const {DONE})) {CLOCK_LOOP}");
        let (control, out) = (Control::new(), Sink::default());
        let stopper = thread::spawn({
            let (control, out) = (control.clone(), out.clone());
            move || {
                let t = Instant::now();
                while !out.text().contains("line from cpu 0") && t.elapsed().as_secs() < 10 {
                    thread::sleep(Duration::from_millis(5));
                }
                control.stop(Exit {
                    code: 124,
                    reason: "timeout after 1s".into(),
                });
            }
        });
        let k = wat(&smp_kernel(&cpu0, &cpu1));
        let (exit, log) = run_with(&k, control, Box::new(out.clone()), |o, _| o.cpus = 2);
        stopper.join().unwrap();
        let want = (124, "line from cpu 0\n".to_string(), String::new());
        assert_eq!((exit.code, out.text(), log), want, "{exit:?}");
    }

    #[test]
    fn a_cpu_parked_outside_its_word_is_left_with_one_line() {
        // As a kernel without the D7 fix parks the others after a panic: a wait on a private
        // address that no notify reaches.
        let cpu0 =
            format!("{START_1} (call $wait0 (i32.const {DONE})) (call $exit (i32.const 253))");
        let cpu1 = format!(
            r#"(call $raise0 (i32.const {DONE}))
               (loop $park
                 (drop (memory.atomic.wait32 (i32.const 1344) (i32.const 0) (i64.const -1)))
                 (br $park))"#
        );
        let r = run_smp(2, &cpu0, &cpu1);
        assert_eq!(r.exit.code, 253, "{r:?}");
        let line = "[host] CPU 1 did not stop within 2 s; left running\n";
        assert_eq!(r.log, format!("[host] kernel panic: \n{line}"), "{r:?}");
    }

    #[test]
    fn a_machine_counts_the_cpus_it_left_running() {
        let cpu0 =
            format!("{START_1} (call $wait0 (i32.const {DONE})) (call $exit (i32.const 253))");
        let parked = r#"(loop $park
                 (drop (memory.atomic.wait32 (i32.const 1344) (i32.const 0) (i64.const -1)))
                 (br $park))"#;
        let ends = |cpu1: &str| {
            let dir = TempDir::new();
            let opts = Options {
                cpus: 2,
                ..kernel_options(&dir, &wat(&smp_kernel(&cpu0, cpu1)))
            };
            let (o, g) = (Box::new(io::sink()), Box::new(io::sink()));
            let m =
                crate::api::Machine::start_in(opts.clone(), lookup(&opts), Control::new(), o, g);
            let m = m.expect("the machine starts");
            assert_eq!(
                m.wait_timeout(Duration::from_secs(30)).map(|e| e.code),
                Some(253)
            );
            m.cpus_left_running()
        };
        assert_eq!(
            ends(&format!("(call $raise0 (i32.const {DONE})) {parked}")),
            1
        );
        assert_eq!(ends(&format!("(call $raise0 (i32.const {DONE}))")), 0);
    }

    #[test]
    fn a_secondarys_jit_lines_name_its_cpu() {
        let cpu0 = format!("{START_1} (call $wait0 (i32.const {DONE})) (call $exit (i32.const 0))");
        let cpu1 = format!(
            r#"(drop (call $compile (i64.const 0) (i64.const 0) (i32.const 3) (i32.const 0)))
               (call $raise0 (i32.const {DONE}))"#
        );
        let r = run_smp(2, &cpu0, &cpu1);
        let line = "CPU 1: [host] jit: compile into slot 3 failed: bad module length 0\n";
        assert_eq!((r.exit.code, r.log.as_str()), (0, line), "{r:?}");
    }

    #[test]
    fn a_kernel_without_a_bundle_needs_an_initrd() {
        let r = run_wasm(&wat(&tiny("", "(call $exit (i32.const 0))")), |o| {
            o.initrd = Initrd::Bundled
        });
        assert_eq!(r.exit.code, 1);
        assert!(r.exit.reason.contains("no bundled initramfs"), "{r:?}");
    }

    #[test]
    fn the_initrd_is_the_bundle_a_file_or_none() {
        // Writes the first 64 bytes of /initrd to fd 1, or "none" when there is none.
        let reader = tiny(
            &format!(
                r#"(import "wasi_snapshot_preview1" "path_open"
                     (func $open (param i32 i32 i32 i32 i32 i64 i64 i32 i32) (result i32)))
                   (import "wasi_snapshot_preview1" "fd_read" (func $read (param i32 i32 i32 i32) (result i32)))
                   {WRITE}
                   (data (i32.const 100) "initrd")
                   (data (i32.const 120) "none")"#
            ),
            r#"(if (call $open (i32.const 3) (i32.const 0) (i32.const 100) (i32.const 6) (i32.const 0)
                              (i64.const 0) (i64.const 0) (i32.const 0) (i32.const 200))
                 (then (i32.store (i32.const 0) (i32.const 120)) (i32.store (i32.const 4) (i32.const 4)))
                 (else
                   (i32.store (i32.const 8) (i32.const 300)) (i32.store (i32.const 12) (i32.const 64))
                   (drop (call $read (i32.load (i32.const 200)) (i32.const 8) (i32.const 1) (i32.const 16)))
                   (i32.store (i32.const 0) (i32.const 300)) (i32.store (i32.const 4) (i32.load (i32.const 16)))))
               (drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 40)))
               (call $exit (i32.const 0))"#,
        );
        let plain = wat(&reader);
        let bundled = with_section(&plain, "unkernel.initrd", b"BUNDLED-CPIO");
        assert_eq!(run_wasm(&plain, |_| {}).out, "none");
        assert_eq!(run_wasm(&bundled, |_| {}).out, "none");
        let r = run_wasm(&bundled, |o| o.initrd = Initrd::Bundled);
        assert_eq!((r.exit.code, r.out.as_str()), (0, "BUNDLED-CPIO"), "{r:?}");

        let out = Sink::default();
        let (exit, _) = run_with(&bundled, Control::new(), Box::new(out.clone()), |o, d| {
            let f = d.0.join("my.cpio");
            fs::write(&f, b"FILE-CPIO").unwrap();
            o.initrd = Initrd::File(f);
        });
        assert_eq!((exit.code, out.text().as_str()), (0, "FILE-CPIO"));

        let r = run_wasm(&bundled, |o| {
            o.initrd = Initrd::File(PathBuf::from("/nonexistent/my.cpio"))
        });
        assert_eq!(r.exit.code, 1);
        assert!(r.exit.reason.contains("/nonexistent/my.cpio"), "{r:?}");
    }

    #[test]
    fn an_initrd_that_does_not_fit_is_refused_with_the_numbers() {
        let k = wat(&tiny("", "(call $exit (i32.const 0))"));
        let (exit, _) = run_with(&k, Control::new(), Box::new(io::sink()), |o, d| {
            let f = d.0.join("big.cpio");
            fs::write(&f, vec![0u8; 33 << 20]).unwrap();
            o.initrd = Initrd::File(f);
        });
        let want = "not enough memory for the 33.0 MiB initrd (have 64 MiB, need at least 67 MiB)";
        assert_eq!((exit.code, exit.reason.as_str()), (1, want));
    }

    /// A kernel that copies its argument strings ("vmlinux\0<cmdline>\0") to fd 1 and powers off.
    fn args_kernel() -> Vec<u8> {
        wat(&tiny(
            &format!(
                r#"(import "wasi_snapshot_preview1" "args_sizes_get" (func $sizes (param i32 i32) (result i32)))
               (import "wasi_snapshot_preview1" "args_get" (func $args (param i32 i32) (result i32)))
               {WRITE}"#
            ),
            r#"(drop (call $sizes (i32.const 0) (i32.const 4)))
           (drop (call $args (i32.const 16) (i32.const 256)))
           (i32.store (i32.const 8) (i32.const 256))
           (i32.store (i32.const 12) (i32.load (i32.const 4)))
           (drop (call $write (i32.const 1) (i32.const 8) (i32.const 1) (i32.const 40)))
           (call $exit (i32.const 0))"#,
        ))
    }

    #[test]
    fn kw_aslr_comes_after_kw_user() {
        let k = args_kernel();
        let line = |wasm: &[u8], tune: &dyn Fn(&mut Options)| {
            let r = run_wasm(wasm, tune);
            assert_eq!(r.exit.code, 0, "{r:?}");
            r.out.split('\0').nth(1).unwrap_or_default().to_string()
        };
        let b = with_section(
            &with_section(&k, "unkernel.initrd", b"CPIO"),
            "unkernel.cmdline",
            b"a=1",
        );
        let bundled = |o: &mut Options| o.initrd = Initrd::Bundled;
        // kw.aslr=1 comes after kw.user, as in js/cli.ts.
        assert_eq!(
            line(&k, &|o| {
                o.append = Some("console=hvc0 rdinit=/init".into());
                o.user = Some("root".into());
                o.aslr = true;
            }),
            "console=hvc0 rdinit=/init kw.user=root kw.aslr=1"
        );
        assert_eq!(
            line(&b, &|o| {
                bundled(o);
                o.aslr = true;
            }),
            "a=1 kw.aslr=1"
        );
        assert_eq!(line(&b, &|o| o.aslr = false), "console=hvc0 rdinit=/init");
    }

    #[test]
    fn swap_goes_between_kw_user_and_kw_aslr() {
        let k = args_kernel();
        let line = |wasm: &[u8], tune: &dyn Fn(&mut Options)| {
            let r = run_wasm(wasm, tune);
            assert_eq!(r.exit.code, 0, "{r:?}");
            r.out.split('\0').nth(1).unwrap_or_default().to_string()
        };
        assert_eq!(
            line(&k, &|o| o.swap = Some(Swap::Zram(None))),
            "console=hvc0 rdinit=/init kw.zram=50%"
        );
        let b = with_section(
            &with_section(&k, "unkernel.initrd", b"CPIO"),
            "unkernel.cmdline",
            b"a=1",
        );
        assert_eq!(
            line(&b, &|o| {
                o.initrd = Initrd::Bundled;
                o.user = Some("root".into());
                o.swap = Some(Swap::Zswap(Some(64)));
                o.aslr = true;
            }),
            "a=1 kw.user=root zswap.enabled=1 kw.swapfile=64 kw.aslr=1"
        );
        assert_eq!(swap_args(Some(Swap::Zram(Some(8)))), " kw.zram=8");
        assert_eq!(
            swap_args(Some(Swap::Zswap(None))),
            " zswap.enabled=1 kw.swapfile=100%"
        );
        assert_eq!(swap_args(None), "");
        assert_eq!(swap_args(Some(Swap::Zram(Some(0)))), "");
        assert_eq!(swap_args(Some(Swap::Zswap(Some(0)))), "");
    }

    #[test]
    fn command_line_order() {
        let k = args_kernel();
        let line = |wasm: &[u8], tune: &dyn Fn(&mut Options)| {
            let r = run_wasm(wasm, tune);
            assert_eq!(r.exit.code, 0, "{r:?}");
            r.out.split('\0').nth(1).unwrap_or_default().to_string()
        };
        assert_eq!(line(&k, &|_| {}), "console=hvc0 rdinit=/init");
        // A bundle with an initramfs and the command line "a=1".
        let b = with_section(
            &with_section(&k, "unkernel.initrd", b"CPIO"),
            "unkernel.cmdline",
            b"a=1",
        );
        let bundled = |o: &mut Options| o.initrd = Initrd::Bundled;
        assert_eq!(line(&b, &bundled), "a=1");
        assert_eq!(
            line(&b, &|o| {
                bundled(o);
                o.append = Some("b=2".into());
            }),
            "b=2"
        );
        assert_eq!(
            line(&b, &|o| {
                bundled(o);
                o.user = Some("root".into());
            }),
            "a=1 kw.user=root"
        );
        // The bundle's command line goes with the bundle's initramfs only (js/cli.ts:346-347).
        assert_eq!(line(&b, &|_| {}), "console=hvc0 rdinit=/init");
        assert_eq!(
            line(&b, &|o| o.initrd = Initrd::File(PathBuf::from("/dev/null"))),
            "console=hvc0 rdinit=/init"
        );
        assert_eq!(
            line(&k, &|o| {
                o.append = Some("b=2".into());
                o.user = Some("root".into());
            }),
            "b=2 kw.user=root"
        );
        assert_eq!(
            line(&k, &|o| o.user = Some("root".into())),
            "console=hvc0 rdinit=/init kw.user=root"
        );
        // With a disk: root=/dev/wda without an initramfs, the initramfs's /init with one.
        let dir = TempDir::new();
        let img = disk_file(&dir, "d.img", vec![0; 4096]);
        let disk = |o: &mut Options| o.disks = vec![disk_arg(&img, true)];
        assert_eq!(line(&k, &disk), "console=hvc0 root=/dev/wda rw");
        assert_eq!(
            line(&k, &|o| {
                disk(o);
                o.initrd = Initrd::File(PathBuf::from("/dev/null"));
            }),
            "console=hvc0 rdinit=/init"
        );
        // A distro without an initramfs is a read-only root (js/cli.ts:410), also with disks.
        let image = distro_file(&dir, "d.erofs");
        let distro = |o: &mut Options| o.distro = Distro::file(image.clone());
        assert_eq!(line(&k, &distro), "console=hvc0 root=/dev/wda ro");
        assert_eq!(
            line(&k, &|o| {
                distro(o);
                disk(o);
            }),
            "console=hvc0 root=/dev/wda ro"
        );
        assert_eq!(
            line(&k, &|o| {
                distro(o);
                o.initrd = Initrd::File(PathBuf::from("/dev/null"));
            }),
            "console=hvc0 rdinit=/init"
        );
        assert_eq!(
            line(&b, &|o| {
                distro(o);
                bundled(o);
            }),
            "a=1"
        );
    }

    /// A 64 KiB erofs image labelled kwroot, as `name` in `dir`.
    fn distro_file(dir: &TempDir, name: &str) -> PathBuf {
        let mut bytes = head(Fs::Erofs, "kwroot");
        bytes.resize(64 << 10, 0);
        disk_file(dir, name, bytes)
    }

    /// Exits 0 when disk 0 has `size` bytes and is read-only and disk 1 has 4096, else 10 +
    /// the number of the failed step.
    fn distro_kernel(size: u64) -> Vec<u8> {
        block_kernel(&format!(
            r#"(if (call $info (i32.const 0) (i64.const 0x1800)) (then (call $exit (i32.const 11))))
               (if (i64.ne (i64.load (i32.const 0x1800)) (i64.const {size}))
                 (then (call $exit (i32.const 12))))
               (if (i32.eqz (i32.and (i32.load (i32.const 0x1808)) (i32.const 1)))
                 (then (call $exit (i32.const 13))))
               (if (call $info (i32.const 1) (i64.const 0x1800)) (then (call $exit (i32.const 14))))
               (if (i64.ne (i64.load (i32.const 0x1800)) (i64.const 4096))
                 (then (call $exit (i32.const 15))))
               (call $exit (i32.const 0))"#
        ))
    }

    /// Boots `distro_kernel(size)` on `distro` and a 4096-byte disk, with and without
    /// `--snapshot`.
    fn distro_is_disk_0(distro: Distro, size: u64) {
        let dir = TempDir::new();
        let other = disk_file(&dir, "d.img", vec![0; 4096]);
        for snapshot in [false, true] {
            let r = run_wasm(&distro_kernel(size), |o| {
                o.distro = distro.clone();
                o.disks = vec![disk_arg(&other, false)];
                o.snapshot = snapshot;
            });
            assert_eq!(r.exit.code, 0, "snapshot {snapshot}: {r:?}");
            assert!(r.log.is_empty(), "{r:?}");
        }
    }

    #[test]
    fn the_distro_is_disk_0_and_read_only() {
        let dir = TempDir::new();
        distro_is_disk_0(Distro::file(distro_file(&dir, "d.erofs")), 65536);
    }

    #[test]
    fn a_distro_url_is_disk_0() {
        let mut bytes = head(Fs::Erofs, "kwroot");
        bytes.resize(1 << 20, 0);
        let s = Server::new(bytes, &[]);
        distro_is_disk_0(Distro::Url(s.url()), 1 << 20);
        // The probe of each run alone: no distro header, and the kernel reads nothing.
        assert_eq!(s.ranges(), [(0, 256 << 10), (0, 256 << 10)]);
    }

    #[test]
    fn a_missing_distro_file_exits_1() {
        let r = run_wasm(&wat(&tiny("", "(call $exit (i32.const 0))")), |o| {
            o.distro = Distro::file(PathBuf::from("/nonexistent/d.erofs"))
        });
        assert_eq!(r.exit.code, 1, "{r:?}");
        assert_eq!(r.exit.reason, "--distro: no file /nonexistent/d.erofs");
    }

    #[test]
    fn a_distro_that_cannot_be_used_ends_the_boot_before_any_disk_is_made() {
        // Framed as wasm but not compilable, with a data disk template.
        let k = with_template(b"\0asm\x01\0\0\0\x01\x01\xff");
        let dir = TempDir::new();
        let junk = disk_file(&dir, "junk.img", vec![0; 64 << 10]);
        let checkout = dir.0.join("checkout");
        fs::create_dir_all(checkout.join("kernel")).unwrap();
        fs::write(checkout.join("kernel/build.sh"), "").unwrap();
        let name = || Distro::Name("alpine".into());
        let zeros = Server::new(vec![0; 64 << 10], &[]);
        let rows = [
            (
                Distro::file(junk.clone()),
                &dir.0,
                "is neither an erofs nor an ext4 image",
            ),
            (
                name(),
                &dir.0,
                "--distro alpine: cannot read http://127.0.0.1:1/distros.json: ",
            ),
            (
                name(),
                &checkout,
                "build it with kernel/build.sh distro alpine",
            ),
            (
                Distro::Url("http://127.0.0.1:1/d.erofs".into()),
                &dir.0,
                "cannot open the distro http://127.0.0.1:1/d.erofs: ",
            ),
            (
                Distro::Url(zeros.url()),
                &dir.0,
                "is neither an erofs nor an ext4 image",
            ),
        ];
        let f = dir.0.join("d.img");
        for (distro, cwd, want) in rows {
            let r = run_wasm(&k, |o| {
                o.distro = distro.clone();
                o.cwd = cwd.clone();
                o.data = Some(data_arg(&f));
            });
            assert_eq!(r.exit.code, 1, "{distro:?}: {r:?}");
            assert!(r.exit.reason.contains(want), "{distro:?}: {r:?}");
            assert!(!r.exit.reason.contains('\n'), "{r:?}");
            // The release's line is the one line a NAME outside a checkout logs.
            let release = r.log.lines().all(|l| l.starts_with("[host] release url-"));
            assert!(!f.exists() && release, "{distro:?}: {r:?}");
        }
    }

    /// Makes `dir` a source checkout.
    fn checkout(dir: &Path) {
        fs::create_dir_all(dir.join("kernel")).unwrap();
        fs::write(dir.join("kernel/build.sh"), "").unwrap();
    }

    #[test]
    fn the_distro_messages_say_whether_the_name_was_the_default() {
        // js/cli.ts:427 and 432: the --distro none hint only for the default.
        let k = wat(&tiny("", "(call $exit (i32.const 0))"));
        let dir = TempDir::new();
        checkout(&dir.0);
        let tail = "no image vendor/build/distro/alpine.erofs: build it with kernel/build.sh distro alpine, or pass an image file or URL; --distro FILE boots an image file";
        for (default, want) in [
            (
                true,
                format!(
                    "the default distro, alpine: {tail}, --distro none the base shell without a distro"
                ),
            ),
            (false, format!("--distro alpine: {tail}")),
        ] {
            let r = run_wasm(&k, |o| {
                o.distro = Distro::Name("alpine".into());
                o.distro_is_default = default;
                o.cwd = dir.0.clone();
            });
            assert_eq!((r.exit.code, r.exit.reason.as_str()), (1, want.as_str()));
            assert!(r.log.is_empty(), "{r:?}");
        }
    }

    #[test]
    fn the_default_kernel_of_a_checkout_is_its_bundle() {
        let dir = TempDir::new();
        checkout(&dir.0);
        let boot = |cwd: &Path| {
            run_wasm(b"", |o| {
                o.kernel = None;
                o.cwd = cwd.to_path_buf();
                o.stats = true;
            })
        };
        let r = boot(&dir.0);
        let want = "cannot load the kernel vendor/build/bundle/unkernel.wasm: No such file or directory (os error 2) (build it with kernel/build.sh base, or pass --kernel)";
        assert_eq!((r.exit.code, r.exit.reason.as_str()), (1, want));
        assert!(r.log.is_empty(), "{r:?}");
        let bundle = dir.0.join(images::CHECKOUT_KERNEL);
        fs::create_dir_all(bundle.parent().unwrap()).unwrap();
        fs::write(&bundle, wat(&tiny("", "(call $exit (i32.const 0))"))).unwrap();
        let r = boot(&dir.0);
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert!(
            r.log.starts_with("[host] unkernel.wasm (32-bit memory), "),
            "{r:?}"
        );
        // Outside a checkout: the release's, which nobody serves here.
        let r = boot(&dir.0.join("vendor"));
        assert_eq!(r.exit.code, 1, "{r:?}");
        let want = "the default kernel: cannot read http://127.0.0.1:1/page.json: ";
        assert!(r.exit.reason.starts_with(want), "{r:?}");
    }

    #[test]
    fn the_default_kernel_and_distro_come_from_one_release() {
        let mut image = head(Fs::Erofs, "kwroot");
        image.resize(64 << 10, 0);
        let k = distro_kernel(64 << 10);
        let s = Server::files(release::tests::release_folder("v1", &k, &image), &[]);
        let dir = TempDir::new();
        let other = disk_file(&dir, "d.img", vec![0; 4096]);
        let opts = Options {
            kernel: None,
            distro: Distro::Name("alpine".into()),
            distro_is_default: true,
            disks: vec![disk_arg(&other, false)],
            ..options(PathBuf::new(), &dir.cache())
        };
        let l = Lookup {
            release_url: Some(format!("{}/", s.origin())),
            ..lookup(&opts)
        };
        let boot = || {
            let log = Sink::default();
            let out = Box::new(io::sink());
            let exit = run_in(&opts, &l, Control::new(), out, Box::new(log.clone()));
            (exit, log.text())
        };
        let (exit, log) = boot();
        assert_eq!(exit.code, 0, "{exit:?}: {log}");
        let tag = dir
            .cache()
            .join("release")
            .join(release::url_tag(&s.origin()));
        let lines: Vec<&str> = log.lines().collect();
        assert_eq!(lines.len(), 3, "{log}");
        assert!(lines[0].starts_with("[host] release url-"), "{log}");
        for (line, file) in lines[1..].iter().zip(["unkernel-up.wasm", "alpine.erofs"]) {
            let to = format!(" to {}", tag.join(file).display());
            assert!(
                line.starts_with("[host] downloaded ") && line.ends_with(&to),
                "{log}"
            );
        }
        assert_eq!(s.log().len(), 4, "{:?}", s.log());
        // The next run reads the URL release's indexes again and takes both files from the cache.
        let (exit, log) = boot();
        assert_eq!(exit.code, 0, "{exit:?}: {log}");
        assert_eq!(log.lines().count(), 1, "{log}");
        let asked = release::tests::paths(&s);
        assert_eq!(asked[4..], ["/page.json", "/distros.json"], "{asked:?}");
    }

    #[test]
    fn a_distro_name_is_the_checkout_image() {
        let k = block_kernel(
            r#"(if (call $info (i32.const 0) (i64.const 0x1800)) (then (call $exit (i32.const 11))))
               (call $exit (i32.wrap_i64 (i64.shr_u (i64.load (i32.const 0x1800)) (i64.const 12))))"#,
        );
        let dir = TempDir::new();
        fs::create_dir_all(dir.0.join("kernel")).unwrap();
        fs::write(dir.0.join("kernel/build.sh"), "").unwrap();
        let images = dir.0.join("vendor/build/distro");
        fs::create_dir_all(&images).unwrap();
        for (file, fs, label, blocks) in [
            ("alpine.erofs", Fs::Erofs, "kwroot", 3),
            ("alpine.ext4", Fs::Ext4, "data", 5),
        ] {
            let mut bytes = head(fs, label);
            bytes.resize(blocks << 12, 0);
            fs::write(images.join(file), bytes).unwrap();
        }
        let run = |k: &[u8]| {
            run_wasm(k, |o| {
                o.distro = Distro::Name("alpine".into());
                o.cwd = dir.0.clone();
            })
        };
        // This kernel has no erofs driver: the ext4 (5 blocks of 4 KiB) comes first.
        let r = run(&k);
        assert_eq!(r.exit.code, 5, "{r:?}");
        let warning = "[host] distro: vendor/build/distro/alpine.ext4 is labelled \"data\", not \"kwroot\": the base initramfs will not find it\n";
        assert_eq!(r.log, warning);
        // With the driver's message in the kernel file: the erofs (3 blocks).
        let r = run(&with_section(
            &k,
            "x",
            b"cannot find valid erofs superblock",
        ));
        assert_eq!((r.exit.code, r.log.as_str()), (3, ""), "{r:?}");
    }

    #[test]
    fn a_missing_initrd_fails_before_a_data_disk_is_made() {
        let k = with_template(&wat(&tiny("", "(call $exit (i32.const 0))")));
        let dir = TempDir::new();
        let f = dir.0.join("d.img");
        let r = run_wasm(&k, |o| {
            o.initrd = Initrd::File(PathBuf::from("/nonexistent/my.cpio"));
            o.data = Some(data_arg(&f));
        });
        assert_eq!(r.exit.code, 1, "{r:?}");
        assert!(
            r.exit
                .reason
                .starts_with("cannot load the initrd /nonexistent/my.cpio: "),
            "{r:?}"
        );
        assert!(!f.exists() && r.log.is_empty(), "{r:?}");
    }

    #[test]
    fn more_disks_than_the_kernel_takes_are_refused_before_any_is_made() {
        let k = with_template(&wat(&tiny("", "(call $exit (i32.const 0))")));
        let dir = TempDir::new();
        let img = disk_file(&dir, "d.img", vec![0; 4096]);
        let image = distro_file(&dir, "d.erofs");
        let f = dir.0.join("data.img");
        let want = "--distro, --disk, --data: 17 disks, but the kernel takes at most 16";
        for (distro, n) in [(Distro::None, 16), (Distro::file(image.clone()), 15)] {
            let r = run_wasm(&k, |o| {
                o.distro = distro.clone();
                o.disks = vec![disk_arg(&img, true); n];
                o.data = Some(data_arg(&f));
            });
            assert_eq!((r.exit.code, r.exit.reason.as_str()), (1, want), "{r:?}");
            assert!(!f.exists() && r.log.is_empty(), "{r:?}");
        }
        // 16 in all boot.
        let r = run_wasm(&k, |o| {
            o.distro = Distro::file(image.clone());
            o.disks = vec![disk_arg(&img, true); 14];
            o.data = Some(data_arg(&f));
        });
        assert_eq!(r.exit.code, 0, "{r:?}");
        let attached = format!("[host] data disk: {} is /dev/wdp\n", f.display());
        assert!(r.log.ends_with(&attached), "{r:?}");
    }

    /// Writes `bytes` as the image `name` in `dir`.
    fn disk_file(dir: &TempDir, name: &str, bytes: Vec<u8>) -> PathBuf {
        let p = dir.0.join(name);
        fs::write(&p, bytes).unwrap();
        p
    }

    fn disk_arg(p: &Path, read_only: bool) -> DiskArg {
        DiskArg {
            path: p.to_string_lossy().into_owned(),
            read_only,
        }
    }

    /// A tiny kernel with the three block imports and `$req`, which writes a `struct kwblk_req`
    /// at 0x2000 (one segment, none for 0 bytes; status 0x5a5a5a5a) and submits it.
    fn block_kernel(start: &str) -> Vec<u8> {
        block_kernel_with("", start)
    }

    /// `block_kernel` with more imports.
    fn block_kernel_with(imports: &str, start: &str) -> Vec<u8> {
        let block = r#"(import "unkernel" "wasm_driver_block_info" (func $info (param i32 i64) (result i32)))
               (import "unkernel" "wasm_driver_block_submit" (func $submit (param i64) (result i32)))
               (import "unkernel" "wasm_driver_block_reap" (func $reap (result i64)))
               (func $req (param $op i32) (param $sector i64) (param $bytes i64) (param $buf i64)
                 (result i32)
                 (i32.store (i32.const 0x2000) (i32.const 0))
                 (i32.store (i32.const 0x2004) (local.get $op))
                 (i64.store (i32.const 0x2008) (local.get $sector))
                 (i64.store (i32.const 0x2010) (local.get $bytes))
                 (i32.store (i32.const 0x2018) (i64.ne (local.get $bytes) (i64.const 0)))
                 (i32.store (i32.const 0x201c) (i32.const 0x5a5a5a5a))
                 (i64.store (i32.const 0x2020) (local.get $buf))
                 (i64.store (i32.const 0x2028) (local.get $bytes))
                 (call $submit (i64.const 0x2000)))"#;
        wat(&tiny(&format!("{imports} {block}"), start))
    }

    /// Reads sector 1 of disk 0 (0x5a), writes sector 2 (0xa5), FLUSHes; exits 0, or 10 + the
    /// number of the failed step. Reap has nothing: file disks answer now.
    fn rw_kernel() -> Vec<u8> {
        block_kernel(
            r#"(if (call $info (i32.const 0) (i64.const 0x1800)) (then (call $exit (i32.const 11))))
               (if (i64.ne (i64.load (i32.const 0x1800)) (i64.const 65536))
                 (then (call $exit (i32.const 12))))
               (if (call $req (i32.const 0) (i64.const 1) (i64.const 512) (i64.const 0x3000))
                 (then (call $exit (i32.const 13))))
               (if (i32.ne (i32.load8_u (i32.const 0x3000)) (i32.const 0x5a))
                 (then (call $exit (i32.const 14))))
               (memory.fill (i32.const 0x4000) (i32.const 0xa5) (i32.const 512))
               (if (call $req (i32.const 1) (i64.const 2) (i64.const 512) (i64.const 0x4000))
                 (then (call $exit (i32.const 15))))
               (if (call $req (i32.const 2) (i64.const 0) (i64.const 0) (i64.const 0))
                 (then (call $exit (i32.const 16))))
               (if (i64.ne (call $reap) (i64.const 0)) (then (call $exit (i32.const 17))))
               (call $exit (i32.const 0))"#,
        )
    }

    /// The 64 KiB image of `rw_kernel`.
    fn rw_image(dir: &TempDir) -> PathBuf {
        let mut bytes = vec![0; 64 << 10];
        bytes[512..1024].fill(0x5a);
        disk_file(dir, "d.img", bytes)
    }

    #[test]
    fn a_tiny_kernel_reads_and_writes_a_file_disk() {
        let dir = TempDir::new();
        let img = rw_image(&dir);
        let r = run_wasm(&rw_kernel(), |o| o.disks = vec![disk_arg(&img, false)]);
        assert_eq!(r.exit.code, 0, "{r:?}");
        let after = fs::read(&img).unwrap();
        assert_eq!(after[1024..1536], [0xa5; 512]);
        assert!(after[..512].iter().chain(&after[1536..]).all(|&b| b == 0));
    }

    #[test]
    fn snapshot_leaves_the_file_unchanged() {
        let k = block_kernel(
            r#"(if (call $info (i32.const 0) (i64.const 0x1800)) (then (call $exit (i32.const 11))))
               (if (call $req (i32.const 0) (i64.const 1) (i64.const 512) (i64.const 0x3000))
                 (then (call $exit (i32.const 13))))
               (if (i32.ne (i32.load8_u (i32.const 0x3000)) (i32.const 0x5a))
                 (then (call $exit (i32.const 14))))
               (memory.fill (i32.const 0x4000) (i32.const 0xa5) (i32.const 512))
               (if (call $req (i32.const 1) (i64.const 2) (i64.const 512) (i64.const 0x4000))
                 (then (call $exit (i32.const 15))))
               (memory.fill (i32.const 0x3000) (i32.const 0) (i32.const 512))
               (if (call $req (i32.const 0) (i64.const 2) (i64.const 512) (i64.const 0x3000))
                 (then (call $exit (i32.const 16))))
               (if (i32.ne (i32.load8_u (i32.const 0x3000)) (i32.const 0xa5))
                 (then (call $exit (i32.const 17))))
               (call $exit (i32.const 0))"#,
        );
        let dir = TempDir::new();
        let mut bytes = vec![0; 64 << 10];
        bytes[512..1024].fill(0x5a);
        let img = disk_file(&dir, "d.img", bytes.clone());
        // A :ro disk stays read-only: its write fails (exit 15).
        for (read_only, code) in [(false, 0), (true, 15)] {
            let r = run_wasm(&k, |o| {
                o.disks = vec![disk_arg(&img, read_only)];
                o.snapshot = true;
            });
            assert_eq!(r.exit.code, code, "{read_only}: {r:?}");
            assert_eq!(fs::read(&img).unwrap(), bytes, "{read_only}");
        }
    }

    #[test]
    fn block_info_ends_after_the_last_disk() {
        let k = block_kernel(
            "(call $exit (i32.sub (i32.const 0) (call $info (i32.const 1) (i64.const 0x1800))))",
        );
        let dir = TempDir::new();
        let img = disk_file(&dir, "d.img", vec![0; 4096]);
        let r = run_wasm(&k, |o| o.disks = vec![disk_arg(&img, true)]);
        assert_eq!(r.exit.code, 19, "{r:?}");
    }

    #[test]
    fn a_disk_that_does_not_open_ends_the_boot() {
        let k = block_kernel("(call $exit (i32.const 0))");
        let missing = Path::new("/nonexistent/d.img");
        let r = run_wasm(&k, |o| o.disks = vec![disk_arg(missing, true)]);
        assert_eq!(r.exit.code, 1, "{r:?}");
        assert!(
            r.exit
                .reason
                .starts_with("cannot open the disk /nonexistent/d.img: "),
            "{r:?}"
        );
        for read_only in [true, false] {
            let s = Server::new(testhttp::img(4096), &[(0, Reply::Status(500))]);
            let r = run_wasm(&k, |o| o.disks = vec![url_arg(&s, read_only)]);
            let want = format!("cannot open the disk {}: HTTP 500", s.url());
            assert_eq!((r.exit.code, r.exit.reason.as_str()), (1, want.as_str()));
            assert_eq!(s.log().len(), 1);
        }
    }

    fn url_arg(s: &Server, read_only: bool) -> DiskArg {
        DiskArg {
            path: s.url(),
            read_only,
        }
    }

    #[test]
    fn a_url_distro_snapshots_under_its_url_alone() {
        let mut image = head(Fs::Erofs, "kwroot");
        image.resize(65536, 0);
        let s = Server::new(image, &[]);
        let done = Completions::new(Control::new());
        let (log, _) = kept_log();
        let disk = open_distro_url(&s.url(), &done, &log).unwrap();
        assert_eq!(disk.snapshot_state().unwrap().name, s.url());
    }

    const POLL: &str = r#"(import "wasi_snapshot_preview1" "poll_oneoff" (func $poll (param i32 i32 i32 i32) (result i32)))"#;
    /// Submits a READ of 4096 bytes at chunk 1 of disk 0 into 0x3000, which must wait (exit 11),
    /// and writes the subscription of a 30 s idle wait at 0.
    const PENDING_READ: &str = r#"
        (if (i32.ne (call $req (i32.const 0) (i64.const 512) (i64.const 4096) (i64.const 0x3000))
                    (i32.const 1))
          (then (call $exit (i32.const 11))))
        (i32.store (i32.const 16) (i32.const 1))
        (i64.store (i32.const 24) (i64.const 30000000000))"#;
    /// Idles until bit 3 of `wasm_host_irqs` is up, then reaps the request (else exit 12).
    const REAP_AT_BIT_3: &str = r#"
        (block $up
          (loop $idle
            (br_if $up (i32.and (i32.load (i32.const 1024)) (i32.const 8)))
            (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
            (br $idle)))
        (if (i64.ne (call $reap) (i64.const 0x2000)) (then (call $exit (i32.const 12))))"#;

    #[test]
    fn a_pending_read_raises_bit_3_and_reap_returns_it() {
        // Two chunks: chunk 1 is the only request after the open, and the server holds it.
        let image = testhttp::img(512 << 10);
        let (first, last) = (image[256 << 10], image[(256 << 10) + 4095]);
        let s = Arc::new(Server::new(image, &[(1, Reply::Hold)]));
        // The reaped request has status 0 and the bytes, and nothing else is ready.
        let k = block_kernel_with(
            POLL,
            &format!(
                r#"{PENDING_READ} {REAP_AT_BIT_3}
                   (if (i32.load (i32.const 0x201c)) (then (call $exit (i32.const 13))))
                   (if (i32.ne (i32.load8_u (i32.const 0x3000)) (i32.const {first}))
                     (then (call $exit (i32.const 14))))
                   (if (i32.ne (i32.load8_u (i32.const 0x3fff)) (i32.const {last}))
                     (then (call $exit (i32.const 15))))
                   (if (i64.ne (call $reap) (i64.const 0)) (then (call $exit (i32.const 16))))
                   (call $exit (i32.const 0))"#
            ),
        );
        let start = Instant::now();
        let release = {
            let s = s.clone();
            thread::spawn(move || {
                thread::sleep(Duration::from_millis(300));
                s.release();
            })
        };
        let r = run_wasm(&k, |o| o.disks = vec![url_arg(&s, true)]);
        let took = start.elapsed();
        release.join().unwrap();
        assert_eq!(r.exit.code, 0, "{r:?}");
        // Not before the release, and long before the 30 s of the idle wait.
        assert!(
            took >= Duration::from_millis(300) && took < Duration::from_secs(5),
            "{took:?}"
        );
        assert_eq!(s.ranges(), [(0, 256 << 10), (256 << 10, 512 << 10)]);
        assert_eq!(r.log, "", "{r:?}");
    }

    #[test]
    fn a_stop_with_a_stalled_fetch_ends_at_once() {
        // The fetch of chunk 1 never gets an answer, and its timeout is 30 s.
        let s = Server::new(testhttp::img(512 << 10), &[(1, Reply::Stall)]);
        let k = block_kernel_with(
            POLL,
            &format!(
                r#"{PENDING_READ}
                   (loop $idle
                     (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
                     (br $idle))"#
            ),
        );
        let control = Control::new();
        let (tx, rx) = std::sync::mpsc::channel();
        let (c, disk) = (control.clone(), url_arg(&s, true));
        thread::spawn(move || {
            let run = run_with(&k, c, Box::new(io::sink()), |o, _| o.disks = vec![disk]);
            let _ = tx.send(run);
        });
        s.seen(2);
        thread::sleep(Duration::from_millis(200));
        let stopped = Instant::now();
        control.stop(Exit {
            code: 124,
            reason: "timeout after 1s".into(),
        });
        let (exit, log) = rx
            .recv_timeout(Duration::from_secs(10))
            .expect("the run did not end within 10 s of the stop");
        let took = stopped.elapsed();
        assert_eq!((exit.code, exit.reason.as_str()), (124, "timeout after 1s"));
        assert!(took < Duration::from_secs(2), "{took:?}");
        assert_eq!(log, "");
    }

    #[test]
    fn a_stop_with_a_stalled_prefetch_ends_at_once() {
        // The image's distro header asks for a prefetch at the open, which never gets an
        // answer; the kernel only idles.
        let mut image = testhttp::img(2 << 20);
        let header = crate::images::tests::kwdistro(136, 2 << 20, 1 << 20, 0);
        image[..256].copy_from_slice(&header);
        let s = Server::new(image, &[(1, Reply::Stall)]);
        let k = block_kernel_with(
            POLL,
            r#"(i32.store (i32.const 16) (i32.const 1))
               (i64.store (i32.const 24) (i64.const 30000000000))
               (loop $idle
                 (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
                 (br $idle))"#,
        );
        let control = Control::new();
        let (tx, rx) = std::sync::mpsc::channel();
        let (c, disk) = (control.clone(), url_arg(&s, true));
        thread::spawn(move || {
            let run = run_with(&k, c, Box::new(io::sink()), |o, _| o.disks = vec![disk]);
            let _ = tx.send(run);
        });
        s.seen(2);
        assert_eq!(s.ranges(), [(0, 256 << 10), (256 << 10, 1 << 20)]);
        assert!(control.wait_started());
        let stopped = Instant::now();
        control.stop(Exit {
            code: 124,
            reason: "timeout after 1s".into(),
        });
        let (exit, log) = rx
            .recv_timeout(Duration::from_secs(10))
            .expect("the run did not end within 10 s of the stop");
        let took = stopped.elapsed();
        assert_eq!((exit.code, exit.reason.as_str()), (124, "timeout after 1s"));
        assert!(took < Duration::from_secs(2), "{took:?}");
        assert_eq!(log, "");
    }

    #[test]
    fn a_failed_fetch_is_eio_and_a_ro_url_is_held_to_its_size() {
        // Exits with the errno of the reaped request.
        let k = block_kernel_with(
            POLL,
            &format!(
                r#"{PENDING_READ} {REAP_AT_BIT_3}
                   (call $exit (i32.sub (i32.const 0) (i32.load (i32.const 0x201c))))"#
            ),
        );
        // Opened without a validator; the answer for chunk 1 gives a larger image. Only :ro
        // holds the image to its size then.
        for (read_only, code) in [(true, 5), (false, 0)] {
            let replies = [(0, Reply::NoEtag), (1, Reply::Resized)];
            let s = Server::new(testhttp::img(512 << 10), &replies);
            let r = run_wasm(&k, |o| o.disks = vec![url_arg(&s, read_only)]);
            assert_eq!(r.exit.code, code, "{r:?}");
            let line = format!(
                "[host] block: wda op 0 @262144+4096: {}: range 262144-524287: the image changed since it was opened (size 524800, \"img\"; opened as 524288, no validator)\n",
                s.url()
            );
            assert_eq!(r.log, if read_only { line.as_str() } else { "" });
        }
    }

    #[test]
    fn a_url_disk_is_read_only_with_ro_and_keeps_writes_in_memory_without() {
        // Writes sector 1 and reads it back. Exits with the disk's flags, minus the status of
        // a write that failed.
        let k = block_kernel(
            r#"(local $w i32)
               (if (call $info (i32.const 0) (i64.const 0x1800)) (then (call $exit (i32.const 101))))
               (if (i64.ne (i64.load (i32.const 0x1800)) (i64.const 1048576))
                 (then (call $exit (i32.const 100))))
               (memory.fill (i32.const 0x4000) (i32.const 0xa5) (i32.const 512))
               (local.set $w (call $req (i32.const 1) (i64.const 1) (i64.const 512) (i64.const 0x4000)))
               (if (local.get $w)
                 (then (call $exit (i32.sub (i32.load (i32.const 0x1808)) (local.get $w)))))
               (if (call $req (i32.const 0) (i64.const 1) (i64.const 512) (i64.const 0x3000))
                 (then (call $exit (i32.const 102))))
               (if (i32.ne (i32.load8_u (i32.const 0x3000)) (i32.const 0xa5))
                 (then (call $exit (i32.const 103))))
               (call $exit (i32.load (i32.const 0x1808)))"#,
        );
        // :ro: F_RO, and the write is refused with -EROFS (30). Without: the overlay's flags.
        for (read_only, code) in [(true, 1 + 30), (false, 14)] {
            let s = Server::new(testhttp::img(1 << 20), &[]);
            let r = run_wasm(&k, |o| o.disks = vec![url_arg(&s, read_only)]);
            assert_eq!(r.exit.code, code, "{r:?}");
            let log = s.log();
            assert_eq!(log.len(), 1, "{log:?}");
            assert_eq!((log[0].method.as_str(), log[0].status), ("GET", 206));
        }
    }

    #[test]
    fn a_bad_disk_fails_before_the_compile() {
        // Framed as wasm, so the file reads, but its type section does not compile.
        let broken = b"\0asm\x01\0\0\0\x01\x01\xff";
        let r = run_wasm(broken, |_| {});
        assert_eq!(r.exit.code, 1, "{r:?}");
        assert!(
            r.exit.reason.starts_with("cannot load the kernel "),
            "{r:?}"
        );
        let missing = Path::new("/nonexistent/d.img");
        let dir = TempDir::new();
        let f = dir.0.join("d.img");
        let r = run_wasm(&with_template(broken), |o| {
            o.disks = vec![disk_arg(missing, true)];
            o.data = Some(data_arg(&f));
        });
        assert_eq!(r.exit.code, 1, "{r:?}");
        let want = "cannot open the disk /nonexistent/d.img: ";
        assert!(r.exit.reason.starts_with(want), "{r:?}");
        // As in js/cli.ts, the --disk disks open before the data disk is made.
        assert!(!f.exists() && r.log.is_empty(), "{r:?}");
    }

    const NET: &str = r#"(import "unkernel" "wasm_driver_net_init" (func $net_init (param i64) (result i64)))
        (import "unkernel" "wasm_driver_net_send" (func $net_send (param i64 i64) (result i64)))
        (import "unkernel" "wasm_driver_net_rx_len" (func $net_rx_len (result i64)))
        (import "unkernel" "wasm_driver_net_recv" (func $net_recv (param i64 i64) (result i64)))"#;
    /// The subscription of a 30 s idle wait at 0.
    const IDLE_30S: &str = r#"
        (i32.store (i32.const 16) (i32.const 1))
        (i64.store (i32.const 24) (i64.const 30000000000))"#;
    /// Starts the network with its MAC at 0x1000 (else exit 9).
    const NET_INIT: &str = r#"
        (if (i64.ne (call $net_init (i64.const 0x1000)) (i64.const 0))
          (then (call $exit (i32.const 9))))"#;
    const CLOCK: &str = r#"(import "wasi_snapshot_preview1" "clock_time_get" (func $clock (param i32 i64 i32) (result i32)))"#;
    /// Sends the 42-byte frame at 0x2000.
    const SEND_ARP: &str = "(drop (call $net_send (i64.const 0x2000) (i64.const 42)))";

    /// Idles until a bit of `mask` is up in `wasm_host_irqs`.
    fn idle_until(mask: u32) -> String {
        format!(
            r#"
            (block $up
              (loop $idle
                (br_if $up (i32.and (i32.load (i32.const 1024)) (i32.const {mask})))
                (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
                (br $idle)))"#
        )
    }

    /// `b` as the text of a wat data string.
    fn data_string(b: &[u8]) -> String {
        b.iter().map(|b| format!("\\{b:02x}")).collect()
    }

    /// A tiny kernel with the network, poll and clock imports, and the guest's ARP request for
    /// the gateway at 0x2000.
    fn net_kernel(start: &str) -> Vec<u8> {
        let arp = data_string(&nettest::arp_request(GATEWAY));
        wat(&tiny(
            &format!(r#"{NET} {POLL} {CLOCK} (data (i32.const 0x2000) "{arp}")"#),
            start,
        ))
    }

    fn null_net(probe: &Probe, mac: [u8; 6]) -> Net {
        Net {
            backend: NetBackendKind::Null(probe.clone()),
            policy: Policy::open(),
            mtu: None,
            mac,
            routes: Vec::new(),
            name_policy: None,
        }
    }

    #[test]
    fn without_a_network_net_init_is_minus_1() {
        let k = net_kernel(
            r#"(local $r i64)
               (local.set $r (call $net_init (i64.const 0x1000)))
               (if (i64.ne (i64.load (i32.const 0x1000)) (i64.const 0))
                 (then (call $exit (i32.const 9))))
               (call $exit (i32.wrap_i64 (i64.sub (i64.const 0) (local.get $r))))"#,
        );
        let r = run_wasm(&k, |_| {});
        assert_eq!((r.exit.code, r.exit.reason.as_str()), (1, "halt"), "{r:?}");
    }

    #[test]
    fn net_init_writes_the_mac_and_returns_0() {
        let mac = [2, 0, 0, 0, 0, 1];
        // A MAC past the 64 MiB of memory first: -EFAULT, and the later call still starts.
        let mut start = String::from(
            r#"(if (i64.ne (call $net_init (i64.const 73400320)) (i64.const -14))
                 (then (call $exit (i32.const 8))))"#,
        );
        start += NET_INIT;
        for (i, b) in mac.iter().enumerate() {
            start += &format!(
                "(if (i32.ne (i32.load8_u (i32.const {})) (i32.const {b})) (then (call $exit (i32.const {}))))",
                0x1000 + i,
                10 + i
            );
        }
        start += "(call $exit (i32.const 0))";
        let probe = Probe::default();
        let r = run_wasm(&net_kernel(&start), |o| o.net = Some(null_net(&probe, mac)));
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert!(probe.ended(), "the network thread ran and was stopped");
        assert_eq!(r.log, "", "{r:?}");
    }

    #[test]
    fn an_arp_reply_raises_bit_2_and_ends_the_idle_wait() {
        let mut start = format!(
            r#"{NET_INIT} {SEND_ARP} {IDLE_30S} {}
               (if (i64.ne (call $net_rx_len) (i64.const 42)) (then (call $exit (i32.const 10))))
               (if (i64.ne (call $net_recv (i64.const 0x3000) (i64.const 42)) (i64.const 42))
                 (then (call $exit (i32.const 11))))
               (if (i32.ne (i32.load8_u (i32.const 0x3015)) (i32.const 2))
                 (then (call $exit (i32.const 12))))"#,
            idle_until(4)
        );
        for (i, b) in GATEWAY_MAC.iter().enumerate() {
            start += &format!(
                "(if (i32.ne (i32.load8_u (i32.const {})) (i32.const {b})) (then (call $exit (i32.const {}))))",
                0x3016 + i,
                13 + i
            );
        }
        start += "(call $exit (i32.const 0))";
        let probe = Probe::default();
        let t = Instant::now();
        let r = run_wasm(&net_kernel(&start), |o| {
            o.net = Some(null_net(&probe, DEFAULT_MAC))
        });
        let took = t.elapsed();
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert!(took < Duration::from_secs(5), "{took:?}");
    }

    /// The idle waits that the `--stats` line of `log` counts.
    fn idles(log: &str) -> u64 {
        let at = log
            .find(", idles ")
            .unwrap_or_else(|| panic!("no stats line: {log}"));
        let n = log[at + ", idles ".len()..]
            .split(',')
            .next()
            .unwrap_or_default();
        n.parse().unwrap_or_else(|_| panic!("no idle count: {log}"))
    }

    #[test]
    fn frames_left_in_the_queue_do_not_end_the_idle_wait() {
        // The reply left in the queue neither ends a 300 ms idle nor raises bit 2 again; a reply
        // into the emptied queue then ends a 30 s idle at once.
        let start = format!(
            r#"{NET_INIT} {SEND_ARP} {IDLE_30S} {idle}
               (i32.store (i32.const 1024) (i32.const 0))
               (i64.store (i32.const 24) (i64.const 300000000))
               (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
               (if (i32.load (i32.const 1024)) (then (call $exit (i32.const 10))))
               (if (i64.ne (call $net_recv (i64.const 0x3000) (i64.const 42)) (i64.const 42))
                 (then (call $exit (i32.const 11))))
               {IDLE_30S} {SEND_ARP} {idle}
               (if (i64.ne (call $net_recv (i64.const 0x3000) (i64.const 42)) (i64.const 42))
                 (then (call $exit (i32.const 12))))
               (call $exit (i32.const 0))"#,
            idle = idle_until(4)
        );
        let probe = Probe::default();
        let t = Instant::now();
        let r = run_wasm(&net_kernel(&start), |o| {
            o.net = Some(null_net(&probe, DEFAULT_MAC));
            o.stats = true;
        });
        let took = t.elapsed();
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert!(
            took >= Duration::from_millis(300) && took < Duration::from_secs(5),
            "{took:?}"
        );
        assert!(idles(&r.log) <= 5, "{r:?}");
    }

    #[test]
    fn a_kernel_that_leaves_its_frames_does_not_spin() {
        // eth0 down: the kernel takes bit 2 once, keeps the frame and idles 100 ms at a time for
        // 1 s; bit 2 must not come back.
        let start = format!(
            r#"(local $raised i32)
               {NET_INIT} {SEND_ARP} {IDLE_30S} {idle}
               (i32.store (i32.const 1024) (i32.const 0))
               (i64.store (i32.const 24) (i64.const 100000000))
               (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 300)))
               (block $done
                 (loop $wait
                   (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 308)))
                   (br_if $done
                     (i64.ge_u (i64.sub (i64.load (i32.const 308)) (i64.load (i32.const 300)))
                               (i64.const 1000000000)))
                   (if (i32.load (i32.const 1024))
                     (then (local.set $raised (i32.add (local.get $raised) (i32.const 1)))
                           (i32.store (i32.const 1024) (i32.const 0))))
                   (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
                   (br $wait)))
               (if (i64.ne (call $net_rx_len) (i64.const 42)) (then (call $exit (i32.const 10))))
               (if (local.get $raised) (then (call $exit (i32.const 11))))
               (call $exit (i32.const 0))"#,
            idle = idle_until(4)
        );
        let probe = Probe::default();
        let r = run_wasm(&net_kernel(&start), |o| {
            o.net = Some(null_net(&probe, DEFAULT_MAC));
            o.stats = true;
        });
        assert_eq!(r.exit.code, 0, "{r:?}");
        let n = idles(&r.log);
        assert!(n <= 20, "{n} idle waits in 1 s: {r:?}");
    }

    #[test]
    fn a_stop_with_the_network_running_ends_at_once() {
        let k = net_kernel(&format!(
            r#"{NET_INIT} {IDLE_30S}
               (loop $idle
                 (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
                 (br $idle))"#
        ));
        let probe = Probe::default();
        let net = null_net(&probe, DEFAULT_MAC);
        let (exit, log, took) = stopped_after_200ms(k, move |o| o.net = Some(net));
        assert_eq!((exit.code, exit.reason.as_str()), (124, "timeout after 1s"));
        assert!(took < Duration::from_secs(2), "{took:?}");
        // With no "left running" line in the log, run joined the thread before it returned.
        assert!(probe.ended(), "the network thread ended");
        assert_eq!(log, "");
    }

    /// Runs `k` on its own thread and stops it 200 ms after its first task: the exit, the log, and
    /// the time from the stop to the end.
    fn stopped_after_200ms(
        k: Vec<u8>,
        tune: impl FnOnce(&mut Options) + Send + 'static,
    ) -> (Exit, String, Duration) {
        let control = Control::new();
        let (tx, rx) = std::sync::mpsc::channel();
        let c = control.clone();
        thread::spawn(move || {
            let _ = tx.send(run_with(&k, c, Box::new(io::sink()), |o, _| tune(o)));
        });
        assert!(control.wait_started());
        thread::sleep(Duration::from_millis(200));
        let stopped = Instant::now();
        control.stop(Exit {
            code: 124,
            reason: "timeout after 1s".into(),
        });
        let (exit, log) = rx
            .recv_timeout(Duration::from_secs(10))
            .expect("the run did not end within 10 s of the stop");
        (exit, log, stopped.elapsed())
    }

    const VSOCK: &str = r#"(import "unkernel" "wasm_driver_vsock_init" (func $vs_init (param i32 i32) (result i32)))
        (import "unkernel" "wasm_driver_vsock_send" (func $vs_send (param i64 i64 i32) (result i32)))
        (import "unkernel" "wasm_driver_vsock_rx_len" (func $vs_rx_len (result i32)))
        (import "unkernel" "wasm_driver_vsock_recv" (func $vs_recv (param i64 i32) (result i32)))
        (import "unkernel" "wasm_driver_vsock_keep" (func $vs_keep (param i32 i32) (result i32)))"#;
    /// Starts the device as the kernel does: CID 3, an rx_max of 32 KiB (else exit 9).
    const VSOCK_INIT: &str = r#"
        (if (call $vs_init (i32.const 3) (i32.const 32768)) (then (call $exit (i32.const 9))))"#;
    /// Sends the 44-byte REQUEST at 0x2000 (else exit 10).
    const SEND_REQUEST: &str = r#"
        (if (call $vs_send (i64.const 0x2000) (i64.const 0) (i32.const 0))
          (then (call $exit (i32.const 10))))"#;

    /// A tiny kernel with the vsock, poll and clock imports, and the guest's REQUEST from port
    /// 1000 to host port 9 at 0x2000.
    fn vsock_kernel(start: &str) -> Vec<u8> {
        let req = data_string(&GuestSock::new(1000, 9).request());
        wat(&tiny(
            &format!(r#"{VSOCK} {POLL} {CLOCK} (data (i32.const 0x2000) "{req}")"#),
            start,
        ))
    }

    /// Connects to host port 9, idles until bit 6, and reads the host's RST (else exit 11 to 15).
    fn refused_connect() -> Vec<u8> {
        vsock_kernel(&format!(
            r#"{VSOCK_INIT} {SEND_REQUEST} {IDLE_30S} {}
               (if (i32.ne (call $vs_rx_len) (i32.const 44)) (then (call $exit (i32.const 11))))
               (if (i32.ne (call $vs_recv (i64.const 0x3000) (i32.const 44)) (i32.const 44))
                 (then (call $exit (i32.const 12))))
               (if (i32.ne (i32.load16_u (i32.const 0x301e)) (i32.const 3))
                 (then (call $exit (i32.const 13))))
               (if (i32.ne (i32.load (i32.const 0x3010)) (i32.const 9))
                 (then (call $exit (i32.const 14))))
               (if (i32.ne (i32.load (i32.const 0x3014)) (i32.const 1000))
                 (then (call $exit (i32.const 15))))
               (call $exit (i32.const 0))"#,
            idle_until(64)
        ))
    }

    #[test]
    fn without_the_device_vsock_init_is_enodev() {
        let k = vsock_kernel(
            r#"(if (i32.ne (call $vs_send (i64.const 0x2000) (i64.const 0) (i32.const 0)) (i32.const -19))
                 (then (call $exit (i32.const 10))))
               (if (call $vs_rx_len) (then (call $exit (i32.const 11))))
               (if (call $vs_recv (i64.const 0x3000) (i32.const 44)) (then (call $exit (i32.const 12))))
               (if (call $vs_keep (i32.const 1022) (i32.const 49152)) (then (call $exit (i32.const 13))))
               (call $exit (i32.sub (i32.const 0) (call $vs_init (i32.const 3) (i32.const 32768))))"#,
        );
        let r = run_wasm(&k, |o| o.vsock = None);
        assert_eq!((r.exit.code, r.exit.reason.as_str()), (19, "halt"), "{r:?}");
    }

    const SHM: &str = r#"(import "unkernel" "wasm_driver_shm_init" (func $s_init (param i32) (result i32)))
        (import "unkernel" "wasm_driver_shm_request" (func $s_req (param i64 i32) (result i32)))
        (import "unkernel" "wasm_driver_shm_attach" (func $s_attach (param i32 i32 i32 i64 i64 i32)))
        (import "unkernel" "wasm_driver_shm_detach" (func $s_detach (param i32)))
        (import "unkernel" "wasm_driver_shm_reply" (func $s_reply (param i32 i32)))"#;

    /// A tiny kernel with kwshm: it takes the host's OPEN "x" (else exit 10 to 12), exports the
    /// page at 0x10000 as id 3 and answers 3, then waits with `wait` until the host's job has
    /// written an "h" at 0x10000 and exits 0.
    fn shm_kernel(wait: &str) -> Vec<u8> {
        wat(&tiny(
            &format!("{SHM} {POLL} {CLOCK}"),
            &format!(
                r#"(if (call $s_init (i32.const 280)) (then (call $exit (i32.const 9))))
                {up}
                (if (i32.ne (call $s_req (i64.const 0x3000) (i32.const 280)) (i32.const 280))
                  (then (call $exit (i32.const 10))))
                (if (i32.ne (i32.load (i32.const 0x3000)) (i32.const 1)) (then (call $exit (i32.const 11))))
                (if (i32.ne (i32.load8_u (i32.const 0x3018)) (i32.const 120)) (then (call $exit (i32.const 12))))
                (i32.store (i32.const 0x4000) (i32.const 0x10000))
                (call $s_attach (i32.const 3) (i32.const 1) (i32.const 1) (i64.const 100) (i64.const 0x4000) (i32.const 1))
                (call $s_reply (i32.load (i32.const 0x3004)) (i32.const 3))
                (block $done
                  (loop $wait
                    (br_if $done (i32.eq (i32.load8_u (i32.const 0x10000)) (i32.const 104)))
                    {wait}
                    (br $wait)))
                (call $exit (i32.const 0))"#,
                up = idle_until(1 << 7),
            ),
        ))
    }

    const WAIT_POLL: &str =
        "(drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))";
    const WAIT_CLOCK: &str = "(drop (call $clock (i32.const 1) (i64.const 0) (i32.const 0x5000)))";
    /// Clock calls only (no stop point) for 1.5 s, then polls, so the machine can be stopped.
    const WAIT_CLOCK_THEN_POLL: &str = r#"
        (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 0x5000)))
        (if (i64.eqz (i64.load (i32.const 0x5010)))
          (then (i64.store (i32.const 0x5010) (i64.load (i32.const 0x5000)))))
        (if (i64.gt_u (i64.sub (i64.load (i32.const 0x5000)) (i64.load (i32.const 0x5010)))
                      (i64.const 1500000000))
          (then (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))))"#;

    /// Runs `k` with the device `shm` on a thread: the device's shared part once the kernel is up.
    fn run_shm_kernel(
        k: Vec<u8>,
        shm: Shm,
        control: Arc<Control>,
    ) -> (Arc<ShmShared>, thread::JoinHandle<Exit>) {
        let (tx, rx) = std::sync::mpsc::channel();
        let h = thread::spawn(move || {
            let dir = TempDir::new();
            let mut opts = kernel_options(&dir, &k);
            opts.shm = Some(shm);
            let l = Lookup {
                cwd: opts.cwd.clone(),
                ..Lookup::from_env()
            };
            let on_boot = move |b: Result<Boot, StartError>| {
                let _ = tx.send(b.ok().and_then(|b| b.shm));
            };
            run_machine(
                opts,
                &l,
                control,
                Box::new(io::sink()),
                Box::new(io::sink()),
                on_boot,
                |_| {},
            )
        });
        let shm = rx.recv_timeout(Duration::from_secs(30)).unwrap();
        (shm.expect("a boot with the device"), h)
    }

    fn open_x(shm: &ShmShared) -> Result<i32, crate::shm::ShmError> {
        shm.request(
            crate::shm::ShmOp::Open {
                name: b"x".to_vec(),
            },
            "open \"x\"",
        )
    }

    #[test]
    fn the_shm_imports_reach_the_device_and_the_cpu_thread_runs_its_jobs() {
        for wait in [WAIT_POLL, WAIT_CLOCK] {
            let (shm, h) = run_shm_kernel(shm_kernel(wait), Shm::closed(), Control::new());
            assert_eq!(open_x(&shm).unwrap(), 3);
            let (serial, info) = shm.export(3).unwrap();
            assert_eq!((info.size, info.pages, info.writable), (100, 1, true));
            // The kernel runs only a clock call or a poll between these: the hook or the idle wait.
            assert_eq!(shm.read(3, serial, 0, 2).unwrap(), [0, 0]);
            shm.write(3, serial, 0, b"hi".to_vec()).unwrap();
            let exit = h.join().unwrap();
            assert_eq!((exit.code, exit.reason.as_str()), (0, "halt"));
            // The machine's end closes the device.
            assert!(shm.is_closed());
            assert!(
                open_x(&shm)
                    .unwrap_err()
                    .to_string()
                    .contains("the kernel exited")
            );
        }
    }

    #[test]
    fn with_the_clock_hook_off_only_a_poll_runs_the_jobs() {
        let control = Control::new();
        let shm = Shm {
            timeout: Duration::from_millis(400),
            clock_hook: false,
            ..Shm::closed()
        };
        let (dev, h) = run_shm_kernel(shm_kernel(WAIT_CLOCK_THEN_POLL), shm, control.clone());
        assert_eq!(open_x(&dev).unwrap(), 3);
        let (serial, _) = dev.export(3).unwrap();
        let e = dev.write(3, serial, 0, b"hi".to_vec()).unwrap_err();
        assert_eq!(
            e.code,
            crate::shm::ShmCode::Errno(crate::fs::Errno::Etimedout),
            "{e}"
        );
        control.stop(Exit {
            code: 124,
            reason: "done".into(),
        });
        assert_eq!(h.join().unwrap().code, 124);
    }

    #[test]
    fn without_the_device_shm_init_is_enodev() {
        let k = wat(&tiny(
            SHM,
            r#"(if (i32.ne (call $s_req (i64.const 0x3000) (i32.const 280)) (i32.const 0))
                 (then (call $exit (i32.const 10))))
               (call $s_attach (i32.const 3) (i32.const 1) (i32.const 1) (i64.const 100) (i64.const 0x4000) (i32.const 1))
               (call $s_detach (i32.const 3))
               (call $s_reply (i32.const 1) (i32.const 0))
               (call $exit (i32.sub (i32.const 0) (call $s_init (i32.const 280))))"#,
        ));
        let r = run_wasm(&k, |o| o.shm = None);
        assert_eq!((r.exit.code, r.exit.reason.as_str()), (19, "halt"), "{r:?}");
        // With the device a size other than 280 is EINVAL.
        let k = wat(&tiny(
            SHM,
            "(call $exit (i32.sub (i32.const 0) (call $s_init (i32.const 281))))",
        ));
        let r = run_wasm(&k, |o| o.shm = Some(Shm::closed()));
        assert_eq!(r.exit.code, 22, "{r:?}");
    }

    #[test]
    fn a_kernel_without_the_init_import_has_no_driver() {
        let k = wat(&tiny("", "(call $exit (i32.const 0))"));
        let (tx, rx) = std::sync::mpsc::channel();
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, &k);
        opts.shm = Some(Shm::closed());
        let l = Lookup {
            cwd: opts.cwd.clone(),
            ..Lookup::from_env()
        };
        let on_boot = move |b: Result<Boot, StartError>| {
            let _ = tx.send(b.ok().and_then(|b| b.shm));
        };
        run_machine(
            opts,
            &l,
            Control::new(),
            Box::new(io::sink()),
            Box::new(io::sink()),
            on_boot,
            |_| {},
        );
        let shm = rx.recv().unwrap().expect("the device");
        assert!(!shm.driver());
        let e = open_x(&shm).unwrap_err();
        assert_eq!(e.to_string(), "the kernel exited");
    }

    #[test]
    fn kwtest_checks_kwshm_with_the_device_and_skips_without() {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return;
        };
        let kernel = PathBuf::from(k);
        let initrd = kernel
            .parent()
            .and_then(Path::parent)
            .map(|b| b.join("initramfs/base-test.cpio"));
        let Some(initrd) = initrd.filter(|i| i.is_file()) else {
            eprintln!("skipped: no initramfs/base-test.cpio beside the kernel's bundle");
            return;
        };
        for (shm, want) in [
            (Some(Shm::closed()), "ok   kwshm: export id"),
            (None, "kwshm: no host device (skipped; CLI --shm adds one)"),
        ] {
            let dir = TempDir::new();
            let opts = Options {
                kernel: Some(kernel.clone()),
                initrd: Initrd::File(initrd.clone()),
                append: Some("console=hvc0 rdinit=/usr/bin/kwtest".into()),
                cache_dir: Some(dir.cache()),
                shm: shm.clone(),
                ..Options::default()
            };
            let control = Control::new();
            let (out, log) = (Sink::default(), Sink::default());
            let giver = control.clone();
            let guard = thread::spawn(move || {
                thread::sleep(Duration::from_secs(300));
                giver.stop(Exit {
                    code: 124,
                    reason: "the test gave up".into(),
                });
            });
            let exit = run(&opts, control, Box::new(out.clone()), Box::new(log.clone()));
            drop(guard);
            let text = out.text();
            eprintln!("{text}\n[test] log:\n{}[test] exit: {exit:?}", log.text());
            assert!(text.contains(want), "{shm:?}: {text}");
            assert!(text.contains("kwtest: 0 failure(s)"), "{shm:?}: {text}");
            assert_eq!(exit.code, 0, "{exit:?}");
        }
    }

    #[test]
    fn a_refused_connect_raises_bit_6_and_ends_the_idle_wait() {
        let control = Control::new();
        let (giver, (done, ran)) = (control.clone(), std::sync::mpsc::channel::<()>());
        // A lost bit 6 idles for ever: the stop makes it a failure.
        let guard = thread::spawn(move || {
            let gave_up = Err(std::sync::mpsc::RecvTimeoutError::Timeout);
            if giver.wait_started() && ran.recv_timeout(Duration::from_secs(10)) == gave_up {
                let reason = "no bit 6 within 10 s".into();
                giver.stop(Exit { code: 124, reason });
            }
        });
        let t = Instant::now();
        let (exit, log) = run_with(&refused_connect(), control, Box::new(io::sink()), |o, _| {
            o.vsock = Some(Vsock::closed());
        });
        let took = t.elapsed();
        drop(done);
        guard.join().unwrap();
        assert_eq!(exit.code, 0, "{exit:?} {log}");
        assert!(took < Duration::from_secs(10), "{took:?}");
    }

    #[test]
    fn the_default_vsock_has_the_closed_limits_and_serves_nothing() {
        let v = Options::default()
            .vsock
            .expect("the device is on by default");
        assert_eq!(v.limits, ChannelLimits::closed());
        assert!(v.forwards.is_empty() && v.mounts.is_empty() && v.commands.is_empty());
        assert!(v.wasi.is_none());
    }

    #[test]
    fn the_clock_hook_raises_bit_6_without_a_yield() {
        // After the REQUEST only clock_time_get until bit 6 is up: exit 0, or 124 after 3 s.
        let k = vsock_kernel(&format!(
            r#"{VSOCK_INIT} {SEND_REQUEST}
               (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 300)))
               (loop $spin
                 (if (i32.and (i32.load (i32.const 1024)) (i32.const 64))
                   (then (call $exit (i32.const 0))))
                 (drop (call $clock (i32.const 1) (i64.const 0) (i32.const 308)))
                 (br_if $spin
                   (i64.lt_u (i64.sub (i64.load (i32.const 308)) (i64.load (i32.const 300)))
                             (i64.const 3000000000))))
               (call $exit (i32.const 124))"#
        ));
        for (hook, code) in [(true, 0), (false, 124)] {
            let t = Instant::now();
            let vsock = Vsock {
                clock_hook: hook,
                ..Vsock::closed()
            };
            let r = run_wasm(&k, |o| o.vsock = Some(vsock));
            let took = t.elapsed();
            assert_eq!(r.exit.code, code, "hook {hook}: {r:?}");
            assert!(!hook || took < Duration::from_secs(2), "{took:?}");
        }
    }

    #[test]
    fn a_stop_with_the_channel_running_ends_at_once() {
        let k = vsock_kernel(&format!(
            r#"{VSOCK_INIT} {IDLE_30S}
               (loop $idle
                 (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
                 (br $idle))"#
        ));
        let (exit, log, took) = stopped_after_200ms(k, |o| o.vsock = Some(Vsock::closed()));
        assert_eq!((exit.code, exit.reason.as_str()), (124, "timeout after 1s"));
        assert!(took < Duration::from_secs(2), "{took:?}");
        // Not even "[host] vsock: the channel thread did not stop within 2 s; left running".
        assert_eq!(log, "");
    }

    fn forwarding(host: SocketAddr) -> Vsock {
        Vsock {
            forwards: vec![ForwardSpec {
                host,
                guest_port: 80,
            }],
            ..Vsock::closed()
        }
    }

    #[test]
    fn a_taken_forward_port_fails_the_start_before_the_kernel_is_read() {
        let taken = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let host = taken.local_addr().unwrap();
        let r = run_wasm(b"", |o| {
            o.kernel = Some(PathBuf::from("/nonexistent/kernel.wasm"));
            o.vsock = Some(forwarding(host));
        });
        assert_eq!(r.exit.code, 1, "{r:?}");
        let want = format!("cannot forward {host} to guest port 80: ");
        assert!(r.exit.reason.starts_with(&want), "{r:?}");
        assert!(!r.log.contains("forwarding"), "{r:?}");
    }

    fn quiet(_: &mut CommandContext) -> Result<CommandExit, CommandFailure> {
        Ok(CommandExit::Status(0))
    }

    #[test]
    fn a_bad_boot_command_name_fails_the_start_before_the_kernel_is_read() {
        let taken = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let r = run_wasm(b"", |o| {
            o.kernel = Some(PathBuf::from("/nonexistent/kernel.wasm"));
            o.vsock = Some(Vsock {
                commands: vec![
                    CommandSpec::new("ok", quiet),
                    CommandSpec::new("a b", quiet),
                ],
                // The names are checked before anything binds.
                ..forwarding(taken.local_addr().unwrap())
            });
        });
        assert_eq!(r.exit.code, 1, "{r:?}");
        let want = "command name \"a b\": 1 to 64 letters, digits, ";
        assert!(r.exit.reason.starts_with(want), "{r:?}");
        assert_eq!(r.log, "", "{r:?}");
    }

    #[test]
    fn a_restore_moves_the_boot_syncs_port_too() {
        let v = Vsock {
            commands: vec![CommandSpec::new("hello", quiet)],
            ..Vsock::closed()
        };
        let from = |restore| {
            let mut r = LoopRig::new(ChannelLimits::closed());
            let (log, _) = kept_log();
            boot_channel(&mut r.lp, &v, restore, &r.api.clone(), &log).unwrap();
            // The REQUEST waits for the budget a turn gives.
            r.lp.turn(Some(Duration::ZERO));
            let got = r.until(|p| !p.is_empty(), Duration::from_secs(5));
            assert_eq!(got[0].h.op, OP_REQUEST, "{got:?}");
            got[0].h.src_port
        };
        assert_eq!(from(false), FIRST_HOST_PORT);
        // A restore's random start is the first port once in 4.3e9 draws: three draws.
        let moved: Vec<u32> = (0..3).map(|_| from(true)).collect();
        assert!(moved.iter().any(|&p| p != FIRST_HOST_PORT), "{moved:?}");
    }

    #[test]
    fn forwards_log_their_start() {
        let quiet = wat(&tiny("", "(call $exit (i32.const 0))"));
        let any = SocketAddr::from(([127, 0, 0, 1], 0));
        let r = run_wasm(&quiet, |o| o.vsock = Some(forwarding(any)));
        assert_eq!(r.exit.code, 0, "{r:?}");
        let port = r
            .log
            .strip_prefix("[host] forwarding 127.0.0.1:")
            .and_then(|l| l.strip_suffix(" to the guest's 127.0.0.1:80\n"))
            .and_then(|p| p.parse::<u16>().ok());
        assert!(port.is_some_and(|p| p > 0), "{r:?}");
    }

    #[test]
    fn the_stats_have_a_vsock_line() {
        let r = run_wasm(&refused_connect(), |o| {
            o.vsock = Some(Vsock::closed());
            o.stats = true;
        });
        assert_eq!(r.exit.code, 0, "{r:?}");
        let last = r.log.lines().last().unwrap_or_default();
        let want = "[host] vsock: 1 packets out, 1 packets in, 0 refused, 0 connections";
        assert_eq!(last, want, "{r:?}");
        let quiet = wat(&tiny("", "(call $exit (i32.const 0))"));
        let r = run_wasm(&quiet, |o| (o.vsock, o.stats) = (None, true));
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert!(!r.log.contains("[host] vsock:"), "{r:?}");
    }

    fn data_arg(file: &Path) -> DataArg {
        DataArg {
            file: file.to_path_buf(),
            template: None,
        }
    }

    /// `wasm` with a 1 MiB data disk template (block 1 filled with 1s) as its bundle section.
    fn with_template(wasm: &[u8]) -> Vec<u8> {
        let tpl = gz(&img(1 << 20, 4096, &[1]));
        with_section(wasm, "unkernel.datadisk", &tpl)
    }

    #[test]
    fn a_missing_data_file_is_made_from_the_bundled_template() {
        let k = with_template(&wat(&tiny("", "(call $exit (i32.const 0))")));
        let dir = TempDir::new();
        let f = dir.0.join("d.img");
        let data = |o: &mut Options| o.data = Some(data_arg(&f));
        let r = run_wasm(&k, data);
        assert_eq!(r.exit.code, 0, "{r:?}");
        let bytes = fs::read(&f).unwrap();
        assert_eq!(bytes.len(), 1048576);
        assert!(bytes[4096..8192].iter().all(|&b| b == 1), "block 1");
        assert!(bytes[..4096].iter().chain(&bytes[8192..]).all(|&b| b == 0));
        let shown = f.display();
        assert_eq!(
            r.log,
            format!(
                "[host] data disk: created {shown} (1 MiB) from the bundled template\n\
                 [host] data disk: {shown} is /dev/wda\n"
            )
        );
        let r = run_wasm(&k, data);
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert_eq!(r.log, format!("[host] data disk: {shown} is /dev/wda\n"));
        // After the --disk disks.
        let other = disk_file(&dir, "other.img", vec![0; 4096]);
        let r = run_wasm(&k, |o| {
            data(o);
            o.disks = vec![disk_arg(&other, true)];
        });
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert_eq!(r.log, format!("[host] data disk: {shown} is /dev/wdb\n"));
    }

    #[test]
    fn the_template_order() {
        let plain = wat(&tiny("", "(call $exit (i32.const 0))"));
        let bundled = with_template(&plain);
        let dir = TempDir::new();
        let checkout = dir.0.join("vendor/build/disk");
        fs::create_dir_all(&checkout).unwrap();
        fs::write(
            checkout.join("kwdata.kwsparse.gz"),
            gz(&img(3 << 20, 4096, &[0])),
        )
        .unwrap();
        let given = dir.0.join("t.kwsparse");
        fs::write(&given, img(2 << 20, 4096, &[0])).unwrap();
        let made = |wasm: &[u8], name: &str, template: Option<&Path>| {
            let f = dir.0.join(name);
            let r = run_wasm(wasm, |o| {
                o.cwd = dir.0.clone();
                o.data = Some(DataArg {
                    file: f.clone(),
                    template: template.map(Path::to_path_buf),
                });
            });
            let first = r.log.lines().next().unwrap_or_default().to_string();
            (r.exit, first.replace(&format!("{} ", f.display()), "F "))
        };
        let (e, line) = made(&bundled, "a.img", Some(&given));
        assert_eq!(e.code, 0, "{e:?}");
        let from_given = format!(
            "[host] data disk: created F (2 MiB) from {}",
            given.display()
        );
        assert_eq!(line, from_given);
        let (e, line) = made(&bundled, "b.img", None);
        assert_eq!(e.code, 0, "{e:?}");
        assert_eq!(
            line,
            "[host] data disk: created F (1 MiB) from the bundled template"
        );
        let (e, line) = made(&plain, "c.img", None);
        assert_eq!(e.code, 0, "{e:?}");
        let from_checkout =
            "[host] data disk: created F (3 MiB) from vendor/build/disk/kwdata.kwsparse.gz";
        assert_eq!(line, from_checkout);
        fs::remove_file(checkout.join("kwdata.kwsparse.gz")).unwrap();
        let (e, _) = made(&plain, "d.img", None);
        let f = dir.0.join("d.img");
        let want = format!(
            "--data: no {} and no template vendor/build/disk/kwdata.kwsparse.gz (kernel/build.sh datadisk)",
            f.display()
        );
        assert_eq!((e.code, e.reason.as_str()), (1, want.as_str()));
        let gone = dir.0.join("gone.gz");
        let (e, _) = made(&bundled, "e.img", Some(&gone));
        assert_eq!(e.code, 1, "{e:?}");
        assert!(
            e.reason
                .contains(&format!("no template {}", gone.display())),
            "{e:?}"
        );
        assert!(!f.exists() && !dir.0.join("e.img").exists());
        // A template that cannot be read, or is not kwsparse, is named.
        let (e, _) = made(&bundled, "f.img", Some(&checkout));
        let want = format!("--data: cannot read the template {}: ", checkout.display());
        assert!(e.code == 1 && e.reason.starts_with(&want), "{e:?}");
        fs::write(&given, b"junk").unwrap();
        let (e, _) = made(&bundled, "g.img", Some(&given));
        let want = format!("--data: the template {}: kwsparse: ", given.display());
        assert!(e.code == 1 && e.reason.starts_with(&want), "{e:?}");
        assert!(!e.reason.contains('\n'), "{e:?}");
        let junk = with_section(&plain, "unkernel.datadisk", b"junk");
        let (e, _) = made(&junk, "h.img", None);
        let want = "--data: the bundled template: kwsparse: ";
        assert!(e.code == 1 && e.reason.starts_with(want), "{e:?}");
        assert!(!dir.0.join("h.img").exists());
    }

    #[test]
    fn a_data_disk_that_cannot_be_made_fails_cleanly() {
        let k = with_template(&wat(&tiny("", "(call $exit (i32.const 0))")));
        let dir = TempDir::new();
        let closed = dir.0.join("closed");
        fs::create_dir(&closed).unwrap();
        let Some(_closed) = NoWrites::new(&closed) else {
            return;
        };
        for f in [dir.0.join("missing/d.img"), closed.join("d.img")] {
            let r = run_wasm(&k, |o| o.data = Some(data_arg(&f)));
            assert_eq!(r.exit.code, 1, "{r:?}");
            let reason = &r.exit.reason;
            assert!(reason.contains(&f.display().to_string()), "{r:?}");
            assert!(!reason.contains('\n') && !f.exists(), "{r:?}");
            assert!(!r.log.contains("created"), "{r:?}");
        }
        assert!(tmp_files(&dir.0).is_empty() && tmp_files(&closed).is_empty());
    }

    #[test]
    fn an_existing_data_file_with_ro_is_read_only() {
        // Exits 20 + the flags of /dev/wda.
        let k = with_template(&block_kernel(
            r#"(if (call $info (i32.const 0) (i64.const 0x1800)) (then (call $exit (i32.const 11))))
               (call $exit (i32.add (i32.const 20) (i32.load (i32.const 0x1808))))"#,
        ));
        let dir = TempDir::new();
        let f = disk_file(&dir, "f.img", vec![0; 4096]);
        let v = PathBuf::from(format!("{}:ro", f.display()));
        let r = run_wasm(&k, |o| o.data = Some(data_arg(&v)));
        assert_eq!(r.exit.code, 20 + (F_RO | F_FLUSH) as i32, "{r:?}");
        assert_eq!(
            r.log,
            format!("[host] data disk: {} is /dev/wda\n", v.display())
        );
        assert!(!v.exists(), "nothing is created");
        // Node's order: a missing "g.img:ro" is made as that file, and attached writable.
        let g = dir.0.join("g.img:ro");
        let r = run_wasm(&k, |o| o.data = Some(data_arg(&g)));
        assert_eq!(r.exit.code, 20 + F_FLUSH as i32, "{r:?}");
        assert_eq!(fs::metadata(&g).unwrap().len(), 1 << 20);
        assert!(!dir.0.join("g.img").exists());
        assert!(
            r.log.contains(&format!("{} is /dev/wda", g.display())),
            "{r:?}"
        );
    }

    #[test]
    fn a_tiny_kernel_powers_off() {
        let e = run_file(&tiny("", "(call $exit (i32.const 0))"));
        assert_eq!((e.code, e.reason.as_str()), (0, "halt"));
        let e = run_file(&kernel(
            "i64",
            "",
            "(call $exit (i32.const 2))",
            "unreachable",
        ));
        assert_eq!((e.code, e.reason.as_str()), (2, "halt"));
    }

    #[test]
    fn a_tiny_kernel_that_traps_gives_254() {
        let r = run_wasm(&wat(&tiny("", "unreachable")), |_| {});
        assert_eq!(r.exit.code, 254, "{r:?}");
        assert!(r.exit.reason.contains("unreachable"), "{r:?}");
        assert!(!r.exit.reason.contains('\n'), "{r:?}");
        assert!(r.log.contains("wasm backtrace"), "{}", r.log);
    }

    #[test]
    fn a_tiny_kernel_whose_start_returns_gives_255() {
        let e = run_file(&tiny("", ""));
        assert_eq!(e.code, 255, "{e:?}");
    }

    #[test]
    fn panic_code_carries_the_panic_text() {
        let k = kernel(
            "i64",
            &format!(r#"{WRITE} (data (i32.const 100) "Kernel panic - boom\n")"#),
            r#"(i32.store (i32.const 0) (i32.const 100))
               (i32.store (i32.const 4) (i32.const 20))
               (drop (call $write (i32.const 2) (i32.const 0) (i32.const 1) (i32.const 40)))
               (call $exit (i32.const 253))"#,
            "unreachable",
        );
        let r = run_wasm(&wat(&k), |_| {});
        assert_eq!(
            (r.exit.code, r.exit.reason.as_str()),
            (253, "panic: Kernel panic - boom")
        );
        assert!(
            r.log.contains("[host] kernel panic: Kernel panic - boom"),
            "{}",
            r.log
        );
        assert!(r.out.is_empty(), "fd 2 is not printed: {r:?}");
    }

    /// Runs `wasm` on its own thread; `act` runs on another after 50 ms. Fails after 10 s rather
    /// than hang on a kernel that never ends.
    fn watched(wasm: &[u8], act: impl FnOnce(&Control) + Send + 'static) -> Exit {
        watched_with(wasm, Box::new(io::sink()), act)
    }

    fn watched_with(
        wasm: &[u8],
        out: Box<dyn Write + Send>,
        act: impl FnOnce(&Control) + Send + 'static,
    ) -> Exit {
        let control = Control::new();
        let c = control.clone();
        let actor = thread::spawn(move || {
            thread::sleep(Duration::from_millis(50));
            act(&c);
        });
        let (tx, rx) = std::sync::mpsc::channel();
        let wasm = wasm.to_vec();
        thread::spawn(move || {
            let (exit, _) = run_with(&wasm, control, out, |_, _| {});
            let _ = tx.send(exit);
        });
        let exit = rx
            .recv_timeout(Duration::from_secs(10))
            .expect("the kernel did not end within 10 s");
        actor.join().unwrap();
        exit
    }

    fn stopped_after_50ms(wasm: &[u8]) -> Exit {
        watched(wasm, |c| {
            c.stop(Exit {
                code: 124,
                reason: "timeout after 1s".into(),
            })
        })
    }

    /// A tiny kernel that calls `sched_yield` until it is stopped.
    pub(crate) fn yielding_kernel() -> Vec<u8> {
        wat(&tiny(YIELD, "(loop $l (drop (call $yield)) (br $l))"))
    }

    /// A tiny kernel that waits idle, 30 s at a time, until it is stopped.
    pub(crate) fn idle_kernel() -> Vec<u8> {
        wat(&tiny(
            POLL,
            &format!(
                r#"{IDLE_30S}
                   (loop $l (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200))) (br $l))"#
            ),
        ))
    }

    #[test]
    fn stop_ends_a_kernel_that_yields() {
        let e = stopped_after_50ms(&yielding_kernel());
        assert_eq!((e.code, e.reason.as_str()), (124, "timeout after 1s"));
    }

    #[test]
    fn stop_ends_a_kernel_that_waits_or_only_switches() {
        // Two tasks that switch to each other forever.
        let ping = "(loop $l (drop (call $switch (i64.const 1) (i64.const 2) (i32.const 0) (i32.const 0))) (br $l))";
        let pong = "(loop $l (drop (call $switch (i64.const 2) (i64.const 1) (i32.const 0) (i32.const 0))) (br $l))";
        let switching = wat(&kernel(
            "i32",
            "",
            &format!(
                "(drop (call $switch (i64.const 1) (i64.const 2) (i32.const 1) (i32.const 0))) {ping}"
            ),
            pong,
        ));
        for k in [idle_kernel(), switching] {
            let e = stopped_after_50ms(&k);
            assert_eq!((e.code, e.reason.as_str()), (124, "timeout after 1s"));
        }
    }

    #[test]
    fn input_and_resize_raise_the_console_interrupt() {
        // Waits (yield or a 30 s poll) until wasm_host_irqs is not 0, then exits with its value.
        let check =
            "(if (i32.load (i32.const 1024)) (then (call $exit (i32.load (i32.const 1024)))))";
        let yielding = wat(&tiny(
            YIELD,
            &format!("(loop $l (drop (call $yield)) {check} (br $l))"),
        ));
        let polling = wat(&tiny(
            r#"(import "wasi_snapshot_preview1" "poll_oneoff" (func $poll (param i32 i32 i32 i32) (result i32)))"#,
            &format!(
                r#"(i32.store (i32.const 16) (i32.const 1))
                   (i64.store (i32.const 24) (i64.const 30000000000))
                   (loop $l (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
                     {check} (br $l))"#
            ),
        ));
        for (k, resize) in [(&yielding, false), (&yielding, true), (&polling, false)] {
            let e = watched(k, move |c| {
                if resize {
                    c.set_size(80, 24);
                } else {
                    c.push_input(b"x");
                }
            });
            assert_eq!(e.code, 1 << 1, "resize {resize}: {e:?}");
        }
    }

    #[test]
    fn a_closed_output_ends_the_kernel() {
        let k = wat(&tiny(
            &format!(r#"{WRITE} {YIELD} (data (i32.const 100) "x")"#),
            r#"(i32.store (i32.const 0) (i32.const 100))
               (i32.store (i32.const 4) (i32.const 1))
               (loop $l
                 (drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 40)))
                 (drop (call $yield))
                 (br $l))"#,
        ));
        let e = watched_with(&k, Box::new(Broken), |_| {});
        assert_eq!((e.code, e.reason.as_str()), (255, "output closed"));
    }

    #[test]
    fn the_machine_counts_as_started_only_when_its_first_task_runs() {
        // What a waiter on another thread sees (the CLI's --timeout and --input clocks).
        let started = |wasm: &[u8]| {
            let control = Control::new();
            let (c, (tx, rx)) = (control.clone(), std::sync::mpsc::channel());
            thread::spawn(move || {
                let _ = tx.send(c.wait_started());
            });
            let (exit, _) = run_with(wasm, control, Box::new(io::sink()), |_, _| {});
            let started = rx
                .recv_timeout(Duration::from_secs(10))
                .expect("the waiter hangs");
            (started, exit)
        };
        let (s, e) = started(b"hello");
        assert_eq!((s, e.code), (false, 1), "not wasm: {e:?}");
        // Compiled and instantiated, but without _start.
        let no_start = wat(r#"(module (import "env" "memory" (memory 1 65536)))"#);
        let (s, e) = started(&no_start);
        assert_eq!((s, e.code), (false, 1), "{e:?}");
        assert!(e.reason.contains("_start"), "{e:?}");
        let (s, e) = started(&wat(&tiny("", "(call $exit (i32.const 0))")));
        assert_eq!((s, e.code), (true, 0), "{e:?}");
    }

    #[test]
    fn a_stop_that_came_first_wins_over_proc_exit() {
        // No stop point runs before proc_exit, and the stop was asked for first.
        let control = Control::new();
        control.stop(Exit {
            code: 124,
            reason: "timeout after 1s".into(),
        });
        let k = wat(&tiny("", "(call $exit (i32.const 0))"));
        let (e, _) = run_with(&k, control, Box::new(io::sink()), |_, _| {});
        assert_eq!((e.code, e.reason.as_str()), (124, "timeout after 1s"));
    }

    #[test]
    fn stats_and_a_refused_cache_directory_go_to_the_log() {
        let k = wat(&tiny(
            YIELD,
            "(drop (call $yield)) (drop (call $yield)) (call $exit (i32.const 0))",
        ));
        let (e, log) = run_with(&k, Control::new(), Box::new(io::sink()), |o, d| {
            o.stats = true;
            fs::set_permissions(d.cache(), fs::Permissions::from_mode(0o777)).unwrap();
        });
        assert_eq!(e.code, 0);
        assert!(
            log.contains("[host] cache directory ") && log.contains(" not used: "),
            "{log}"
        );
        assert!(
            log.contains("[host] kernel.wasm (32-bit memory), compile "),
            "{log}"
        );
        assert!(log.contains(" s, switches 0, idles 0, yields 2\n"), "{log}");
    }

    /// The `.cwasm` files in `dir`, with their modes.
    fn cwasm_modes(dir: &Path) -> Vec<u32> {
        let files = fs::read_dir(dir).map(|d| d.map(|e| e.unwrap().path()).collect::<Vec<_>>());
        let files = files.unwrap_or_default();
        let cwasm = files
            .iter()
            .filter(|f| f.extension().is_some_and(|x| x == "cwasm"));
        cwasm
            .map(|f| fs::symlink_metadata(f).unwrap().mode() & 0o777)
            .collect()
    }

    #[test]
    fn run_makes_a_missing_cache_directory_with_mode_0700() {
        let dir = TempDir::new();
        let kernel = dir.0.join("kernel.wasm");
        fs::write(&kernel, wat(&tiny("", "(call $exit (i32.const 0))"))).unwrap();
        let cache = dir.0.join("a/b");
        let log = Sink::default();
        let e = run(
            &options(kernel, &cache),
            Control::new(),
            Box::new(io::sink()),
            Box::new(log.clone()),
        );
        let log = log.text();
        assert_eq!(e.code, 0, "{e:?}");
        for d in [dir.0.join("a"), cache.clone()] {
            let mode = fs::symlink_metadata(&d).map(|m| m.mode() & 0o777);
            assert_eq!(mode.ok(), Some(0o700), "{}: {log}", d.display());
        }
        assert_eq!(cwasm_modes(&cache), [0o600], "{log}");
        assert!(log.is_empty(), "{log}");
    }

    #[test]
    fn a_refused_cache_file_is_logged_and_replaced() {
        let dir = TempDir::new();
        let kernel = dir.0.join("kernel.wasm");
        fs::write(&kernel, wat(&tiny("", "(call $exit (i32.const 0))"))).unwrap();
        let opts = options(kernel, &dir.cache());
        let once = || {
            let log = Sink::default();
            let e = run(
                &opts,
                Control::new(),
                Box::new(io::sink()),
                Box::new(log.clone()),
            );
            assert_eq!(e.code, 0, "{e:?}");
            log.text()
        };
        assert_eq!(once(), "");
        let f = fs::read_dir(dir.cache())
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        fs::set_permissions(&f, fs::Permissions::from_mode(0o664)).unwrap();
        let log = once();
        assert!(
            log.starts_with(&format!("[host] cache file {} not used: ", f.display()))
                && log.lines().count() == 1,
            "{log}"
        );
        assert_eq!(cwasm_modes(&dir.cache()), [0o600]);
        assert_eq!(once(), "");
    }

    #[test]
    fn a_cache_that_cannot_store_the_kernel_is_said_once_per_process() {
        if engine::euid() == 0 {
            eprintln!("skipped: modes do not stop root");
            return;
        }
        let dir = TempDir::new();
        let kernel = dir.0.join("kernel.wasm");
        fs::write(&kernel, wat(&tiny("", "(call $exit (i32.const 0))"))).unwrap();
        let opts = options(kernel, &dir.cache());
        // A folder of ours that others cannot write is used, but its file cannot be made.
        fs::set_permissions(dir.cache(), fs::Permissions::from_mode(0o500)).unwrap();
        let once = || {
            let log = Sink::default();
            let e = run(
                &opts,
                Control::new(),
                Box::new(io::sink()),
                Box::new(log.clone()),
            );
            assert_eq!(e.code, 0, "{e:?}");
            log.text()
        };
        // No other test of this binary starts a machine on such a cache.
        UNSTORED_SAID.store(false, Ordering::Relaxed);
        let (first, second) = (once(), once());
        fs::set_permissions(dir.cache(), fs::Permissions::from_mode(0o700)).unwrap();
        let said = format!(
            "[host] cache directory {} cannot store the compiled kernel (",
            dir.cache().display()
        );
        assert!(
            first.starts_with(&said)
                && first
                    .trim_end()
                    .ends_with("): each start compiles it again")
                && first.lines().count() == 1,
            "{first}"
        );
        assert_eq!(second, "");
        assert!(cwasm_modes(&dir.cache()).is_empty());
    }

    #[test]
    fn a_second_start_does_not_hash_the_kernel_again() {
        let dir = TempDir::new();
        let kernel = dir.0.join("kernel.wasm");
        fs::write(&kernel, wat(&tiny("", "(call $exit (i32.const 0))"))).unwrap();
        let opts = options(kernel.clone(), &dir.cache());
        let real = fs::canonicalize(&kernel).unwrap();
        let hashes = || {
            let hashed = engine::HASHED.lock().unwrap();
            hashed.iter().filter(|p| **p == real).count()
        };
        // The first start hashes the file to name its cache file; the second does not.
        for _ in 0..2 {
            let e = run(
                &opts,
                Control::new(),
                Box::new(io::sink()),
                Box::new(io::sink()),
            );
            assert_eq!(e.code, 0, "{e:?}");
            assert_eq!(hashes(), 1);
        }
        assert_eq!(cwasm_modes(&dir.cache()), [0o600]);
    }

    #[test]
    fn a_start_loads_what_precompile_wrote() {
        let dir = TempDir::new();
        let kernel = dir.0.join("kernel.wasm");
        fs::write(&kernel, wat(&tiny("", "(call $exit (i32.const 0))"))).unwrap();
        let cache = dir.0.join("shared").join("cache");
        let opts = options(kernel, &cache);
        let file = precompile(&opts).unwrap();
        let before = fs::symlink_metadata(&file).unwrap();
        let log = Sink::default();
        let e = run(
            &opts,
            Control::new(),
            Box::new(io::sink()),
            Box::new(log.clone()),
        );
        assert_eq!(e.code, 0, "{e:?}");
        // No refusal and no compile: the one file, as precompile left it.
        assert_eq!(log.text(), "");
        assert_eq!(cwasm_modes(&cache), [0o644]);
        let after = fs::symlink_metadata(&file).unwrap();
        assert_eq!(
            (after.ino(), after.mtime(), after.mtime_nsec()),
            (before.ino(), before.mtime(), before.mtime_nsec())
        );
    }

    #[test]
    fn the_stats_have_a_jit_line() {
        let caps = r#"(import "unkernel" "kw_host_jit_caps" (func $caps (result i32)))"#;
        let asks = wat(&tiny(caps, "(call $exit (call $caps))"));
        let never_asks = wat(&tiny("", "(call $exit (i32.const 0))"));
        let line = |wasm: &[u8], jit: bool| {
            let r = run_wasm(wasm, |o| (o.stats, o.jit) = (true, jit));
            let jit = r.log.lines().last().unwrap_or_default().to_string();
            (r.exit.code, jit)
        };
        assert_eq!(
            line(&never_asks, true),
            (0, "[host] jit: not in this kernel".into())
        );
        assert_eq!(
            line(&never_asks, false),
            (0, "[host] jit: not in this kernel".into())
        );
        assert_eq!(line(&asks, false), (0, "[host] jit: off".into()));
        let engine = wasmtime::Engine::new(&engine::config()).unwrap();
        assert_eq!(
            line(&asks, true),
            (
                JitTuning::default().caps(jit::fma_fused(&engine), jit::wide_mul(&engine)),
                "[host] jit: 0 compiled, 0 live (max 0), 0 freed, 0 failed, 0 ms compiling 0 KiB (longest 0.00 ms); 0 refused"
                    .into()
            )
        );
        let j = JitStats {
            asked: true,
            compiled: 420,
            live: 300,
            max_live: 310,
            freed: 120,
            failed: 1,
            refused: 7,
            compile_ns: 1_234_567_890,
            max_compile_ns: 9_876_543,
            bytes: 2_500_000,
        };
        assert_eq!(
            jit_line("jit", true, &j, None),
            "[host] jit: 420 compiled, 300 live (max 310), 120 freed, 1 failed, 1235 ms compiling 2441 KiB (longest 9.88 ms); 7 refused"
        );
        assert!(jit_line("jit", true, &j, Some(3)).ends_with("; 7 refused, resets 3"));
        // Halves round up, as JavaScript's toFixed rounds them.
        let j = JitStats {
            compile_ns: 2_500_000,
            max_compile_ns: 125_000,
            bytes: 2560,
            ..j
        };
        let line = jit_line("jit", true, &j, None);
        assert!(
            line.contains(" 3 ms compiling 3 KiB (longest 0.13 ms);"),
            "{line}"
        );
    }

    #[test]
    fn the_jit_sum_is_nodes_sum() {
        let a = JitStats {
            asked: true,
            compiled: 5,
            live: 3,
            max_live: 4,
            freed: 2,
            failed: 1,
            refused: 6,
            compile_ns: 100,
            max_compile_ns: 70,
            bytes: 1000,
        };
        let b = JitStats {
            asked: false,
            compiled: 1,
            live: 1,
            max_live: 9,
            freed: 1,
            failed: 0,
            refused: 1,
            compile_ns: 50,
            max_compile_ns: 90,
            bytes: 24,
        };
        let sum = sum_jit_stats(&a, &[b.clone(), b.clone()]);
        assert!(sum.asked);
        assert_eq!(
            (sum.compiled, sum.live, sum.max_live, sum.freed, sum.failed),
            (7, 5, 22, 4, 1)
        );
        assert_eq!((sum.refused, sum.compile_ns, sum.bytes), (8, 200, 1048));
        // The longest compile is the largest one, not the sum.
        assert_eq!(sum.max_compile_ns, 90);
        // Without the others it is the first's own.
        assert_eq!(sum_jit_stats(&a, &[]).compiled, 5);
        // `asked` is any CPU's.
        assert!(sum_jit_stats(&b, &[a]).asked);
    }

    #[test]
    fn the_jit_lines_per_cpu_only_with_more_than_one() {
        let jit_lines = |cpus: u32| {
            let r = run_wasm(&wat(&smp_kernel(START_1_THEN_EXIT, "")), |o| {
                (o.stats, o.cpus) = (true, cpus)
            });
            assert_eq!(r.exit.code, 0, "{r:?}");
            r.log
                .lines()
                .filter(|l| l.starts_with("[host] jit"))
                .map(str::to_string)
                .collect::<Vec<_>>()
        };
        let one = jit_lines(1);
        assert_eq!(one, ["[host] jit: not in this kernel"]);
        let two = jit_lines(2);
        assert_eq!(
            two,
            [
                "[host] jit: not in this kernel",
                "[host] jit cpu0: not in this kernel",
                "[host] jit cpu1: not in this kernel"
            ]
        );
    }

    #[test]
    fn the_stats_have_a_block_line() {
        let dir = TempDir::new();
        let img = rw_image(&dir);
        let r = run_wasm(&rw_kernel(), |o| {
            o.stats = true;
            o.disks = vec![disk_arg(&img, false)];
        });
        assert_eq!(r.exit.code, 0, "{r:?}");
        let lines: Vec<&str> = r.log.lines().collect();
        assert_eq!(lines.len(), 3, "{r:?}");
        assert!(lines[1].starts_with("[host] jit: "), "{r:?}");
        let want =
            "[host] block: 1 reads (0.0 MiB), 1 writes (0.0 MiB), 1 flushes, 0 discards, 0 async";
        assert_eq!(lines[2], want);
        // Without disks there is none.
        let r = run_wasm(&wat(&tiny("", "(call $exit (i32.const 0))")), |o| {
            o.stats = true
        });
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert!(!r.log.contains("[host] block:"), "{r:?}");
        // MiB to one decimal.
        let s = BlockStats {
            reads: 7,
            bytes_read: (5 << 20) + (300 << 10),
            writes: 2,
            bytes_written: 3 << 20,
            flushes: 4,
            discards: 5,
            asyncs: 6,
        };
        assert_eq!(
            block_line(&s),
            "[host] block: 7 reads (5.3 MiB), 2 writes (3.0 MiB), 4 flushes, 5 discards, 6 async"
        );
        // Halves round up, as JavaScript's toFixed(1) rounds them.
        let s = BlockStats {
            bytes_read: 256 << 10,
            bytes_written: (1 << 20) + (256 << 10),
            ..s
        };
        assert!(
            block_line(&s).contains("(0.3 MiB), 2 writes (1.3 MiB)"),
            "{}",
            block_line(&s)
        );
    }

    #[test]
    fn the_stats_have_a_net_line() {
        // The guest's ARP request out, the gateway's reply in.
        let start = format!(
            r#"{NET_INIT} {SEND_ARP} {IDLE_30S} {}
               (if (i64.ne (call $net_recv (i64.const 0x3000) (i64.const 42)) (i64.const 42))
                 (then (call $exit (i32.const 11))))
               (call $exit (i32.const 0))"#,
            idle_until(4)
        );
        let probe = Probe::default();
        let r = run_wasm(&net_kernel(&start), |o| {
            o.net = Some(null_net(&probe, DEFAULT_MAC));
            o.stats = true;
        });
        assert_eq!(r.exit.code, 0, "{r:?}");
        let lines: Vec<&str> = r.log.lines().collect();
        assert_eq!(lines.len(), 3, "{r:?}");
        assert!(lines[1].starts_with("[host] jit: "), "{r:?}");
        let want =
            "[host] net: 1 frames out, 1 frames in, 0 dropped, 0 TCP connections, 0 UDP flows";
        assert_eq!(lines[2], want);
        // A network the kernel never started counts zeros; without one there is no line.
        let quiet = wat(&tiny("", "(call $exit (i32.const 0))"));
        let r = run_wasm(&quiet, |o| {
            o.net = Some(null_net(&probe, DEFAULT_MAC));
            o.stats = true;
        });
        assert_eq!(r.exit.code, 0, "{r:?}");
        let last = r.log.lines().last().unwrap_or_default();
        let zeros =
            "[host] net: 0 frames out, 0 frames in, 0 dropped, 0 TCP connections, 0 UDP flows";
        assert_eq!(last, zeros, "{r:?}");
        let r = run_wasm(&quiet, |o| o.stats = true);
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert!(!r.log.contains("[host] net:"), "{r:?}");
        let n = NetStats {
            frames_out: 1,
            frames_in: 2,
            dropped: 3,
            tcp: 4,
            udp: 5,
        };
        assert_eq!(
            net_line(&n),
            "[host] net: 1 frames out, 2 frames in, 3 dropped, 4 TCP connections, 5 UDP flows"
        );
    }

    #[test]
    fn a_sync_request_raises_bit_4() {
        // Yields until bit 4 of wasm_host_irqs is up, then FLUSHes disk 0 and powers off.
        let k = block_kernel_with(
            YIELD,
            r#"(block $up
                 (loop $l
                   (br_if $up (i32.and (i32.load (i32.const 1024)) (i32.const 16)))
                   (drop (call $yield))
                   (br $l)))
               (if (call $req (i32.const 2) (i64.const 0) (i64.const 0) (i64.const 0))
                 (then (call $exit (i32.const 11))))
               (call $exit (i32.const 0))"#,
        );
        let dir = TempDir::new();
        let img = disk_file(&dir, "d.img", vec![0; 4096]);
        let control = Control::new();
        let syncer = thread::spawn({
            let c = control.clone();
            move || {
                let r = match c.wait_started() {
                    true => c.sync(Duration::from_secs(5)),
                    false => Err(SyncEnd::Stopped),
                };
                // A kernel that never sees the bit yields forever: end it.
                if r.is_err() {
                    c.stop(Exit {
                        code: 99,
                        reason: "no flush".into(),
                    });
                }
                r
            }
        });
        let (tx, rx) = std::sync::mpsc::channel();
        thread::spawn(move || {
            let disk = disk_arg(&img, false);
            let _ = tx.send(run_with(&k, control, Box::new(io::sink()), |o, _| {
                o.disks = vec![disk]
            }));
        });
        let (exit, log) = rx
            .recv_timeout(Duration::from_secs(10))
            .expect("the kernel did not end within 10 s");
        assert_eq!((exit.code, log.as_str()), (0, ""), "{exit:?}");
        let r = syncer.join().unwrap();
        assert!(
            r.as_ref().is_ok_and(|d| *d < Duration::from_secs(5)),
            "{r:?}"
        );
    }

    /// The imports of a kernel that reports the syncs IRQ_SYNC runs.
    pub(crate) const SYNC_IMPORTS: &str = r#"(import "unkernel" "wasm_sync_begin" (func $begin))
        (import "unkernel" "wasm_sync_end" (func $end))"#;

    /// Yields until bit 4 of wasm_host_irqs is up, then FLUSHes disk 0 (exit 11 if it fails).
    const FLUSH_AT_BIT_4: &str = r#"(block $up
          (loop $l
            (br_if $up (i32.and (i32.load (i32.const 1024)) (i32.const 16)))
            (drop (call $yield))
            (br $l)))
        (if (call $req (i32.const 2) (i64.const 0) (i64.const 0) (i64.const 0))
          (then (call $exit (i32.const 11))))"#;

    /// Runs `start` with a 4 KiB file disk while another thread syncs with `timeout`; stops the
    /// machine with code 0 after the sync. The exit, the log and the sync's answer.
    fn run_with_a_sync(
        start: &str,
        timeout: Duration,
    ) -> (Exit, String, Result<Duration, SyncEnd>) {
        let k = block_kernel_with(&format!("{YIELD} {SYNC_IMPORTS}"), start);
        let dir = TempDir::new();
        let img = disk_file(&dir, "d.img", vec![0; 4096]);
        let control = Control::new();
        let syncer = thread::spawn({
            let c = control.clone();
            move || {
                let r = match c.wait_started() {
                    true => c.sync(timeout),
                    false => Err(SyncEnd::Stopped),
                };
                c.stop(Exit {
                    code: 0,
                    reason: "synced".into(),
                });
                r
            }
        });
        let (tx, rx) = std::sync::mpsc::channel();
        thread::spawn(move || {
            let disk = disk_arg(&img, false);
            let _ = tx.send(run_with(&k, control, Box::new(io::sink()), |o, _| {
                o.disks = vec![disk]
            }));
        });
        let (exit, log) = rx
            .recv_timeout(Duration::from_secs(10))
            .expect("the kernel did not end within 10 s");
        (exit, log, syncer.join().unwrap())
    }

    #[test]
    fn a_kernel_that_reports_its_syncs_answers_at_their_end() {
        // A FLUSH before the sync begins, 50 yields, then the sync with its own FLUSH.
        let start = format!(
            r#"{FLUSH_AT_BIT_4}
               (i32.store (i32.const 0x1c00) (i32.const 50))
               (loop $wait
                 (drop (call $yield))
                 (i32.store (i32.const 0x1c00) (i32.sub (i32.load (i32.const 0x1c00)) (i32.const 1)))
                 (br_if $wait (i32.load (i32.const 0x1c00))))
               (call $begin)
               (if (call $req (i32.const 2) (i64.const 0) (i64.const 0) (i64.const 0))
                 (then (call $exit (i32.const 12))))
               (call $end)
               (call $exit (i32.const 0))"#
        );
        let (exit, log, r) = run_with_a_sync(&start, Duration::from_secs(5));
        assert_eq!((exit.code, log.as_str()), (0, ""), "{exit:?}");
        assert!(
            r.as_ref().is_ok_and(|d| *d < Duration::from_secs(5)),
            "{r:?}"
        );
    }

    #[test]
    fn a_flush_before_a_reported_sync_begins_does_not_answer_it() {
        let start = format!("{FLUSH_AT_BIT_4} (loop $idle (drop (call $yield)) (br $idle))");
        let (exit, log, r) = run_with_a_sync(&start, Duration::from_millis(500));
        assert_eq!(r, Err(SyncEnd::Timeout));
        assert_eq!((exit.code, log.as_str()), (0, ""), "{exit:?}");
    }

    /// A tiny kernel for a JIT budget of 1: compiles `f(a) = a + 2` into slot 1, expects a refusal
    /// for slot 2, calls both slots, frees slot 1. Exits 0, or with the number of the failed step.
    fn jit_kernel() -> Vec<u8> {
        jit_kernel_then("(call $exit (i32.const 0))")
    }

    /// `jit_kernel`, but `tail` runs after the steps.
    fn jit_kernel_then(tail: &str) -> Vec<u8> {
        let module = wat(r#"(module
              (import "env" "memory" (memory 0))
              (import "env" "table" (table 0 funcref))
              (func (export "f") (param i64 i64 i64 i64) (result i64)
                (i64.add (local.get 0) (i64.const 2))))"#);
        let bytes: String = module.iter().map(|b| format!("\\{b:02x}")).collect();
        let len = module.len();
        let call = |slot: u32| {
            format!(
                "(call_indirect (type $f) (i64.const 40) (i64.const 0) (i64.const 0) (i64.const 0) (i32.const {slot}))"
            )
        };
        let compile = |slot: u32| {
            format!(
                "(call $compile (i64.const 2048) (i64.const {len}) (i32.const {slot}) (i32.const 0))"
            )
        };
        let step =
            |n: u32, ok: String| format!("(if (i32.eqz {ok}) (then (call $exit (i32.const {n}))))");
        let steps = [
            step(
                11,
                "(i32.eq (i32.and (call $caps) (i32.const 51)) (i32.const 51))".into(),
            ),
            step(12, format!("(i32.eqz {})", compile(1))),
            step(13, format!("(i64.eq {} (i64.const 42))", call(1))),
            step(14, format!("(i32.eq {} (i32.const -1))", compile(2))),
            step(15, format!("(i64.eq {} (i64.const 1))", call(2))),
            "(call $free (i32.const 1))".to_string(),
            step(16, format!("(i64.eq {} (i64.const 1))", call(1))),
        ]
        .join("\n");
        wat(&format!(
            r#"(module
              (type $f (func (param i64 i64 i64 i64) (result i64)))
              (import "env" "memory" (memory 1 65536))
              (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
              (import "unkernel" "kw_host_jit_caps" (func $caps (result i32)))
              (import "unkernel" "kw_host_jit_compile" (func $compile (param i64 i64 i32 i32) (result i32)))
              (import "unkernel" "kw_host_jit_free" (func $free (param i32)))
              {YIELD}
              (table (export "__indirect_function_table") 4 funcref)
              (func $stub (type $f) (i64.const 1))
              (elem (i32.const 1) func $stub $stub)
              (global (export "wasm_host_irqs") i32 (i32.const 1024))
              (global (export "_end") i32 (i32.const 4096))
              (data (i32.const 2048) "{bytes}")
              (func (export "ret_from_fork") (param i64 i64) unreachable)
              (func (export "_start") {steps} {tail}))"#
        ))
    }

    #[test]
    fn the_budget_line_is_logged_before_the_cpu_stops() {
        // Budget 1, two compiles, then sched_yield until a stop: the line must come before the stop.
        let wasm = jit_kernel_then("(loop $l (drop (call $yield)) (br $l))");
        let (control, log) = (Control::new(), Sink::default());
        let runner = thread::spawn({
            let (control, log) = (control.clone(), log.clone());
            move || {
                let dir = TempDir::new();
                let kernel = dir.0.join("kernel.wasm");
                fs::write(&kernel, &wasm).unwrap();
                let mut opts = options(kernel, &dir.cache());
                opts.jit_budget = Some(1);
                run(&opts, control, Box::new(io::sink()), Box::new(log))
            }
        });
        let t = Instant::now();
        while !log.text().contains("JIT budget") && t.elapsed() < Duration::from_secs(10) {
            thread::sleep(Duration::from_millis(10));
        }
        let before_stop = log.text();
        control.stop(Exit {
            code: 124,
            reason: "timeout after 1s".into(),
        });
        let exit = runner.join().unwrap();
        assert_eq!(exit.code, 124, "{exit:?}");
        assert_eq!(
            before_stop,
            "[host] JIT budget used up (1 modules): new code runs on the interpreter\n",
            "the log at the end: {:?}",
            log.text()
        );
    }

    #[test]
    fn a_tiny_kernel_runs_jit_code_until_the_budget_is_used_up() {
        // With a budget of 1 the second compile is refused, and that kernel expects it.
        let r = run_wasm(&jit_kernel(), |o| (o.stats, o.jit_budget) = (true, Some(1)));
        assert_eq!(r.exit.code, 0, "{r:?}");
        let lines: Vec<&str> = r.log.lines().collect();
        assert_eq!(lines.len(), 3, "{r:?}");
        assert_eq!(
            lines[0],
            "[host] JIT budget used up (1 modules): new code runs on the interpreter"
        );
        assert!(
            lines[2].starts_with("[host] jit: 1 compiled, 0 live (max 1), 1 freed, 0 failed, ")
                && lines[2].ends_with("; 1 refused"),
            "{r:?}"
        );
        // With the default budget the second compile works: step 14 fails.
        assert_eq!(run_wasm(&jit_kernel(), |_| {}).exit.code, 14);
        // Without the JIT the kernel gets caps 0: step 11 fails, and nothing is compiled.
        let r = run_wasm(&jit_kernel(), |o| (o.stats, o.jit) = (true, false));
        assert_eq!(r.exit.code, 11, "{r:?}");
        assert!(r.log.ends_with("[host] jit: off\n"), "{r:?}");
    }

    #[test]
    fn boots_the_real_kernel_to_the_shell_without_the_jit() {
        let Some(log) = boot_the_real_kernel_to_the_shell(false) else {
            return;
        };
        assert!(log.contains("[host] jit: off\n"), "{log}");
    }

    #[test]
    fn boots_the_real_kernel_to_the_shell_with_the_jit() {
        let Some(log) = boot_the_real_kernel_to_the_shell(true) else {
            return;
        };
        let jit = log.lines().find(|l| l.starts_with("[host] jit: "));
        let jit = jit.unwrap_or_else(|| panic!("no jit line: {log}"));
        let compiled: u64 = jit["[host] jit: ".len()..]
            .split(' ')
            .next()
            .and_then(|n| n.parse().ok())
            .unwrap_or_else(|| panic!("no compiled count: {jit}"));
        assert!(compiled > 0, "{jit}");
        assert!(
            jit.contains(" freed, 0 failed, ") && jit.contains("; 0 refused"),
            "{jit}"
        );
    }

    /// Boots the kernel named by `UNKERNEL_TEST_KERNEL`, runs `echo` in its shell and powers
    /// off. Returns the log, or None without that variable.
    fn boot_the_real_kernel_to_the_shell(jit: bool) -> Option<String> {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return None;
        };
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(k.into()),
            jit,
            stats: true,
            cache_dir: Some(dir.cache()),
            ..Options::default()
        };
        let r = in_the_shell(&opts, "echo ok-$((6*7))\n", "ok-42");
        assert!(r.out.contains("ok-42"));
        assert_eq!(r.exit.code, 0, "{:?}", r.exit);
        assert!(!r.log.contains("unknown import"), "{}", r.log);
        Some(r.log)
    }

    /// Runs `opts` and types `line` every 500 ms until `until` is in the output, then
    /// `poweroff -f`; stops the machine after 60 s.
    fn in_the_shell(opts: &Options, line: &str, until: &str) -> Run {
        in_the_shell_for(opts, line, until, Duration::from_secs(60))
    }

    /// `in_the_shell`, but stops the machine after `give_up`.
    fn in_the_shell_for(opts: &Options, line: &str, until: &str, give_up: Duration) -> Run {
        let control = Control::new();
        let out = Sink {
            echo: true,
            ..Sink::default()
        };
        let done = Arc::new(AtomicBool::new(false));
        let helper = thread::spawn({
            let (control, out, done) = (control.clone(), out.clone(), done.clone());
            let (line, until) = (line.to_string(), until.to_string());
            move || {
                let t = Instant::now();
                while !done.load(Ordering::Relaxed) {
                    if out.text().contains(&until) {
                        control.push_input(b"poweroff -f\n");
                        return;
                    }
                    if t.elapsed() > give_up {
                        control.stop(Exit {
                            code: 124,
                            reason: format!("the test gave up after {give_up:?}"),
                        });
                        return;
                    }
                    control.push_input(line.as_bytes());
                    thread::sleep(Duration::from_millis(500));
                }
            }
        });
        let log = Sink::default();
        let exit = run(opts, control, Box::new(out.clone()), Box::new(log.clone()));
        done.store(true, Ordering::Relaxed);
        helper.join().unwrap();
        let (out, log) = (out.text(), log.text());
        eprintln!("\n[test] log:\n{log}[test] exit: {exit:?}");
        Run { exit, out, log }
    }

    /// The kernel and the image folder that the test variables name; without them, the skip
    /// line.
    fn kernel_and_images() -> Option<(PathBuf, PathBuf)> {
        let var = std::env::var_os;
        let (Some(k), Some(images)) = (var("UNKERNEL_TEST_KERNEL"), var("UNKERNEL_TEST_IMAGES"))
        else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL and UNKERNEL_TEST_IMAGES");
            return None;
        };
        Some((k.into(), images.into()))
    }

    /// The kernel and the `ro.ext4` that the test variables name; without them, the skip line.
    fn kernel_and_ro_ext4() -> Option<(PathBuf, PathBuf)> {
        kernel_and_images().map(|(k, images)| (k, images.join("ro.ext4")))
    }

    /// Boots with `ro_ext4` as the read-only /dev/wda, mounts it, reads its file and fails to
    /// write one.
    fn mount_ro_ext4(kernel: PathBuf, ro_ext4: DiskArg) {
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(kernel),
            cache_dir: Some(dir.cache()),
            disks: vec![ro_ext4],
            ..Options::default()
        };
        // Typed again every 500 ms: mount only once.
        let typed = "grep -q ' /mnt ' /proc/mounts || mount /dev/wda /mnt; cat /mnt/hello; touch /mnt/x; echo done-$((6*7))\n";
        let r = in_the_shell(&opts, typed, "done-42");
        // ro.ext4 holds one file, hello, with "hi".
        assert!(r.out.lines().any(|l| l.trim_end() == "hi"), "{r:?}");
        assert!(
            r.out.contains("touch: /mnt/x: Read-only file system"),
            "{r:?}"
        );
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert_clean_log(&r.log);
    }

    #[test]
    fn a_read_only_disk_mounts_and_refuses_writes() {
        if let Some((kernel, image)) = kernel_and_ro_ext4() {
            mount_ro_ext4(kernel, disk_arg(&image, true));
        }
    }

    #[test]
    fn a_read_only_url_disk_mounts_and_refuses_writes() {
        let Some((kernel, image)) = kernel_and_ro_ext4() else {
            return;
        };
        let s = Server::new(fs::read(image).unwrap(), &[]);
        mount_ro_ext4(kernel, url_arg(&s, true));
        // The mount read past the first chunk, and every request was a Range answered with 206.
        let log = s.log();
        assert!(log.len() > 1, "{log:?}");
        let ranged =
            |e: &testhttp::Entry| e.method == "GET" && e.range.is_some() && e.status == 206;
        assert!(log.iter().all(ranged), "{log:?}");
    }

    /// No unknown import and no failed disk request in the host's log.
    fn assert_clean_log(log: &str) {
        assert!(!log.contains("unknown import"), "{log}");
        assert!(!log.contains("[host] block: wd"), "{log}");
    }

    #[test]
    fn boots_alpine_from_a_file() {
        boots_a_distro_from_a_file("alpine.erofs", 120);
    }

    #[test]
    fn boots_debian_from_a_file() {
        boots_a_distro_from_a_file("debian.erofs", 300);
    }

    #[test]
    fn boots_alpine_from_a_url() {
        // Its header asks for the whole image: the probe, one GET without a range, nothing after.
        let Some((log, _)) = boots_a_distro_from_a_url("alpine.erofs", 120) else {
            return;
        };
        let seen: Vec<_> = log.iter().map(|e| (e.range, e.status)).collect();
        assert_eq!(seen, [(Some((0, 256 << 10)), 206), (None, 200)]);
    }

    #[test]
    fn boots_debian_from_a_url() {
        // Its header asks for 4 MiB and a warm set: range requests only, less than the image.
        let Some((log, size)) = boots_a_distro_from_a_url("debian.erofs", 300) else {
            return;
        };
        assert!(
            log.iter().all(|e| e.range.is_some() && e.status == 206),
            "{log:?}"
        );
        assert_eq!(log[1].range, Some((256 << 10, 4 << 20)));
        let fetched: u64 = log.iter().filter_map(|e| e.range).map(|(a, b)| b - a).sum();
        assert!(fetched < size, "{fetched} of {size}");
    }

    /// Boots the image `file` of `UNKERNEL_TEST_IMAGES` on the bundle and runs `echo` in its
    /// shell; the test gives up after `secs`.
    fn boots_a_distro_from_a_file(file: &str, secs: u64) {
        if let Some((kernel, images)) = kernel_and_images() {
            boot_a_distro(kernel, Distro::file(images.join(file)), secs);
        }
    }

    /// `boots_a_distro_from_a_file` with the image served over HTTP: the server's log and the
    /// image's size.
    fn boots_a_distro_from_a_url(file: &str, secs: u64) -> Option<(Vec<testhttp::Entry>, u64)> {
        let (kernel, images) = kernel_and_images()?;
        let image = fs::read(images.join(file)).unwrap();
        let size = image.len() as u64;
        let s = Server::new(image, &[]);
        boot_a_distro(kernel, Distro::Url(s.url()), secs);
        Some((s.log(), size))
    }

    fn boot_a_distro(kernel: PathBuf, distro: Distro, secs: u64) {
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(kernel),
            cache_dir: Some(dir.cache()),
            distro,
            ..Options::default()
        };
        let give_up = Duration::from_secs(secs);
        let r = in_the_shell_for(&opts, "echo ok-$((6*7))\n", "ok-42", give_up);
        assert!(r.out.contains("ok-42"), "{r:?}");
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert_clean_log(&r.log);
    }

    #[test]
    fn the_data_disk_keeps_a_file_across_runs() {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return;
        };
        let dir = TempDir::new();
        let f = dir.0.join("d.img");
        let opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            cwd: dir.0.clone(),
            data: Some(data_arg(&f)),
            ..Options::default()
        };
        let typed = "echo kept-$((6*7)) > /data/k; sync; echo synced-$((6*7))\n";
        let r = in_the_shell(&opts, typed, "synced-42");
        assert_eq!(r.exit.code, 0, "{r:?}");
        let created = format!(
            "[host] data disk: created {} (4096 MiB) from the bundled template\n",
            f.display()
        );
        let attached = format!("[host] data disk: {} is /dev/wda\n", f.display());
        assert!(
            r.log.contains(&created) && r.log.contains(&attached),
            "{r:?}"
        );
        assert_clean_log(&r.log);
        let r = in_the_shell(&opts, "cat /data/k\n", "kept-42");
        assert!(r.out.lines().any(|l| l.trim_end() == "kept-42"), "{r:?}");
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert!(
            !r.log.contains("created") && r.log.contains(&attached),
            "{r:?}"
        );
        assert_clean_log(&r.log);
    }

    #[test]
    fn snapshot_writes_are_gone_next_run() {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return;
        };
        let dir = TempDir::new();
        let f = dir.0.join("d.img");
        let mut opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            cwd: dir.0.clone(),
            data: Some(data_arg(&f)),
            ..Options::default()
        };
        // Makes the file from the bundled template.
        let r = in_the_shell(&opts, "echo made-$((6*7))\n", "made-42");
        assert_eq!(r.exit.code, 0, "{r:?}");
        let sha = || sha2::Sha256::digest(fs::read(&f).unwrap());
        let before = sha();
        opts.snapshot = true;
        let typed = "echo gone > /data/s; sync; echo synced-$((6*7))\n";
        let r = in_the_shell(&opts, typed, "synced-42");
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert_clean_log(&r.log);
        assert_eq!(sha(), before);
        opts.snapshot = false;
        let r = in_the_shell(&opts, "ls /data/s\n", "No such file");
        assert!(r.out.contains("No such file"), "{r:?}");
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert_clean_log(&r.log);
    }

    /// The base shell of the kernel `UNKERNEL_TEST_KERNEL` names, with the network `net`;
    /// `line` is typed as `in_the_shell` does. None without that variable.
    fn in_the_net_shell(net: Option<Net>, line: &str, until: &str) -> Option<Run> {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return None;
        };
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            net,
            ..Options::default()
        };
        let r = in_the_shell(&opts, line, until);
        assert_eq!(r.exit.code, 0, "{r:?}");
        assert_clean_log(&r.log);
        assert!(!r.log.contains("[host] net:"), "{r:?}");
        Some(r)
    }

    /// The CLI's network: direct, 10.0.2.2 the host's loopback.
    fn cli_net() -> Option<Net> {
        Some(Net::cli(NetBackendKind::Direct, None))
    }

    #[test]
    fn the_guest_gets_a_lease_and_fetches_from_the_host() {
        let s = Server::files(
            vec![("hello".into(), b"hello from the host\n".to_vec())],
            &[],
        );
        let origin = s.origin();
        let port = origin.rsplit(':').next().unwrap();
        let line = format!(
            "/usr/lib/kw/net wait; ip -4 addr show eth0; wget -q -O - http://10.0.2.2:{port}/hello && echo fetch-ok-$((6*7))\n"
        );
        let Some(r) = in_the_net_shell(cli_net(), &line, "fetch-ok-42") else {
            return;
        };
        for want in ["inet 10.0.2.15/24", "hello from the host", "fetch-ok-42"] {
            assert!(r.out.contains(want), "{want}: {r:?}");
        }
        let log = s.log();
        assert!(
            log.iter().any(|e| e.path == "/hello" && e.status == 200),
            "{log:?}"
        );
    }

    #[test]
    fn the_guest_resolves_localhost() {
        let line = "/usr/lib/kw/net wait; nslookup localhost 10.0.2.3; echo ns-$((6*7))\n";
        let Some(r) = in_the_net_shell(cli_net(), line, "ns-42") else {
            return;
        };
        assert!(r.out.contains("Address: 127.0.0.1"), "{r:?}");
    }

    #[test]
    fn the_guest_gets_a_udp_echo() {
        let echo = nettest::UdpEcho::new();
        let line = format!(
            "/usr/lib/kw/net wait; echo udp-$((6*7)) | nc -u -w 2 10.0.2.2 {}\n",
            echo.port
        );
        let Some(r) = in_the_net_shell(cli_net(), &line, "udp-42") else {
            return;
        };
        assert!(r.out.lines().any(|l| l.trim_end() == "udp-42"), "{r:?}");
    }

    /// The seconds of a busybox `time` line, `real\t0m 0.00s`.
    fn real_seconds(line: &str) -> Option<f64> {
        let t = line.trim_end().strip_prefix("real\t")?;
        let (m, s) = t.split_once("m ")?;
        Some(m.parse::<f64>().ok()? * 60.0 + s.strip_suffix('s')?.parse::<f64>().ok()?)
    }

    #[test]
    fn a_refused_port_fails_at_once() {
        let (port, _held) = nettest::refused_tcp_port();
        let line = format!(
            "/usr/lib/kw/net wait; time wget -q -O - http://10.0.2.2:{port}/; echo rc=$?\n"
        );
        let Some(r) = in_the_net_shell(cli_net(), &line, "rc=1") else {
            return;
        };
        assert!(r.out.contains("Connection refused"), "{r:?}");
        let times: Vec<f64> = r.out.lines().filter_map(real_seconds).collect();
        assert!(!times.is_empty(), "{r:?}");
        assert!(times.iter().all(|&t| t < 2.0), "{times:?}");
        let line = format!("[net] tcp connect 10.0.2.2:{port}: ");
        assert!(r.log.contains(&line), "{r:?}");
    }

    #[test]
    fn no_net_means_no_eth0() {
        let line = "ls /sys/class/net | cat; echo n6-$((6*7))\n";
        let Some(r) = in_the_net_shell(None, line, "n6-42") else {
            return;
        };
        assert!(r.out.lines().any(|l| l.trim_end() == "lo"), "{r:?}");
        assert!(!r.out.contains("eth0"), "{r:?}");
        assert!(r.out.contains("kwnet: no host network"), "{r:?}");
    }

    #[test]
    fn the_real_kernel_gets_a_reset_from_a_port_nobody_listens_on() {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return;
        };
        let dir = TempDir::new();
        // The console echoes the typed line: rc-42 shows only once the connect has returned.
        let line = "kwbox vsock connect 9 </dev/null; echo rc-$((6*7))\n";
        let rows = [
            (Some(Vsock::closed()), "Connection reset by peer"),
            (None, "No such device"),
        ];
        for (vsock, want) in rows {
            let opts = Options {
                kernel: Some(PathBuf::from(&k)),
                cache_dir: Some(dir.cache()),
                vsock,
                ..Options::default()
            };
            let r = in_the_shell(&opts, line, "rc-42");
            assert_eq!(r.exit.code, 0, "{r:?}");
            assert!(r.out.contains(want), "{want}: {r:?}");
            assert_clean_log(&r.log);
        }
    }

    #[test]
    fn the_guest_fetches_through_wisp() {
        let s = Server::files(
            vec![(String::new(), b"hello from the host\n".to_vec())],
            &[],
        );
        let origin = s.origin();
        let port = origin.rsplit(':').next().unwrap();
        let wisp = WispServer::start(Mode::Proxy);
        let net = Some(Net::cli(NetBackendKind::Wisp(wisp.url.clone()), None));
        // localhost is a name the Wisp server resolves: 127.0.0.1 is never remote.
        let line = format!(
            "/usr/lib/kw/net wait; wget -q -O - http://localhost:{port}/ && echo wisp-ok-$((6*7))\n"
        );
        let Some(r) = in_the_net_shell(net, &line, "wisp-ok-42") else {
            return;
        };
        assert!(r.out.contains("hello from the host"), "{r:?}");
        let connected = format!("[net] wisp connected: {}", wisp.url);
        assert!(r.log.contains(&connected), "{r:?}");
        let hosts = wisp.hosts();
        assert!(hosts.contains(&format!("localhost:{port}")), "{hosts:?}");
        assert!(s.log().iter().any(|e| e.path == "/" && e.status == 200));
    }

    #[test]
    fn poweroff_with_open_connections_closes_them() {
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = l.local_addr().unwrap().port();
        let (tx, rx) = std::sync::mpsc::channel();
        thread::spawn(move || {
            let Ok((mut c, _)) = l.accept() else {
                return;
            };
            let accepted = Instant::now();
            let mut b = [0u8; 4096];
            // Never answers: reads to the end.
            let eof = loop {
                match io::Read::read(&mut c, &mut b) {
                    Ok(0) => break true,
                    Ok(_) => {}
                    Err(_) => break false,
                }
            };
            let _ = tx.send((accepted, Instant::now(), eof));
        });
        // Typed again every 500 ms: one nc only, its stdin a pipe that stays open.
        let line = format!(
            "/usr/lib/kw/net wait; [ -e /tmp/nc ] || {{ touch /tmp/nc; sleep 600 | nc 10.0.2.2 {port} & }}; sleep 1; echo nc-$((6*7))\n"
        );
        let Some(_) = in_the_net_shell(cli_net(), &line, "nc-42") else {
            return;
        };
        let returned = Instant::now();
        let got = rx.recv_timeout(Duration::from_secs(1));
        let (accepted, ended, eof) = got.expect("no end within 1 s of the return");
        assert!(eof, "a reset, not an end");
        assert!(ended <= returned + Duration::from_secs(1));
        let open = ended.duration_since(accepted);
        assert!(open >= Duration::from_secs(1), "closed after {open:?}");
    }
}
