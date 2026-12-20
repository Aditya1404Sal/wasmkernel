// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! What one CPU owns: its Store with the kernel instance and the task stacks, and its imports.
//! The imports come in three sets: those of every CPU, the SMP ones, and those of CPU 0 only,
//! which another CPU gets as fatal stubs.

use std::cell::UnsafeCell;
use std::fmt;
use std::future::Future;
use std::io;
use std::pin::pin;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::task::{Context, Poll, Waker};
use std::time::Instant;

use serde_json::Value;

use wasmkernel_lane::contract::{self, WKCPU_VERSION};
use wasmkernel_lane::{Kicker, Lane, LaneCpu, LaneOptions, RUN_FATAL};
use wasmtime::{
    Caller, Engine, Instance, Linker, Memory, MemoryType, Module, SharedMemory, Store, Val,
    WasmBacktrace,
};

use crate::block::{BlockHost, BlockStats, IRQ_BLOCK};
use crate::console::{Control, Exit};
use crate::cycle::{self, Cycle};
use crate::devices::{self, HasMemory};
use crate::disk::Completions;
use crate::jit::{self, HasJit, JitHost, JitStats};
use crate::load;
use crate::machine::{self, CpuEngine, LaneSlot, Shared};
use crate::mem::{GuestMem, Ram};
use crate::net::{IRQ_NET, NetDevice, NetStats};
use crate::shm::{IRQ_SHM, ShmDevice};
use crate::smp::{self, Smp};
use crate::snapshot::{self, DeviceStates, MemImage, Snapshot};
use crate::tasks::{self, HasSwitch, HostError, MAX_DROPS, Stop, SwitchState, Tasks, TooManyTasks};
use crate::vsock::{IRQ_VSOCK, VsockDevice, VsockDeviceStats};
use crate::wasi::{self, WasiState};

const W: &str = "wasi_snapshot_preview1";
const U: &str = "unkernel";
/// Bit 1 of `wasm_host_irqs`: console input or a resize (`.agents/kernel.md`, IRQs and time).
const IRQ_CONSOLE: u32 = 1 << 1;
/// Bit 4: the host asks the kernel to sync (`js/core/kernel.ts` IRQ_SYNC); the kernel clears it.
const IRQ_SYNC: u32 = 1 << 4;
/// The `proc_exit` code of a kernel panic (`js/core/wasi.ts` EXIT_PANIC).
pub(crate) const EXIT_PANIC: i32 = 253;
// Linux errnos of the device imports' answers in discard mode.
const EIO: i32 = 5;
const EAGAIN: i32 = 11;
const ENODEV: i32 = 19;
const ENOSYS: i32 = 38;

/// The error an import returns to end the machine. The exit is already recorded in `Shared`.
#[derive(Debug)]
pub(crate) struct ExitNow;

impl fmt::Display for ExitNow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the machine has exited")
    }
}

impl std::error::Error for ExitNow {}

/// The data of one CPU's Store.
pub(crate) struct HostState {
    pub switch: SwitchState,
    pub wasi: WasiState,
    pub shared: Arc<Shared>,
    pub memory: Option<Ram>,
    pub jit: JitHost,
    pub yields: u64,
    /// The address of `wasm_host_irqs`, once the instance exists.
    pub irqs: Option<u64>,
    pub block: BlockHost,
    pub net: NetDevice,
    pub vsock: VsockDevice,
    pub shm: ShmDevice,
    /// This CPU's number; 0 is the CPU that owns the devices.
    pub cpu: u32,
    /// The address of `__wasm_init_memory_flag`, 0 without that export.
    pub init_flag: u64,
    /// The other CPUs, on a machine of more than one.
    pub smp: Option<Arc<Smp>>,
    /// The machine's exit, when this CPU recorded it.
    pub recorded: Option<Exit>,
    /// CPU 0's snapshot cycle.
    pub cycle: Cycle,
    /// The kernel exports `kw_resume`, so a snapshot of it can be restored.
    pub can_resume: bool,
    /// This CPU's part of the native lane, made at its first lane call (L1).
    pub lane: Option<CpuLane>,
}

/// One CPU's lane engine, the lane's kicker, and the memory the lane maps, which it outlives.
pub(crate) struct CpuLane {
    cpu: LaneCpu,
    kicker: Kicker,
    /// Dropped after `cpu`: a Lane never outlives the memory it maps.
    _memory: SharedMemory,
}

// SAFETY: it lives in its CPU's HostState, and that Store is made, used and dropped on the CPU's
// thread (T1), so the LaneCpu never leaves it (L1); wasmtime asks Send of every Store's data.
unsafe impl Send for CpuLane {}

/// The base and length of `memory`, for the lane's stage 2.
pub(crate) fn lane_memory(memory: &SharedMemory) -> (*mut u8, usize) {
    let bytes = memory.data();
    (UnsafeCell::raw_get(bytes.as_ptr()), bytes.len())
}

impl HasSwitch for HostState {
    fn switch(&mut self) -> &mut SwitchState {
        &mut self.switch
    }

    fn before_switch(&mut self) -> wasmtime::Result<()> {
        self.check_stop()
    }

    fn first_let_go(&mut self) {
        self.shared.log_line(&format!(
            "[host] CPU {}: more than {MAX_DROPS} stack drops before one switch; the others keep \
             their stacks until their tasks start afresh",
            self.cpu
        ));
    }
}

impl HasMemory for HostState {
    fn memory(&self) -> Option<&Ram> {
        self.memory.as_ref()
    }
}

impl HasJit for HostState {
    fn jit(&mut self) -> &mut JitHost {
        &mut self.jit
    }

    fn discarding(&self) -> bool {
        HostState::discarding(self)
    }
}

impl HostState {
    /// Writes the JIT's held lines to the log: the JIT's imports cannot reach it. Another CPU's
    /// lines start with `CPU N: `, as `js/core/cpu.ts` posts them.
    fn write_jit_log(&mut self) {
        for line in self.jit.take_log() {
            match self.cpu {
                0 => self.shared.log_line(&line),
                n => self.shared.log_line(&format!("CPU {n}: {line}")),
            }
        }
    }

    /// A stop point (`.agents/rust.md`, Loading, imports, exit): ends the machine when a stop
    /// was requested, and this CPU once the machine is ending. Two loads unless it ends.
    fn check_stop(&self) -> wasmtime::Result<()> {
        let control = &self.shared.control;
        if control.stopping() {
            if let Some(stop) = control.stop_requested() {
                self.shared.exit_once(stop);
            }
            return Err(ExitNow.into());
        }
        if self.discarding() || self.smp.as_ref().is_some_and(|s| s.ending()) {
            return Err(ExitNow.into());
        }
        Ok(())
    }

    /// Past a snapshot's copy the machine does not run beyond (`Shared::discard`): the imports
    /// give inert answers until this CPU's next stop point ends it.
    pub(crate) fn discarding(&self) -> bool {
        self.shared.discard.load(Ordering::Relaxed)
    }

    /// Records `exit` as the machine's exit (`record`), and remembers it when it is.
    pub(crate) fn end_with(&mut self, exit: Exit) {
        if record(&self.shared, exit.clone()) {
            self.recorded = Some(exit);
        }
    }

    /// Ends the machine with 255 and `why`, with Node's `[host] fatal:` line; nothing past a
    /// snapshot's copy (D3.4).
    pub(crate) fn fatal(&mut self, why: String) {
        if self.discarding() {
            return;
        }
        self.shared.log_line(&format!("[host] fatal: {why}"));
        self.end_with(Exit {
            code: 255,
            reason: why,
        });
    }
}

/// Records `exit` as the machine's exit, unless an exit or a stop request came before it; true
/// when `exit` is the machine's exit.
pub(crate) fn record(shared: &Shared, exit: Exit) -> bool {
    if let Some(stop) = shared.control.stop_requested() {
        shared.exit_once(stop);
    }
    shared.exit_once(exit)
}

/// A panic's text: its `&str` or `String` payload.
pub(crate) fn panic_text(payload: &(dyn std::any::Any + Send)) -> String {
    match (
        payload.downcast_ref::<&str>(),
        payload.downcast_ref::<String>(),
    ) {
        (Some(s), _) => (*s).to_string(),
        (_, Some(s)) => s.clone(),
        _ => "a panic without text".into(),
    }
}

/// The guest memory and the Store data. Before the memory exists every access is a fault.
pub(crate) fn guest<'a>(c: &'a mut Caller<'_, HostState>) -> (GuestMem<'a>, &'a mut HostState) {
    let (base, len) = match &c.data().memory {
        Some(Ram::Plain(m)) => {
            let m = *m;
            let (bytes, h) = m.data_and_store_mut(c);
            return (GuestMem::new(bytes), h);
        }
        Some(Ram::Shared(m)) => {
            let bytes = m.data();
            (UnsafeCell::raw_get(bytes.as_ptr()), bytes.len())
        }
        None => return (GuestMem::new(Default::default()), c.data_mut()),
    };
    // SAFETY: the Store keeps the shared memory (set at boot, imported by the instance), which
    // never moves, for 'a; other CPUs keep off an import's bytes (the second known gap).
    (unsafe { GuestMem::from_raw(base, len) }, c.data_mut())
}

/// CPU 0's device interrupts, from an import: console, block, network, vsock and shm (its copy
/// jobs run here) once per new batch, the sync bit as a sync asks, and a snapshot request.
fn device_irqs(c: &mut Caller<'_, HostState>) {
    if c.data().cpu != 0 || c.data().discarding() {
        return;
    }
    cycle::raise(c);
    let (mut m, h) = guest(c);
    let ctl = &h.shared.control;
    let (mut bits, mut clear) = (0, 0);
    if ctl.take_resize() || ctl.input_ready() {
        bits |= IRQ_CONSOLE;
    }
    if h.block.ready() {
        bits |= IRQ_BLOCK;
    }
    if h.net.take_irq() {
        bits |= IRQ_NET;
    }
    if h.vsock.take_irq() {
        bits |= IRQ_VSOCK;
    }
    if h.shm.serve(&mut m) {
        bits |= IRQ_SHM;
    }
    match ctl.take_sync_irq() {
        Some(true) => bits |= IRQ_SYNC,
        Some(false) => clear |= IRQ_SYNC,
        None => {}
    }
    set_irqs(&m, h.irqs, bits, clear);
}

/// Sets `bits` and clears `clear` in the interrupt word at `at`, atomically: other CPUs set
/// their IPI bits in the same word.
pub(crate) fn set_irqs(m: &GuestMem, at: Option<u64>, bits: u32, clear: u32) {
    let Some(at) = at else { return };
    if bits != 0 {
        let _ = m.or_u32(at, bits);
    }
    if clear != 0 {
        let _ = m.and_u32(at, !clear);
    }
}

/// The SMP imports of a kernel built with CONFIG_SMP, on every CPU: the init flag's address, the
/// CPU count, and CPU 0's start of another CPU (-ENOSYS on the others, as in `js/core/cpu.ts`).
fn add_smp_imports(linker: &mut Linker<HostState>) -> wasmtime::Result<()> {
    linker.func_wrap(U, "wasm_init_flag", |c: Caller<'_, HostState>| {
        c.data().init_flag as i64
    })?;
    linker.func_wrap(U, "wasm_cpu_count", |c: Caller<'_, HostState>| {
        c.data().smp.as_ref().map_or(1, |s| s.cpus() as i32)
    })?;
    linker.func_wrap(
        U,
        "wasm_cpu_start",
        |mut c: Caller<'_, HostState>, cpu: i32, idle: i64| {
            let (m, h) = guest(&mut c);
            match &h.smp {
                Some(smp) if h.cpu == 0 => smp.start(&m, cpu, idle),
                _ => -38,
            }
        },
    )?;
    tasks::add_stack_drop_import(linker)
}

/// `Options::panic_on_yield`: that CPU's `sched_yield` panics once every CPU runs.
#[cfg(test)]
fn panic_on_yield(h: &HostState) {
    let every_cpu = h.smp.as_ref().is_none_or(|s| s.all_started());
    if h.shared.panic_on_yield == Some(h.cpu) && every_cpu {
        panic!("test panic");
    }
}

/// Clocks, random, console output, yield, exit, the task switch, the JIT and the stack dump.
fn add_every_cpu_imports(linker: &mut Linker<HostState>) -> wasmtime::Result<()> {
    linker.func_wrap(
        W,
        "clock_time_get",
        |mut c: Caller<'_, HostState>,
         id: i32,
         _precision: i64,
         out: i32|
         -> wasmtime::Result<i32> {
            // The other CPUs read the clock between their waits: a stop point there (D3.8).
            if c.data().cpu != 0 {
                c.data().check_stop()?;
            }
            let (mut m, h) = guest(&mut c);
            let r = wasi::clock_time_get(&mut m, &h.wasi, id as u32, out as u32);
            if h.cpu != 0 || h.discarding() {
                return Ok(r);
            }
            // The kernel reads the clock at every slice end, before it looks at its bits (M4).
            if h.vsock.hook_pending() && h.vsock.take_irq() {
                set_irqs(&m, h.irqs, IRQ_VSOCK, 0);
            }
            if h.shm.hook_pending() && h.shm.serve(&mut m) {
                set_irqs(&m, h.irqs, IRQ_SHM, 0);
            }
            // So is a wanted JIT reset: at CPU 0's next idle, a task would have just begun a wait.
            cycle::raise_wanted_reset(&mut c);
            Ok(r)
        },
    )?;
    linker.func_wrap(
        W,
        "random_get",
        |mut c: Caller<'_, HostState>, buf: i32, len: i32| {
            let (mut m, _) = guest(&mut c);
            wasi::random_get(&mut m, buf as u32, len as u32)
        },
    )?;
    linker.func_wrap(
        W,
        "fd_write",
        |mut c: Caller<'_, HostState>, fd: i32, iovs: i32, n: i32, nwritten: i32| {
            let (mut m, h) = guest(&mut c);
            if h.discarding() {
                let (fd, iovs, n, nwritten) = (fd as u32, iovs as u32, n as u32, nwritten as u32);
                return wasi::fd_write_dropped(&mut m, fd, iovs, n, nwritten);
            }
            let out = &h.shared.output;
            let r = wasi::fd_write(
                &mut m,
                out,
                fd as u32,
                iovs as u32,
                n as u32,
                nwritten as u32,
            );
            if out.closed() {
                h.shared.control.stop(Exit {
                    code: 255,
                    reason: "output closed".into(),
                });
            }
            r
        },
    )?;
    linker.func_wrap(
        W,
        "sched_yield",
        |mut c: Caller<'_, HostState>| -> wasmtime::Result<i32> {
            c.data_mut().yields += 1;
            c.data_mut().write_jit_log();
            c.data().check_stop()?;
            #[cfg(test)]
            panic_on_yield(c.data());
            device_irqs(&mut c);
            Ok(wasi::ESUCCESS)
        },
    )?;
    linker.func_wrap(
        W,
        "proc_exit",
        |mut c: Caller<'_, HostState>, code: i32| -> wasmtime::Result<()> {
            // Past a snapshot's copy the exit is the stop's, or a reset restarts from the copy.
            if c.data().discarding() {
                return Err(ExitNow.into());
            }
            let shared = &c.data().shared;
            let exit = if code == EXIT_PANIC {
                let text = shared.output.panic_text();
                shared.log_line(&format!("[host] kernel panic: {text}"));
                Exit {
                    code,
                    reason: format!("panic: {text}"),
                }
            } else {
                Exit {
                    code,
                    reason: "halt".into(),
                }
            };
            c.data_mut().end_with(exit);
            Err(ExitNow.into())
        },
    )?;
    tasks::add_switch_import(linker)?;
    devices::add_dump_stacktrace(linker)?;
    add_lane_imports(linker)?;
    jit::add_jit_imports(linker)
}

/// A reason of this CPU's: another CPU's starts with `CPU N: `.
fn on_cpu(cpu: u32, why: String) -> String {
    match cpu {
        0 => why,
        n => format!("CPU {n}: {why}"),
    }
}

/// `wasm_driver_wkcpu_init`. CPU 0's first probe opens the lane when the engine asks
/// for one; the answer is its versions, else the errno of why not. Another CPU: -ENOSYS.
fn probe(h: &mut HostState) -> wasmtime::Result<i32> {
    let on = Ok(contract::probe_answer(WKCPU_VERSION, WKCPU_VERSION));
    if h.cpu != 0 {
        return Ok(-ENOSYS);
    }
    let shared = h.shared.clone();
    let mut slot = shared.lane();
    match &*slot {
        LaneSlot::Open(..) => return on,
        LaneSlot::Refused(off) => return Ok(off.errno()),
        LaneSlot::Unasked if shared.cpu_engine == CpuEngine::Kwemu => return Ok(-ENODEV),
        LaneSlot::Unasked => {}
    }
    let cpus = h.smp.as_ref().map_or(1, |s| s.cpus());
    let opened = match h.memory.as_ref().and_then(Ram::shared) {
        Some(memory) => {
            let (base, len) = lane_memory(memory);
            let o = LaneOptions {
                check: shared.lane_check,
                rings: shared.lane_rings,
                ..LaneOptions::default()
            };
            #[cfg(test)]
            let o = LaneOptions {
                pool_bytes: shared.lane_pool_bytes.unwrap_or(o.pool_bytes),
                test_flip_every_slices: shared.lane_flip_every_slices,
                ..o
            };
            // SAFETY: the slot and every CPU's lane keep the memory alive past the Lane, and the
            // host reaches its bytes only through GuestMem's raw views, never a lasting reference.
            unsafe { Lane::open(base, len, cpus, o) }.map(|lane| (lane, memory.clone()))
        }
        None => Err(wasmkernel_lane::Off::NotShared),
    };
    match opened {
        Ok((lane, memory)) => {
            shared.log_line(&machine::lane_on_line(cpus));
            let kicker = lane.kicker();
            *slot = LaneSlot::Open(lane, kicker, memory);
            on
        }
        Err(off) => {
            let errno = off.errno();
            match machine::lane_off(&shared, &mut slot, off) {
                Ok(()) => Ok(errno),
                // `Native`: the boot ends before any user code runs.
                Err(why) => {
                    drop(slot);
                    h.end_with(Exit {
                        code: 1,
                        reason: why,
                    });
                    Err(ExitNow.into())
                }
            }
        }
    }
}

/// This CPU's lane, made at its first call on this thread (L1). Without an open lane the kernel
/// is broken (it calls `name` after a refused probe): the machine ends with 255.
fn cpu_lane<'a>(h: &'a mut HostState, name: &str) -> wasmtime::Result<&'a mut CpuLane> {
    if h.lane.is_none() {
        let made = match &*h.shared.lane() {
            LaneSlot::Open(lane, kicker, memory) => Some(CpuLane {
                cpu: LaneCpu::new(lane.clone(), h.cpu),
                kicker: kicker.clone(),
                _memory: memory.clone(),
            }),
            _ => None,
        };
        let Some(made) = made else {
            let why = format!(
                "the kernel called {}.{name} with the native lane off",
                contract::IMPORT_MODULE
            );
            h.fatal(on_cpu(h.cpu, why));
            return Err(ExitNow.into());
        };
        h.lane = Some(made);
    }
    h.lane.as_mut().ok_or_else(|| ExitNow.into())
}

/// The native lane's imports: the probe, and `wasmkernel:cpu`, which goes to this CPU's
/// engine.
fn add_lane_imports(linker: &mut Linker<HostState>) -> wasmtime::Result<()> {
    const M: &str = contract::IMPORT_MODULE;
    linker.func_wrap(U, contract::PROBE, |mut c: Caller<'_, HostState>| {
        probe(c.data_mut())
    })?;
    linker.func_wrap(
        M,
        "select",
        |mut c: Caller<'_, HostState>, version: i32, isa: i64| -> wasmtime::Result<i32> {
            let l = cpu_lane(c.data_mut(), "select")?;
            Ok(l.cpu.select(version as u32, isa as u64))
        },
    )?;
    linker.func_wrap(
        M,
        "run",
        |mut c: Caller<'_, HostState>, cpu: i64, regs: i64| -> wasmtime::Result<i32> {
            let h = c.data_mut();
            // A stop point: user code may run long between the kernel's other ones.
            h.check_stop()?;
            let l = cpu_lane(h, "run")?;
            // SAFETY: the Lane maps this machine's memory, which this CPU's lane keeps alive, and
            // this import holds no reference into it during the call.
            let ev = unsafe { l.cpu.run(cpu as u64, regs as u64) };
            if ev != RUN_FATAL {
                return Ok(ev as i32);
            }
            let why = l.cpu.fatal().unwrap_or("the engine stopped").to_string();
            h.fatal(on_cpu(h.cpu, format!("native lane: {why}")));
            Err(ExitNow.into())
        },
    )?;
    linker.func_wrap(
        M,
        "set-pgd",
        |mut c: Caller<'_, HostState>, cpu: i64, pgd: i64| -> wasmtime::Result<()> {
            cpu_lane(c.data_mut(), "set-pgd")?
                .cpu
                .set_pgd(cpu as u64, pgd as u64);
            Ok(())
        },
    )?;
    linker.func_wrap(
        M,
        "flush",
        |mut c: Caller<'_, HostState>, cpu: i64, start: i64, end: i64| -> wasmtime::Result<()> {
            cpu_lane(c.data_mut(), "flush")?
                .cpu
                .flush(cpu as u64, start as u64, end as u64);
            Ok(())
        },
    )?;
    linker.func_wrap(
        M,
        "kick",
        |mut c: Caller<'_, HostState>, target: i32| -> wasmtime::Result<()> {
            cpu_lane(c.data_mut(), "kick")?.kicker.kick(target as u32);
            Ok(())
        },
    )?;
    linker.func_wrap(
        M,
        "reset",
        |mut c: Caller<'_, HostState>, _cpu: i64| -> wasmtime::Result<()> {
            // The whole LaneCpu goes on this thread: its claim, engine state and vCPU. The next
            // call makes it again; the vtimer offset's rule is the time base's.
            let h = c.data_mut();
            cpu_lane(h, "reset")?;
            h.lane = None;
            Ok(())
        },
    )?;
    linker.func_wrap(
        M,
        "time-map",
        |mut c: Caller<'_, HostState>, dst: i64| -> wasmtime::Result<i32> {
            let h = c.data_mut();
            let clock = h.shared.clock.clone();
            let l = cpu_lane(h, "time-map")?;
            Ok(l.cpu.time_map(dst as u64, &|| clock.monotonic_ns()))
        },
    )?;
    Ok(())
}

/// The other WASI calls (arguments, input, the initrd, the idle wait), the console size, the disks,
/// the other devices.
fn add_cpu0_imports(linker: &mut Linker<HostState>) -> wasmtime::Result<()> {
    linker.func_wrap(
        W,
        "args_sizes_get",
        |mut c: Caller<'_, HostState>, argc: i32, size: i32| {
            let (mut m, h) = guest(&mut c);
            wasi::args_sizes_get(&mut m, &h.wasi, argc as u32, size as u32)
        },
    )?;
    linker.func_wrap(
        W,
        "args_get",
        |mut c: Caller<'_, HostState>, argv: i32, buf: i32| {
            let (mut m, h) = guest(&mut c);
            wasi::args_get(&mut m, &h.wasi, argv as u32, buf as u32)
        },
    )?;
    linker.func_wrap(
        W,
        "fd_read",
        |mut c: Caller<'_, HostState>, fd: i32, iovs: i32, n: i32, nread: i32| {
            let (mut m, h) = guest(&mut c);
            if h.discarding() {
                return wasi::EAGAIN;
            }
            let ctl = &h.shared.control;
            wasi::fd_read(
                &mut m,
                &mut h.wasi,
                ctl,
                fd as u32,
                iovs as u32,
                n as u32,
                nread as u32,
            )
        },
    )?;
    linker.func_wrap(W, "fd_close", |mut c: Caller<'_, HostState>, fd: i32| {
        wasi::fd_close(&mut c.data_mut().wasi, fd as u32)
    })?;
    linker.func_wrap(
        W,
        "fd_filestat_get",
        |mut c: Caller<'_, HostState>, fd: i32, buf: i32| {
            let (mut m, h) = guest(&mut c);
            wasi::fd_filestat_get(&mut m, &h.wasi, fd as u32, buf as u32)
        },
    )?;
    linker.func_wrap(
        W,
        "fd_prestat_get",
        |mut c: Caller<'_, HostState>, fd: i32, buf: i32| {
            let (mut m, _) = guest(&mut c);
            wasi::fd_prestat_get(&mut m, fd as u32, buf as u32)
        },
    )?;
    linker.func_wrap(
        W,
        "fd_prestat_dir_name",
        |mut c: Caller<'_, HostState>, fd: i32, path: i32, len: i32| {
            let (mut m, _) = guest(&mut c);
            wasi::fd_prestat_dir_name(&mut m, fd as u32, path as u32, len as u32)
        },
    )?;
    // Directory flags, rights and fd flags do not change the answer for a read-only initrd.
    linker.func_wrap(
        W,
        "path_open",
        |mut c: Caller<'_, HostState>,
         dirfd: i32,
         _dirflags: i32,
         path: i32,
         path_len: i32,
         oflags: i32,
         _rights_base: i64,
         _rights_inheriting: i64,
         _fdflags: i32,
         opened: i32| {
            let (mut m, h) = guest(&mut c);
            wasi::path_open(
                &mut m,
                &mut h.wasi,
                dirfd as u32,
                path as u32,
                path_len as u32,
                oflags as u32,
                opened as u32,
            )
        },
    )?;
    linker.func_wrap(
        W,
        "poll_oneoff",
        |mut c: Caller<'_, HostState>,
         subs: i32,
         events: i32,
         n: i32,
         nevents: i32|
         -> wasmtime::Result<i32> {
            c.data_mut().write_jit_log();
            c.data().check_stop()?;
            let r = {
                let (mut m, h) = guest(&mut c);
                let ctl = &h.shared.control;
                let watch = h
                    .smp
                    .as_ref()
                    .filter(|s| s.watching())
                    .map(|s| s.parts.word0);
                let (subs, events) = (subs as u32, events as u32);
                wasi::poll_oneoff(
                    &mut m,
                    &mut h.wasi,
                    ctl,
                    watch,
                    subs,
                    events,
                    n as u32,
                    nevents as u32,
                )
            };
            // The wait ends on a stop with ESUCCESS, so the stop is looked at here.
            c.data().check_stop()?;
            device_irqs(&mut c);
            Ok(r)
        },
    )?;
    linker.func_wrap(U, "wasm_driver_console_size", |c: Caller<'_, HostState>| {
        c.data().shared.control.size_word()
    })?;
    linker.func_wrap(
        U,
        "wasm_driver_block_info",
        |mut c: Caller<'_, HostState>, dev: i32, at: i64| {
            let (mut m, h) = guest(&mut c);
            h.block.info(&mut m, dev as u32, at as u64)
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_block_submit",
        |mut c: Caller<'_, HostState>, req: i64| {
            let (mut m, h) = guest(&mut c);
            if h.discarding() {
                return -EIO;
            }
            h.block
                .submit(&mut m, req as u64, &|l| h.shared.log_line(l))
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_block_reap",
        |mut c: Caller<'_, HostState>| {
            let (mut m, h) = guest(&mut c);
            if h.discarding() {
                return 0;
            }
            h.block.reap(&mut m, &|l| h.shared.log_line(l)) as i64
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_snapshot_point",
        |c: Caller<'_, HostState>, result: i32, blocker: i64, free_map: i64, free_bits: i64| {
            cycle::snapshot_point(c, result, blocker, free_map, free_bits)
        },
    )?;
    // The start and end of the sync IRQ_SYNC runs (on SMP the kernel calls them on CPU 0); none
    // counts past a copy.
    linker.func_wrap(U, "wasm_sync_begin", |c: Caller<'_, HostState>| {
        if !c.data().discarding() {
            c.data().shared.control.sync_began();
        }
    })?;
    linker.func_wrap(U, "wasm_sync_end", |c: Caller<'_, HostState>| {
        if !c.data().discarding() {
            c.data().shared.control.sync_ended();
        }
    })?;
    add_net_imports(linker)?;
    add_vsock_imports(linker)?;
    add_shm_imports(linker)?;
    devices::add_device_stubs(linker)
}

/// The kwvsock device (`vsock.rs`), with Appendix A's types.
fn add_vsock_imports(linker: &mut Linker<HostState>) -> wasmtime::Result<()> {
    linker.func_wrap(
        U,
        "wasm_driver_vsock_init",
        |mut c: Caller<'_, HostState>, guest_cid: i32, rx_max: i32| {
            let h = c.data_mut();
            if h.discarding() {
                return -ENODEV;
            }
            h.vsock.init(guest_cid, rx_max)
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_vsock_send",
        |mut c: Caller<'_, HostState>, hdr: i64, data: i64, len: i32| {
            let (m, h) = guest(&mut c);
            if h.discarding() {
                return -EAGAIN;
            }
            h.vsock.send(&m, hdr as u64, data as u64, len)
        },
    )?;
    linker.func_wrap(U, "wasm_driver_vsock_rx_len", |c: Caller<'_, HostState>| {
        let h = c.data();
        if h.discarding() { 0 } else { h.vsock.rx_len() }
    })?;
    linker.func_wrap(
        U,
        "wasm_driver_vsock_recv",
        |mut c: Caller<'_, HostState>, buf: i64, max: i32| {
            let (mut m, h) = guest(&mut c);
            if h.discarding() {
                return 0;
            }
            h.vsock.recv(&mut m, buf as u64, max)
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_vsock_keep",
        |c: Caller<'_, HostState>, guest_port: i32, host_port: i32| {
            c.data().vsock.keep(guest_port, host_port)
        },
    )?;
    Ok(())
}

/// The kwshm device (`shm.rs`): the kernel's end of the shared-memory exports.
fn add_shm_imports(linker: &mut Linker<HostState>) -> wasmtime::Result<()> {
    linker.func_wrap(
        U,
        "wasm_driver_shm_init",
        |mut c: Caller<'_, HostState>, req_size: i32| {
            let h = c.data_mut();
            if h.discarding() {
                return -ENODEV;
            }
            h.shm.init(req_size)
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_shm_request",
        |mut c: Caller<'_, HostState>, buf: i64, max: i32| {
            let (mut m, h) = guest(&mut c);
            if h.discarding() {
                return 0;
            }
            h.shm.request(&mut m, buf as u64, max)
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_shm_attach",
        |mut c: Caller<'_, HostState>,
         id: i32,
         flags: i32,
         generation: i32,
         size: i64,
         pages: i64,
         npages: i32| {
            let (m, h) = guest(&mut c);
            if !h.discarding() {
                h.shm.attach(&m, id, flags, generation, size, pages, npages);
            }
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_shm_detach",
        |mut c: Caller<'_, HostState>, id: i32| {
            let h = c.data_mut();
            if !h.discarding() {
                h.shm.detach(id);
            }
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_shm_reply",
        |mut c: Caller<'_, HostState>, tag: i32, result: i32| {
            let h = c.data_mut();
            if !h.discarding() {
                h.shm.reply(tag, result);
            }
        },
    )?;
    Ok(())
}

/// The kwnet device (`net.rs`).
fn add_net_imports(linker: &mut Linker<HostState>) -> wasmtime::Result<()> {
    linker.func_wrap(
        U,
        "wasm_driver_net_init",
        |mut c: Caller<'_, HostState>, mac: i64| {
            let (mut m, h) = guest(&mut c);
            if h.discarding() {
                return -i64::from(ENODEV);
            }
            h.net.init(&mut m, mac as u64)
        },
    )?;
    linker.func_wrap(
        U,
        "wasm_driver_net_send",
        |mut c: Caller<'_, HostState>, buf: i64, len: i64| {
            let (m, h) = guest(&mut c);
            if h.discarding() {
                return len;
            }
            h.net.send(&m, buf as u64, len)
        },
    )?;
    linker.func_wrap(U, "wasm_driver_net_rx_len", |c: Caller<'_, HostState>| {
        let h = c.data();
        if h.discarding() { 0 } else { h.net.rx_len() }
    })?;
    linker.func_wrap(
        U,
        "wasm_driver_net_recv",
        |mut c: Caller<'_, HostState>, buf: i64, max: i64| {
            let (mut m, h) = guest(&mut c);
            if h.discarding() {
                return 0;
            }
            h.net.recv(&mut m, buf as u64, max)
        },
    )?;
    Ok(())
}

fn no_export(name: &str, what: &str) -> String {
    format!("the kernel has no export {name} ({what})")
}

/// The value of an address global, an i32 or an i64 one (the kernel's two builds).
fn address(instance: &Instance, store: &mut Store<HostState>, name: &str) -> Result<u64, String> {
    match instance
        .get_global(&mut *store, name)
        .map(|g| g.get(&mut *store))
    {
        Some(Val::I32(v)) => Ok(u64::from(v as u32)),
        Some(Val::I64(v)) => Ok(v as u64),
        _ => Err(no_export(name, "an i32 or i64 global")),
    }
}

/// One line for an exit reason. When wasm ran, the error carries a backtrace over many lines:
/// then the root cause.
fn one_line(e: &wasmtime::Error) -> String {
    let text = if e.is::<WasmBacktrace>() {
        e.root_cause().to_string()
    } else {
        format!("{e:#}")
    };
    text.lines().next().unwrap_or_default().to_string()
}

/// Instantiates the kernel. Its start function only fills memory and never suspends (rule R3),
/// so one poll ends it.
fn instantiate(
    linker: &Linker<HostState>,
    store: &mut Store<HostState>,
    module: &Module,
) -> Result<Instance, String> {
    let mut fut = pin!(linker.instantiate_async(&mut *store, module));
    match fut.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
        Poll::Ready(r) => r.map_err(|e| format!("cannot instantiate the kernel: {}", one_line(&e))),
        Poll::Pending => Err("the kernel suspended while it was instantiated".into()),
    }
}

/// The exit that a stop of CPU `cpu`'s tasks makes, with its log line; None when an import
/// recorded one. Another CPU's reasons start with `CPU N: `, and its trap line is Node's.
/// `entry` names the CPU's first task, for Node's text when it returns.
fn exit_of(shared: &Shared, cpu: u32, entry: &str, stop: Stop) -> Option<Exit> {
    let on_cpu = |why: &str| match cpu {
        0 => why.to_string(),
        n => format!("CPU {n}: {why}"),
    };
    let fatal = |why: String| {
        shared.log_line(&format!("[host] fatal: {why}"));
        Exit {
            code: 255,
            reason: why,
        }
    };
    match stop {
        Stop::Error(e) if e.is::<ExitNow>() => None,
        // The cap counts the machine's tasks, not this CPU's: no `CPU N: `.
        Stop::Error(e) if e.is::<TooManyTasks>() => Some(fatal(e.to_string())),
        Stop::Error(e) => match e.downcast_ref::<HostError>() {
            Some(host) => Some(fatal(on_cpu(host.0))),
            None => {
                let reason = on_cpu(&one_line(&e));
                let kind = if cpu == 0 {
                    "kernel error"
                } else {
                    "wasm trap"
                };
                shared.log_line(&format!("[host] {kind}: {reason}\n{e:?}"));
                Some(Exit { code: 254, reason })
            }
        },
        Stop::Returned { entry: first } => {
            let why = match first {
                true => format!("{entry} returned"),
                false => "task returned from ret_from_fork".into(),
            };
            if cpu == 0 {
                return Some(fatal(why));
            }
            // Node's other CPUs post it as a trap (`js/core/cpu.ts`).
            let reason = on_cpu(&why);
            shared.log_line(&format!("[host] wasm trap: {reason}"));
            Some(Exit { code: 254, reason })
        }
        Stop::Protocol(why) => Some(fatal(on_cpu(why))),
    }
}

/// The counters of `--stats`.
#[derive(Default)]
pub(crate) struct Counts {
    pub switches: u64,
    pub idles: u64,
    pub yields: u64,
    pub jit: JitStats,
    /// None without disks.
    pub block: Option<BlockStats>,
    /// None without a network.
    pub net: Option<NetStats>,
    /// None without the vsock device.
    pub vsock: Option<VsockDeviceStats>,
}

/// The devices CPU 0 owns.
pub(crate) struct Devices {
    pub block: BlockHost,
    pub net: NetDevice,
    pub vsock: VsockDevice,
    pub shm: ShmDevice,
}

impl Devices {
    /// No disks, no network, no vsock and no shm: what a CPU without devices holds.
    pub(crate) fn absent() -> Devices {
        let control = Control::new();
        Devices {
            block: BlockHost::new(Vec::new(), Completions::new(control.clone()))
                .expect("no disks is within the limit"),
            net: NetDevice::new(None, control, Arc::new(|_: &str| {})),
            vsock: VsockDevice::new(None, false),
            shm: ShmDevice::new(None, false),
        }
    }
}

/// What a CPU is made from.
pub(crate) struct CpuParts {
    pub shared: Arc<Shared>,
    pub engine: Engine,
    pub module: Module,
    pub pages: u32,
    /// Some: the kernel's memory is shared, made by the machine.
    pub memory: Option<SharedMemory>,
    pub wasi: WasiState,
    pub jit: JitHost,
    pub devices: Devices,
}

/// How CPU 0's run of one core ended.
pub(crate) enum Ran {
    Exit(Exit),
    /// A JIT reset copied the memory at its point (`MemImage`) when the copy began (`Instant`).
    Reset(MemImage, Instant),
}

/// How CPU 0 begins: a boot at `_start`, or `kw_resume` over a snapshot's memory or a reset's copy.
#[derive(Clone, Copy)]
pub(crate) enum Begin<'a> {
    Start,
    Restore(&'a Snapshot),
    Reset(&'a MemImage),
}

/// One CPU: its Store, its kernel instance and its task stacks.
pub(crate) struct Cpu {
    tasks: Tasks<HostState>,
    shared: Arc<Shared>,
    engine: Engine,
    module: Module,
    /// The memory's size in pages.
    pages: u32,
    /// The address of `kw_prof` (CPU 0 only), None without that export.
    prof: Option<u64>,
    /// The export its first task calls.
    entry: &'static str,
}

/// The imports of a CPU: every CPU's, the SMP ones when the kernel imports them, CPU 0's or the
/// fatal stubs of them, and the memory.
fn link(
    linker: &mut Linker<HostState>,
    store: &Store<HostState>,
    module: &Module,
    ram: &Ram,
    cpu: u32,
    quiet: bool,
) -> wasmtime::Result<()> {
    let smp = module
        .imports()
        .any(|i| i.module() == U && i.name() == "wasm_cpu_start");
    add_every_cpu_imports(linker)?;
    if cpu == 0 {
        add_cpu0_imports(linker)?;
    }
    if smp {
        add_smp_imports(linker)?;
    }
    linker.define(store, "env", "memory", ram.to_extern())?;
    if cpu == 0 {
        // A reset's core does not log the boot's lines again.
        let shared = &store.data().shared;
        match quiet {
            true => devices::stub_unknown_imports(linker, module, &mut io::sink())?,
            false => devices::stub_unknown_imports(linker, module, &mut *shared.log())?,
        };
    } else {
        devices::stub_cpu0_only(linker, module, cpu)?;
    }
    Ok(())
}

/// CPU 0's start over `image` (a restore's steps 8 to 13 of D3.6 with `snap`): Node's checks,
/// the image over the new instance's memory (`end`: its `_end`), and with `snap` word 0, the
/// console, the clock, the devices and the input. Its entry is `kw_resume`.
fn resume(
    store: &mut Store<HostState>,
    instance: &Instance,
    end: u64,
    snap: Option<&Snapshot>,
    image: &MemImage,
    prof: Option<u64>,
) -> Result<tasks::Entry, String> {
    let h = store.data();
    if !h.can_resume {
        let why = "this kernel cannot resume one (no kw_resume)";
        return Err(machine::refused(&h.shared, why.into()));
    }
    if let Some(s) = snap
        && s.fingerprint != h.cycle.fingerprint
    {
        let why = format!(
            "saved by another kernel build (\"{}\", this one is \"{}\")",
            s.fingerprint, h.cycle.fingerprint
        );
        return Err(machine::refused(&h.shared, why));
    }
    let (shared, irqs) = (h.shared.clone(), h.irqs.unwrap_or(0));
    let ram = h.memory.clone().ok_or("the kernel has no memory")?;
    let kw_resume = instance
        .get_typed_func::<(), ()>(&mut *store, "kw_resume")
        .map_err(|_| no_export("kw_resume", "a function () -> ()"))?;
    let mut m = ram.view(&mut *store);
    snapshot::restore_memory(&mut m, image, end).map_err(|e| format!("snapshot: {e}"))?;
    let Some(s) = snap else {
        return Ok(tasks::Entry::Resume(kw_resume));
    };
    profile_off(&mut m, prof);
    // Requests raised before the snapshot are gone; another console size is raised.
    let control = &shared.control;
    let word = if control.restore_size(s.console_size) {
        IRQ_CONSOLE
    } else {
        0
    };
    m.write_u32(irqs, word)
        .map_err(|_| format!("the kernel's wasm_host_irqs at {irqs:#x} is outside its memory"))?;
    shared.clock.set_monotonic_ms(s.monotonic_ms);
    restore_devices(store.data_mut(), &s.devices)?;
    control.restore_input(&s.input);
    Ok(tasks::Entry::Resume(kw_resume))
}

/// Node's `profileOff`: this host has no profiler, so a snapshot saved with one stops sampling.
fn profile_off(m: &mut GuestMem, prof: Option<u64>) {
    let Some(prof) = prof else { return };
    if m.read_u32(prof).ok() == Some(smp::PROF_VERSION) {
        let _ = m.write_u32(prof + smp::PROF_FLAGS, 0);
    }
}

/// Node's `restoreDevices` for this host's devices, in its order: the state the kernel told the
/// old host, which a restored kernel does not tell again. A device saved as null had not started.
fn restore_devices(h: &mut HostState, d: &DeviceStates) -> Result<(), String> {
    let saved = |kind: &str| d.0.get(kind).filter(|v| v.is_object());
    if let Some(v) = saved("vsock") {
        let num = |k: &str| v.get(k).and_then(Value::as_u64).unwrap_or(0) as u32;
        h.vsock.restore(num("guestCid"), num("rxMax"));
    }
    // Also without saved mounts: the given ones are then mounted as at a boot.
    let mounts = saved("vsock").and_then(|v| v.get("mounts")).cloned();
    h.vsock.restore_channel(mounts)?;
    if let Some(v) = saved("shm") {
        h.shm.restore(v).map_err(|e| format!("snapshot: {e}"))?;
    }
    if let Some(v) = saved("network") {
        let mac = v
            .get("mac")
            .and_then(mac_of)
            .ok_or("snapshot: the network device's state has no MAC")?;
        h.net.restore(mac);
    }
    Ok(())
}

/// Six bytes from a JSON array of six numbers below 256.
fn mac_of(v: &Value) -> Option<[u8; 6]> {
    let a = v.as_array().filter(|a| a.len() == 6)?;
    let mut mac = [0; 6];
    for (b, x) in mac.iter_mut().zip(a) {
        *b = u8::try_from(x.as_u64()?).ok()?;
    }
    Some(mac)
}

/// Word 0 after a JIT reset: every started device's bit, and the sync bit while a sync waits;
/// a batch raised before the copy is not lost, a spurious one finds its queue empty.
fn reset_word(h: &HostState) -> u32 {
    let mut word = IRQ_CONSOLE;
    for (on, bit) in [
        (!h.block.is_empty(), IRQ_BLOCK),
        (h.net.state().is_some(), IRQ_NET),
        (h.vsock.state().is_some_and(|v| !v.is_null()), IRQ_VSOCK),
        (h.shm.started(), IRQ_SHM),
        (h.shared.control.sync_waits(), IRQ_SYNC),
    ] {
        if on {
            word |= bit;
        }
    }
    word
}

impl Cpu {
    /// Makes CPU 0: the memory of `pages` pages, both import sets, the instance, the boot task.
    pub(crate) fn boot(p: CpuParts, begin: Begin<'_>) -> Result<Cpu, String> {
        let CpuParts {
            shared,
            engine,
            module,
            pages,
            memory,
            wasi,
            jit,
            devices,
        } = p;
        let Devices {
            block,
            net,
            vsock,
            shm,
        } = devices;
        let initrd_len = wasi.initrd.as_ref().map_or(0, |i| i.len() as u64);
        let state = HostState {
            switch: SwitchState::default(),
            wasi,
            shared: shared.clone(),
            memory: None,
            jit,
            yields: 0,
            irqs: None,
            block,
            net,
            vsock,
            shm,
            cpu: 0,
            init_flag: 0,
            smp: None,
            recorded: None,
            cycle: Cycle::default(),
            can_resume: false,
            lane: None,
        };
        let mut store = Store::new(&engine, state);
        jit::limit_instances(&mut store);
        let ram = match memory {
            Some(m) => Ram::Shared(m),
            None => Ram::Plain(
                Memory::new(&mut store, MemoryType::new(pages, Some(pages))).map_err(|e| {
                    format!("cannot make {} MiB of guest memory: {e:#}", pages / 16)
                })?,
            ),
        };
        store.data_mut().memory = Some(ram.clone());

        let mut linker = Linker::new(&engine);
        let reset = matches!(begin, Begin::Reset(_));
        link(&mut linker, &store, &module, &ram, 0, reset)
            .map_err(|e| format!("cannot link the kernel: {e:#}"))?;
        let instance = instantiate(&linker, &mut store, &module)?;

        // A restored kernel never runs `_start` (Node's loadSnapshot).
        let start = match begin {
            Begin::Start => Some(
                instance
                    .get_typed_func::<(), ()>(&mut store, "_start")
                    .map_err(|_| no_export("_start", "a function () -> ()"))?,
            ),
            Begin::Restore(_) | Begin::Reset(_) => None,
        };
        let ret_from_fork = instance
            .get_typed_func::<(i64, i64), ()>(&mut store, "ret_from_fork")
            .map_err(|_| no_export("ret_from_fork", "a function (i64, i64) -> ()"))?;
        let table = instance
            .get_table(&mut store, "__indirect_function_table")
            .ok_or_else(|| no_export("__indirect_function_table", "a table"))?;
        store.data_mut().jit.attach(ram, table);
        if instance
            .get_global(&mut store, "__wasm_init_memory_flag")
            .is_some()
        {
            let flag = address(&instance, &mut store, "__wasm_init_memory_flag")?;
            store.data_mut().init_flag = flag;
        }
        let irqs = address(&instance, &mut store, "wasm_host_irqs")?;
        let end = address(&instance, &mut store, "_end")?;
        let can_resume = instance.get_export(&mut store, "kw_resume").is_some();
        let banner = address(&instance, &mut store, "linux_banner").ok();
        let ram = store.data().memory.clone();
        let fingerprint = match (banner, &ram) {
            (Some(at), Some(ram)) => cycle::c_string(&ram.view(&mut store), at, 512)
                .trim()
                .to_string(),
            _ => String::new(),
        };
        let h = store.data_mut();
        (h.can_resume, h.cycle.fingerprint) = (can_resume, fingerprint);
        let prof = address(&instance, &mut store, "kw_prof").ok();
        let mem_bytes = u64::from(pages) * 65536;
        if initrd_len > 0 && matches!(begin, Begin::Start) {
            load::check_initrd_fits(mem_bytes, initrd_len, end).map_err(|e| e.to_string())?;
        }
        store.data_mut().irqs = Some(irqs);
        let (entry, name) = match (start, begin) {
            (Some(start), _) => (tasks::Entry::Start(start), "_start"),
            (None, Begin::Restore(s)) => (
                resume(&mut store, &instance, end, Some(s), &s.memory, prof)?,
                "kw_resume",
            ),
            (None, Begin::Reset(image)) => {
                let entry = resume(&mut store, &instance, end, None, image, prof)?;
                let word = reset_word(store.data());
                let ram = store
                    .data()
                    .memory
                    .clone()
                    .ok_or("the kernel has no memory")?;
                ram.view(&mut store).write_u32(irqs, word).map_err(|_| {
                    format!("the kernel's wasm_host_irqs at {irqs:#x} is outside its memory")
                })?;
                (entry, "kw_resume")
            }
            (None, Begin::Start) => return Err(no_export("_start", "a function () -> ()")),
        };
        Ok(Cpu {
            tasks: Tasks::new(store, entry, ret_from_fork, shared.live.clone()),
            shared,
            engine,
            module,
            pages,
            prof,
            entry: name,
        })
    }

    /// Makes CPU `cpu` of `smp`, on that CPU's thread (rule T1): no devices, the instance on the
    /// shared memory, and `kw_secondary_entry(idle)` as its first task, `kw_secondary_resume(idle)`
    /// on a restored kernel. An error is the text of the CPU's fatal, without the `CPU N: `.
    pub(crate) fn secondary(smp: &Arc<Smp>, cpu: u32, idle: i64) -> Result<Cpu, String> {
        let p = &smp.parts;
        let ram = Ram::Shared(p.memory.clone());
        let Devices {
            block,
            net,
            vsock,
            shm,
        } = Devices::absent();
        // CPU 0's clock and nothing else: the other WASI calls are CPU 0's.
        let mut wasi = WasiState::new("", None, p.clock.clone());
        wasi.args.clear();
        let state = HostState {
            switch: SwitchState::default(),
            wasi,
            shared: p.shared.clone(),
            memory: Some(ram.clone()),
            jit: JitHost::new(p.jit, p.budget.clone()),
            yields: 0,
            irqs: None,
            block,
            net,
            vsock,
            shm,
            cpu,
            init_flag: p.init_flag,
            smp: Some(smp.clone()),
            recorded: None,
            cycle: Cycle::default(),
            can_resume: false,
            lane: None,
        };
        let mut store = Store::new(&p.engine, state);
        jit::limit_instances(&mut store);
        // A new instance initialises the data while the flag reads 0 (`js/core/cpu.ts`).
        let flag = ram.view(&mut store).load_u32(p.init_flag);
        if p.init_flag == 0 || flag != Ok(2) {
            return Err(format!(
                "the data-segment flag at {} is not 2: a new instance would initialise the memory again",
                p.init_flag
            ));
        }
        let mut linker = Linker::new(&p.engine);
        link(&mut linker, &store, &p.module, &ram, cpu, false)
            .map_err(|e| format!("cannot link the kernel: {e:#}"))?;
        let instance = instantiate(&linker, &mut store, &p.module)?;
        let name = match p.resume {
            true => "kw_secondary_resume",
            false => "kw_secondary_entry",
        };
        let func = instance
            .get_typed_func::<i64, ()>(&mut store, name)
            .map_err(|_| format!("this kernel has no {name} export"))?;
        let entry = match p.resume {
            true => tasks::Entry::SecondaryResume(func, idle),
            false => tasks::Entry::Secondary(func, idle),
        };
        let ret_from_fork = instance
            .get_typed_func::<(i64, i64), ()>(&mut store, "ret_from_fork")
            .map_err(|_| no_export("ret_from_fork", "a function (i64, i64) -> ()"))?;
        let table = instance
            .get_table(&mut store, "__indirect_function_table")
            .ok_or_else(|| no_export("__indirect_function_table", "a table"))?;
        store.data_mut().jit.attach(ram, table);
        Ok(Cpu {
            tasks: Tasks::new(store, entry, ret_from_fork, p.shared.live.clone()),
            shared: p.shared.clone(),
            engine: p.engine.clone(),
            module: p.module.clone(),
            pages: u32::try_from(p.memory.size()).unwrap_or(u32::MAX),
            prof: None,
            entry: name,
        })
    }

    /// CPU 0's interrupt word, the init flag's address and `kw_prof`'s: what the other CPUs need.
    pub(crate) fn smp_addresses(&mut self) -> (u64, u64, Option<u64>) {
        let cx = self.tasks.store();
        let h = cx.data();
        (h.irqs.unwrap_or(0), h.init_flag, self.prof)
    }

    /// The engine and the kernel's module this CPU runs.
    pub(crate) fn kernel(&self) -> (Engine, Module) {
        (self.engine.clone(), self.module.clone())
    }

    /// Gives CPU 0 the other CPUs: its `wasm_cpu_count` and `wasm_cpu_start` answer for them.
    pub(crate) fn attach_smp(&mut self, smp: Arc<Smp>) {
        self.tasks.store().data_mut().smp = Some(smp);
    }

    /// Runs CPU 0's tasks until the machine ends (its first exit) or a JIT reset's copy ends
    /// this core.
    pub(crate) fn run_core(&mut self) -> Ran {
        let stop = self.tasks.run();
        let (shared, entry) = (self.shared.clone(), self.entry);
        let mut cx = self.tasks.store();
        let h = cx.data_mut();
        h.write_jit_log();
        // What ran past a snapshot's copy is thrown away, its exit or trap too (D3.4).
        if !h.discarding()
            && let Some(exit) = exit_of(&shared, 0, entry, stop)
        {
            record(&shared, exit);
        }
        if let Some((image, t)) = h.cycle.reset.take() {
            if let Some(stop) = shared.control.stop_requested() {
                shared.exit_once(stop);
            }
            if shared.exited().is_none() {
                return Ran::Reset(image, t);
            }
        }
        let exit = shared.exited().unwrap_or_else(|| Exit {
            code: 255,
            reason: "the kernel ended without an exit".into(),
        });
        cycle::ended(h, &exit);
        Ran::Exit(exit)
    }

    /// Runs the kernel's tasks until the machine ends, and returns the first exit.
    #[cfg(test)]
    pub(crate) fn run(&mut self) -> Exit {
        match self.run_core() {
            Ran::Exit(exit) => exit,
            Ran::Reset(..) => Exit {
                code: 255,
                reason: "a JIT reset of a core run alone".into(),
            },
        }
    }

    /// CPU 0's parts for the next core of a JIT reset, on CPU 0's thread: the Store goes with
    /// every JIT module (and a plain memory); the devices, WASI state and `Shared` carry over.
    pub(crate) fn into_parts(self) -> CpuParts {
        let Cpu {
            tasks,
            shared,
            engine,
            module,
            pages,
            ..
        } = self;
        let h = tasks.into_data();
        CpuParts {
            shared,
            engine,
            module,
            pages,
            memory: None,
            jit: h.jit.fresh(),
            wasi: h.wasi,
            devices: Devices {
                block: h.block,
                net: h.net,
                vsock: h.vsock,
                shm: h.shm,
            },
        }
    }

    /// Runs another CPU's tasks until it ends: the machine's exit when this CPU recorded it.
    pub(crate) fn run_secondary(&mut self) -> Option<Exit> {
        let stop = self.tasks.run();
        let entry = self.entry;
        let mut cx = self.tasks.store();
        let h = cx.data_mut();
        h.write_jit_log();
        if !h.discarding()
            && let Some(exit) = exit_of(&self.shared, h.cpu, entry, stop)
        {
            h.end_with(exit);
        }
        h.recorded.take()
    }

    pub(crate) fn counts(&mut self) -> Counts {
        let switches = self.tasks.switches();
        let cx = self.tasks.store();
        let h = cx.data();
        Counts {
            switches,
            idles: h.wasi.idles,
            yields: h.yields,
            jit: h.jit.stats().clone(),
            block: (!h.block.is_empty()).then(|| h.block.stats().clone()),
            net: h.net.stats(),
            vsock: h.vsock.stats(),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::io;

    use super::*;
    use crate::console::Control;

    #[test]
    fn a_host_error_from_an_import_exits_255() {
        let shared = Shared::new(Control::new(), Box::new(io::sink()), Box::new(io::sink()));
        let why = "wasm_switch_to resumed without a task";
        for e in [
            wasmtime::Error::new(HostError(why)),
            wasmtime::Error::new(HostError(why)).context("a wasm backtrace"),
        ] {
            let exit = exit_of(&shared, 0, "_start", Stop::Error(e));
            assert_eq!(exit.map(|e| (e.code, e.reason)), Some((255, why.into())));
        }
        let trap = exit_of(
            &shared,
            0,
            "_start",
            Stop::Error(wasmtime::Error::msg("boom")),
        );
        assert_eq!(trap.map(|e| e.code), Some(254));
    }

    #[test]
    fn the_task_cap_ends_the_machine_with_255_on_any_cpu() {
        let shared = Shared::new(Control::new(), Box::new(io::sink()), Box::new(io::sink()));
        let why = "the guest has more than 128 tasks (max_tasks)";
        for cpu in [0, 3] {
            let stop = Stop::Error(wasmtime::Error::new(TooManyTasks(128)));
            let exit = exit_of(&shared, cpu, "_start", stop);
            assert_eq!(exit.map(|e| (e.code, e.reason)), Some((255, why.into())));
        }
    }

    #[test]
    fn panic_text_reads_str_and_string_payloads() {
        let text = |p: Box<dyn std::any::Any + Send>| panic_text(&*p);
        assert_eq!(text(Box::new("a str")), "a str");
        assert_eq!(text(Box::new(String::from("a string"))), "a string");
        assert_eq!(text(Box::new(7_u32)), "a panic without text");
    }

    #[test]
    fn set_irqs_keeps_bits_it_does_not_own() {
        let engine = Engine::new(&crate::engine::config()).unwrap();
        let mut store = Store::new(&engine, ());
        let memory = Memory::new(&mut store, MemoryType::new(1, Some(1))).unwrap();
        let ram = Ram::Plain(memory);
        let at = 128;
        let mut m = ram.view(&mut store);
        m.write_u32(at, 0xFF00_0012).unwrap();
        set_irqs(&m, Some(at), 1 << 2, 1 << 4);
        assert_eq!(m.read_u32(at), Ok(0xFF00_0006));
        // Without the word's address nothing is written.
        set_irqs(&m, None, 1 << 3, 1 << 1);
        assert_eq!(m.read_u32(at), Ok(0xFF00_0006));
        let word = at as usize..at as usize + 4;
        let mut others = m.get(0, 65536).unwrap().iter().enumerate();
        assert!(others.all(|(i, &b)| b == 0 || word.contains(&i)));
    }
}
