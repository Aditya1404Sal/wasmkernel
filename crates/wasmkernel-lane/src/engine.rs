// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The lane's public API: one `Lane` (the VM) per machine, one `LaneCpu` per CPU thread.
//! It holds no wasmtime types: memory is a base and a length, `cpu` and `regs` linear addresses.

use std::marker::PhantomData;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

pub use crate::Off;
use crate::backend::ExitHandle;
use crate::contract::WKCPU_VERSION;
#[cfg(any(test, feature = "test-hooks"))]
use crate::features::HostCpu;
use crate::ring;

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use crate::{hvf::HvfExit as CpuExit, vcpu::Runner, vm::Vm};
#[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
use unsupported::{CpuExit, Runner, Vm};

/// `run`'s answer when the machine must end (exit 255): `LaneCpu::fatal` says why.
pub const RUN_FATAL: u32 = u32::MAX;

const EFAULT: i32 = 14;
const EINVAL: i32 = 22;

/// When a CPU's events pass through a polled ring instead of exits.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum RingMode {
    /// Busy CPUs, by the switch rule, up to the cap.
    Auto,
    /// Exits only (the default: rings cost more CPU than they save in time).
    #[default]
    Off,
    /// Every CPU, whatever the rule and the cap, each ring thread polling between hands instead
    /// of parking: a host core per CPU (tests, measurements).
    On,
}

#[derive(Clone, Debug)]
pub struct LaneOptions {
    /// Compare the whole shadow with the kernel's tables at every entry.
    pub check: bool,
    pub rings: RingMode,
    /// Shadow-table pool per vCPU: whole 4 KiB pages, 16 KiB to 32 MiB.
    pub pool_bytes: usize,
    /// Stands in for the host CPU's probe (tests only).
    #[cfg(any(test, feature = "test-hooks"))]
    pub test_host_cpu: Option<HostCpu>,
    /// Flip each CPU between exit and ring mode every this many slices (tests only).
    #[cfg(any(test, feature = "test-hooks"))]
    pub test_flip_every_slices: Option<u32>,
    /// How long a posted event waits for its answer before it is withdrawn (tests only).
    #[cfg(any(test, feature = "test-hooks"))]
    pub test_ring_spin_ns: Option<u64>,
    /// The cap on CPUs in ring mode under `Auto` (tests only).
    #[cfg(any(test, feature = "test-hooks"))]
    pub test_ring_cap: Option<u32>,
}

impl Default for LaneOptions {
    fn default() -> Self {
        LaneOptions {
            check: false,
            rings: RingMode::Off,
            pool_bytes: 32 << 20,
            #[cfg(any(test, feature = "test-hooks"))]
            test_host_cpu: None,
            #[cfg(any(test, feature = "test-hooks"))]
            test_flip_every_slices: None,
            #[cfg(any(test, feature = "test-hooks"))]
            test_ring_spin_ns: None,
            #[cfg(any(test, feature = "test-hooks"))]
            test_ring_cap: None,
        }
    }
}

/// One CPU's entries that owed a flush of the whole VM, and its re-levels (tests only).
#[cfg(any(test, feature = "test-hooks"))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VmFlushProbe {
    /// Entries by exit that owed it, and those of them that started with TCR_EL1.EPD0 set.
    pub exit_entries: u32,
    pub walks_off: u32,
    /// Ring answers and hands that owed it.
    pub ring_entries: u32,
    /// Fills that re-levelled the pool, and those of them made while the ring vCPU could run.
    pub relevels: u32,
    pub relevels_ring_live: u32,
    /// Fills that mapped while a flush of the VM was owed.
    pub fills_owing_vm: u32,
}

/// Declares `Stats` and the per-CPU atomic `Counters` with the same fields.
macro_rules! counters {
    ($($(#[$doc:meta])* $name:ident,)*) => {
        /// The counters of the `--stats` line, summed over the CPUs.
        #[derive(Clone, Debug, Default, PartialEq, Eq)]
        pub struct Stats {
            $($(#[$doc])* pub $name: u64,)*
        }

        /// One CPU's counters; its thread and its ring thread add to them.
        #[derive(Default)]
        pub(crate) struct Counters {
            $(pub(crate) $name: AtomicU64,)*
        }

        impl Counters {
            fn add_to(&self, s: &mut Stats) {
                $(s.$name += self.$name.load(Ordering::Relaxed);)*
            }
        }
    };
}

counters! {
    /// Every return from the vCPU.
    exits,
    /// Exits that became SYSCALL.
    exits_syscall,
    /// Aborts the kernel's tables refused: FAULT.
    exits_fault,
    /// Aborts a shadow fill served without an event.
    exits_fill,
    exits_emulate,
    exits_preempt,
    /// CANCELED exits (kicks, or late ones).
    exits_kick,
    /// BREAKPOINT and MISALIGNED.
    exits_other,
    /// Shadow leaves filled for an access, on an exit or before entry.
    fills,
    /// Neighbours mapped by batch fills.
    batch_filled,
    /// Fills that re-levelled the pool and mapped nothing.
    relevels,
    /// `flush` and `set_pgd` calls.
    flushes,
    /// TLB invalidations the stub ran: one per page, or one by ASID or for the VM.
    tlbi,
    /// Code pages cleaned for instruction fetch.
    icache_pages,
    /// Time inside the vCPU, charged to budget.
    guest_ns,
    /// Time in `run` outside the vCPU.
    exit_ns,
    /// Aborts on kernel tables that point outside the memory.
    bad_tables,
    /// Mismatches check mode confirmed, each counted once.
    check_mismatches,
    /// Check-mode suspects no flush covered for 1 s, each counted once: a flush the kernel
    /// defers makes a suspect, not a mismatch.
    check_stale,
    /// Switches into ring mode and back to exit mode.
    ring_on,
    ring_off,
    /// Events (stub posts and exits) that reached the CPU's thread through the ring, and by exits.
    events_ring,
    events_exit,
    /// Posted events withdrawn because no answer came within the stub's spin.
    withdrawn,
    /// Time the ring threads held a core: from each hand-over until the ring vCPU stopped.
    ring_thread_ns,
}

/// The vCPU may run: a kicker must force it out.
#[cfg_attr(
    not(all(target_arch = "aarch64", target_os = "macos")),
    allow(dead_code, reason = "no backend on this host yet")
)]
pub(crate) const IN: u32 = 1;
pub(crate) const OUT: u32 = 0;

/// What each CPU shares with other threads.
#[derive(Default)]
#[repr(align(128))]
pub(crate) struct CpuSlot {
    claimed: AtomicBool,
    /// IN or OUT, the runner's half of the Dekker pair with kicks (step 4 of `run_steps`).
    pub(crate) state: AtomicU32,
    /// Forces this CPU's vCPU out; set while the vCPU exists.
    pub(crate) exit: Mutex<Option<CpuExit>>,
    pub(crate) c: Counters,
}

/// One machine's VM. Dropping the last `Arc<Lane>` destroys it and frees the process's slot.
pub struct Lane {
    pub(crate) vm: Vm,
    pub(crate) cpus: Arc<[CpuSlot]>,
    /// The out-of-memory table line was logged.
    #[cfg_attr(
        not(all(target_arch = "aarch64", target_os = "macos")),
        allow(dead_code, reason = "no backend on this host yet")
    )]
    pub(crate) bad_logged: AtomicBool,
    /// Check mode on every CPU.
    #[cfg_attr(
        not(all(target_arch = "aarch64", target_os = "macos")),
        allow(dead_code, reason = "no backend on this host yet")
    )]
    pub(crate) check: bool,
    /// Why a `remap` failed: every later run ends the machine.
    broken: Mutex<Option<String>>,
    is_broken: AtomicBool,
    /// `LaneOptions::rings`, the cap under `Auto` and the seats taken under it.
    #[cfg_attr(
        not(all(target_arch = "aarch64", target_os = "macos")),
        allow(dead_code, reason = "no backend on this host yet")
    )]
    pub(crate) rings_mode: RingMode,
    #[cfg_attr(
        not(all(target_arch = "aarch64", target_os = "macos")),
        allow(dead_code, reason = "no backend on this host yet")
    )]
    pub(crate) ring_cap: u32,
    #[cfg_attr(
        not(all(target_arch = "aarch64", target_os = "macos")),
        allow(dead_code, reason = "no backend on this host yet")
    )]
    pub(crate) rings: AtomicU32,
    /// The stub's (and ring thread's) wait for an answer.
    #[cfg_attr(
        not(all(target_arch = "aarch64", target_os = "macos")),
        allow(dead_code, reason = "no backend on this host yet")
    )]
    pub(crate) ring_spin_ns: u64,
    /// `LaneOptions::test_flip_every_slices`.
    #[cfg_attr(
        not(all(target_arch = "aarch64", target_os = "macos")),
        allow(dead_code, reason = "no backend on this host yet")
    )]
    pub(crate) flip_every: Option<u32>,
}

impl Lane {
    /// Why this host can never run the lane (no backend for its OS or arch), or None. Known
    /// without a VM, so a machine can refuse the lane before it picks a kernel for it.
    pub fn no_backend() -> Option<Off> {
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            None
        }
        #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
        {
            Some(unsupported::why())
        }
    }

    /// Makes the process's VM for a machine of `cpus` CPUs over the wasm memory `base..base + len`
    /// (16 KiB aligned, whole 16 KiB units, at most 4 GiB).
    ///
    /// # Safety
    /// The memory stays mapped until the Lane is dropped or remapped, and the host holds no Rust
    /// reference into it while a `LaneCpu` runs: user code writes it.
    pub unsafe fn open(
        base: *mut u8,
        len: usize,
        cpus: u32,
        o: LaneOptions,
    ) -> Result<Arc<Lane>, Off> {
        let cap = ring::cap(std::thread::available_parallelism().map_or(1, NonZeroUsize::get));
        #[cfg(any(test, feature = "test-hooks"))]
        let (host, ring_cap, ring_spin_ns, flip_every) = (
            o.test_host_cpu,
            o.test_ring_cap.unwrap_or(cap),
            o.test_ring_spin_ns.unwrap_or(ring::SPIN_NS),
            o.test_flip_every_slices,
        );
        #[cfg(not(any(test, feature = "test-hooks")))]
        let (host, ring_cap, ring_spin_ns, flip_every) = (None, cap, ring::SPIN_NS, None);
        // SAFETY: the caller's contract is `Vm::open`'s.
        let vm = unsafe { Vm::open(base, len, cpus, o.pool_bytes, host) }?;
        Ok(Arc::new(Lane {
            vm,
            cpus: (0..cpus).map(|_| CpuSlot::default()).collect(),
            bad_logged: AtomicBool::new(false),
            check: o.check,
            broken: Mutex::new(None),
            is_broken: AtomicBool::new(false),
            rings_mode: o.rings,
            ring_cap,
            rings: AtomicU32::new(0),
            ring_spin_ns,
            flip_every,
        }))
    }

    /// Maps new memory in place of the old (a JIT reset). A failure ends the machine at
    /// its next `run`.
    ///
    /// # Safety
    /// As `open`; no `LaneCpu` of this Lane exists, and the old memory stays alive until this
    /// returns.
    pub unsafe fn remap(&self, base: *mut u8, len: usize) {
        let failed = if self.cpus.iter().any(|c| c.claimed.load(Ordering::Acquire)) {
            Some("remap while a CPU of the lane exists".to_string())
        } else {
            // SAFETY: the caller's contract, and no vCPU exists (checked above).
            unsafe { self.vm.remap(base, len) }
                .err()
                .map(|e| format!("remap: {e}"))
        };
        if let Some(why) = failed {
            *self.broken.lock().unwrap_or_else(PoisonError::into_inner) = Some(why);
            self.is_broken.store(true, Ordering::Release);
        }
    }

    pub fn kicker(&self) -> Kicker {
        Kicker {
            cpus: self.cpus.clone(),
        }
    }

    pub fn stats(&self) -> Stats {
        let mut s = Stats::default();
        for c in self.cpus.iter() {
            c.c.add_to(&mut s);
        }
        s
    }

    fn broken(&self) -> Option<String> {
        if !self.is_broken.load(Ordering::Acquire) {
            return None;
        }
        self.broken
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }
}

/// Forces a CPU's vCPU out of its run, from any thread.
#[derive(Clone)]
pub struct Kicker {
    cpus: Arc<[CpuSlot]>,
}

const _: () = {
    const fn shared<T: Send + Sync + Clone>() {}
    shared::<Kicker>();
};

impl Kicker {
    /// Bits were raised in CPU `target`'s word: force its vCPU out unless OUT. After the caller's
    /// SeqCst atomic_or, this SeqCst load is the kicker's half of the Dekker pair.
    pub fn kick(&self, target: u32) {
        let Some(c) = self.cpus.get(target as usize) else {
            return;
        };
        if c.state.load(Ordering::SeqCst) == OUT {
            return;
        }
        if let Some(e) = c
            .exit
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
        {
            e.force_exit();
        }
    }
}

/// One CPU of the machine, used only on that CPU's thread (L1): not `Send`.
pub struct LaneCpu {
    /// Err: this CPU could not be claimed.
    runner: Result<Runner, String>,
    lane: Arc<Lane>,
    index: u32,
    claimed: bool,
    _thread: PhantomData<*const ()>,
}

impl LaneCpu {
    /// CPU `index` of `lane`; its vCPU is made at the first `run`, on the calling thread.
    pub fn new(lane: Arc<Lane>, index: u32) -> Self {
        let claimed = lane
            .cpus
            .get(index as usize)
            .is_some_and(|c| !c.claimed.swap(true, Ordering::AcqRel));
        let runner = if claimed {
            Runner::new(&lane, index)
        } else {
            Err(format!(
                "CPU {index} is not in the lane or is already in use"
            ))
        };
        LaneCpu {
            runner,
            lane,
            index,
            claimed,
            _thread: PhantomData,
        }
    }

    /// The kernel takes the lane at `version` with kwemu's `isa` set: 0, or -EINVAL.
    pub fn select(&mut self, version: u32, _isa: u64) -> i32 {
        if version == WKCPU_VERSION { 0 } else { -EINVAL }
    }

    /// kw_run on the hardware: an `enum kw_event_kind`, `EMULATE`, or `RUN_FATAL`.
    ///
    /// # Safety
    /// The Lane's memory is the caller's wasm memory, alive for the call, with no Rust
    /// reference into it held across the call.
    pub unsafe fn run(&mut self, cpu: u64, regs: u64) -> u32 {
        if let Some(why) = self.lane.broken()
            && let Ok(r) = &mut self.runner
        {
            r.set_fatal(why);
        }
        let Ok(r) = &mut self.runner else {
            return RUN_FATAL;
        };
        let slot = &self.lane.cpus[self.index as usize];
        r.run(&self.lane, slot, cpu, regs).unwrap_or(RUN_FATAL)
    }

    /// This CPU's events come through the ring now.
    #[cfg(any(test, feature = "test-hooks"))]
    pub fn test_in_ring_mode(&self) -> bool {
        self.runner.as_ref().is_ok_and(|r| r.in_ring_mode())
    }

    pub fn set_pgd(&mut self, _cpu: u64, pgd: u64) {
        if let Ok(r) = &mut self.runner {
            r.set_pgd(&self.lane.cpus[self.index as usize], pgd);
        }
    }

    pub fn flush(&mut self, _cpu: u64, start: u64, end: u64) {
        if let Ok(r) = &mut self.runner {
            r.flush(&self.lane.cpus[self.index as usize], start, end);
        }
    }

    /// The vDSO's time map: 24 bytes at `dst` relating the counter to `clock_ns` (wasm_clock).
    /// 0, or -EFAULT when `dst..dst + 24` is outside the memory; any CPU's thread may call it.
    pub fn time_map(&mut self, dst: u64, clock_ns: &dyn Fn() -> u64) -> i32 {
        // A failed remap leaves no memory to write.
        if self.lane.broken().is_some() {
            return -EFAULT;
        }
        if self.lane.vm.time_map(dst, clock_ns) {
            0
        } else {
            -EFAULT
        }
    }

    /// The next shadow fill grants EL0 write, whatever the kernel's PTE allows.
    #[cfg(any(test, feature = "test-hooks"))]
    pub fn test_widen_next_fill(&mut self) {
        if let Ok(r) = &mut self.runner {
            r.widen_next_fill();
        }
    }

    /// Every later range flush leaves `va`'s shadow leaf in place, as a broken flush would.
    #[cfg(any(test, feature = "test-hooks"))]
    pub fn test_keep_through_flush(&mut self, va: u64) {
        if let Ok(r) = &mut self.runner {
            r.keep_through_flush(va);
        }
    }

    /// Check mode's suspects now: leaves allowing more than their PTE, with no flush yet.
    #[cfg(any(test, feature = "test-hooks"))]
    pub fn test_check_suspects(&self) -> usize {
        self.runner.as_ref().map_or(0, |r| r.check_suspects())
    }

    /// This CPU's entries that owed a flush of the whole VM, and its re-levels, so far.
    #[cfg(any(test, feature = "test-hooks"))]
    pub fn test_vm_flush_probe(&self) -> VmFlushProbe {
        self.runner
            .as_ref()
            .map_or(VmFlushProbe::default(), |r| r.vm_flush_probe())
    }

    /// The exit vCPU's TCR_EL1 now, once `run` made it (on this thread).
    #[cfg(any(test, feature = "test-hooks"))]
    pub fn test_tcr(&self) -> Option<u64> {
        self.runner.as_ref().ok().and_then(|r| r.tcr())
    }

    /// Why `run` returned `RUN_FATAL`, for `[host] fatal: native lane: WHY`.
    pub fn fatal(&self) -> Option<&str> {
        match &self.runner {
            Ok(r) => r.fatal(),
            Err(why) => Some(why),
        }
    }
}

impl Drop for LaneCpu {
    fn drop(&mut self) {
        // The vCPU goes first, on this thread (L1), then the CPU is free again.
        self.runner = Err(String::new());
        if self.claimed
            && let Some(c) = self.lane.cpus.get(self.index as usize)
        {
            c.claimed.store(false, Ordering::Release);
        }
    }
}

/// Hosts without a lane backend yet: `open` says why, and nothing else can be reached.
#[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
mod unsupported {
    use std::sync::Arc;

    use super::{CpuSlot, Lane, Off};
    use crate::backend::ExitHandle;
    use crate::features::HostCpu;

    pub(crate) enum CpuExit {}

    impl ExitHandle for CpuExit {
        fn force_exit(&self) {
            match *self {}
        }
    }

    /// `Lane::no_backend`'s reason on this host.
    pub(super) fn why() -> Off {
        if cfg!(target_arch = "aarch64") {
            Off::Failed("the native lane has no backend for this OS yet".into())
        } else {
            Off::NotAarch64
        }
    }

    pub(crate) enum Vm {}

    impl Vm {
        pub(crate) unsafe fn open(
            _: *mut u8,
            _: usize,
            _: u32,
            _: usize,
            _: Option<HostCpu>,
        ) -> Result<Vm, Off> {
            Err(why())
        }

        pub(crate) unsafe fn remap(&self, _: *mut u8, _: usize) -> Result<(), Off> {
            match *self {}
        }

        pub(crate) fn time_map(&self, _: u64, _: &dyn Fn() -> u64) -> bool {
            match *self {}
        }
    }

    pub(crate) enum Runner {}

    impl Runner {
        pub(crate) fn new(lane: &Lane, _: u32) -> Result<Runner, String> {
            match lane.vm {}
        }

        pub(crate) fn run(&mut self, _: &Arc<Lane>, _: &CpuSlot, _: u64, _: u64) -> Option<u32> {
            match *self {}
        }

        #[cfg(any(test, feature = "test-hooks"))]
        pub(crate) fn in_ring_mode(&self) -> bool {
            match *self {}
        }

        pub(crate) fn set_pgd(&mut self, _: &CpuSlot, _: u64) {
            match *self {}
        }

        pub(crate) fn flush(&mut self, _: &CpuSlot, _: u64, _: u64) {
            match *self {}
        }

        pub(crate) fn set_fatal(&mut self, _: String) {
            match *self {}
        }

        #[cfg(any(test, feature = "test-hooks"))]
        pub(crate) fn widen_next_fill(&mut self) {
            match *self {}
        }

        #[cfg(any(test, feature = "test-hooks"))]
        pub(crate) fn keep_through_flush(&mut self, _: u64) {
            match *self {}
        }

        #[cfg(any(test, feature = "test-hooks"))]
        pub(crate) fn check_suspects(&self) -> usize {
            match *self {}
        }

        #[cfg(any(test, feature = "test-hooks"))]
        pub(crate) fn vm_flush_probe(&self) -> super::VmFlushProbe {
            match *self {}
        }

        #[cfg(any(test, feature = "test-hooks"))]
        pub(crate) fn tcr(&self) -> Option<u64> {
            match *self {}
        }

        pub(crate) fn fatal(&self) -> Option<&str> {
            match *self {}
        }
    }
}
