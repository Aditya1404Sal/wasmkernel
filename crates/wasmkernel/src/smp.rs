// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The CPUs of a many-CPU machine (`js/core/cpu.ts`): how many the kernel gets, and the other
//! CPUs, each on a thread of its own with its own Store, instance and task stacks on the kernel's
//! shared memory. CPU 0 keeps every device and runs on the machine's thread.

use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use wasmtime::{Engine, Module, SharedMemory, Store};

use crate::clock::MachineClock;
use crate::console::{Control, Exit};
use crate::cpu::{self, Counts, Cpu};
use crate::jit::{JitBudget, JitConfig};
use crate::load::KernelKind;
use crate::machine::{LaneSlot, Shared};
use crate::mem::{GuestMem, Ram};

/// NR_CPUS of the SMP kernel (`js/core/cpu.ts` MAX_CPUS): a kernel asked for more gets this many.
pub(crate) const MAX_CPUS: u32 = 16;
/// KW_IPI_STOP (kernel asm/irq.h): the stop IPI, which the kernel takes even with interrupts off.
pub(crate) const IPI_STOP: u32 = 1 << 26;
/// KW_IPI_KICK: no handler; it ends a blocking wait, and an idle CPU takes it as an interrupt.
const IPI_KICK: u32 = 1 << 27;
/// `kw_prof`'s version that holds the interrupt words.
pub(crate) const PROF_VERSION: u32 = 2;
/// Where `kw_prof`'s sampling flags are.
pub(crate) const PROF_FLAGS: u64 = 4;
/// Where `kw_prof`'s `irq_word[NR_CPUS]` starts.
const PROF_WORDS: u64 = 56;
/// -ENOSYS: the answer of `wasm_cpu_start` for a CPU that will not run.
const ENOSYS: i32 = -38;
/// How long the end waits for the other CPUs, also after a guest panic.
const END_WAIT: Duration = Duration::from_secs(2);
/// How much longer the end waits for `irq0`.
const WATCH_WAIT: Duration = Duration::from_millis(100);

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The CPUs the kernel runs on for `asked`, with `js/core/kernel.ts`'s lines on `log`: one
/// without SMP, at most `MAX_CPUS`; 0 is 1.
pub(crate) fn cpu_count(asked: u32, kind: KernelKind, log: &dyn Fn(&str)) -> u32 {
    let asked = asked.max(1);
    if asked == 1 {
        return 1;
    }
    if !kind.smp {
        log(&format!(
            "[host] this kernel is not SMP: {asked} CPUs asked, it runs on one"
        ));
        return 1;
    }
    // Other CPUs need a memory they can share; Node cannot start them either.
    if !kind.shared {
        log(&format!(
            "[host] this kernel's memory is not shared: {asked} CPUs asked, it runs on one"
        ));
        return 1;
    }
    if asked > MAX_CPUS {
        log(&format!(
            "[host] {asked} CPUs asked: the SMP kernel runs on at most {MAX_CPUS}"
        ));
        return MAX_CPUS;
    }
    asked
}

/// What the other CPUs are made from: CPU 0's engine, module, memory, clock and JIT setup.
pub(crate) struct SmpParts {
    pub shared: Arc<Shared>,
    pub engine: Engine,
    pub module: Module,
    pub memory: SharedMemory,
    pub cpus: u32,
    pub clock: MachineClock,
    pub jit: JitConfig,
    pub budget: Arc<JitBudget>,
    /// CPU 0's interrupt word, `wasm_host_irqs`.
    pub word0: u64,
    /// The address of `__wasm_init_memory_flag`, 0 without it.
    pub init_flag: u64,
    /// The address of `kw_prof`, None without that export.
    pub prof: Option<u64>,
    /// A restored kernel: it starts its other CPUs only to resume them (`kw_secondary_resume`).
    pub resume: bool,
}

/// What a CPU other than 0 leaves when its thread ends.
pub(crate) struct CpuEnd {
    pub cpu: u32,
    pub counts: Counts,
}

/// The machine's CPUs other than 0.
pub(crate) struct Smp {
    pub(crate) parts: SmpParts,
    /// By CPU: `wasm_cpu_start` took it.
    started: Vec<AtomicBool>,
    /// By CPU: its interrupt word, once it was started; None when `kw_prof` does not tell it.
    words: Mutex<Vec<Option<u64>>>,
    /// CPU 0's run has returned: every CPU ends at its next stop point.
    ending: AtomicBool,
    threads: Mutex<Vec<(u32, JoinHandle<CpuEnd>)>>,
    /// `irq0`, from the first started CPU to the end.
    watcher: Mutex<Option<JoinHandle<()>>>,
    watching: AtomicBool,
}

impl Smp {
    pub(crate) fn new(p: SmpParts) -> Arc<Smp> {
        let n = p.cpus as usize;
        Arc::new(Smp {
            started: (0..n).map(|_| AtomicBool::new(false)).collect(),
            words: Mutex::new(vec![None; n]),
            ending: AtomicBool::new(false),
            threads: Mutex::new(Vec::new()),
            watcher: Mutex::new(None),
            watching: AtomicBool::new(false),
            parts: p,
        })
    }

    pub(crate) fn cpus(&self) -> u32 {
        self.parts.cpus
    }

    pub(crate) fn ending(&self) -> bool {
        self.ending.load(Ordering::Relaxed)
    }

    /// Every CPU other than 0 was started.
    #[cfg(test)]
    pub(crate) fn all_started(&self) -> bool {
        self.started
            .iter()
            .skip(1)
            .all(|s| s.load(Ordering::Relaxed))
    }

    /// `irq0` watches CPU 0's word: CPU 0's idle waits also end on an IPI.
    pub(crate) fn watching(&self) -> bool {
        self.watching.load(Ordering::Relaxed)
    }

    /// `wasm_cpu_start(cpu, idle)` on CPU 0, whose memory `m` is: 0 once CPU `cpu`'s thread
    /// runs, else -38, also past a snapshot's copy (discard). The thread builds the CPU; its
    /// failures end the machine.
    pub(crate) fn start(self: &Arc<Self>, m: &GuestMem, cpu: i32, idle: i64) -> i32 {
        let Some(n) = u32::try_from(cpu)
            .ok()
            .filter(|&n| n >= 1 && n < self.cpus())
        else {
            return ENOSYS;
        };
        let shared = &self.parts.shared;
        // As Node's startCpu: none once the machine has its exit, or a stop is on its way.
        if self.ending()
            || shared.discard.load(Ordering::Relaxed)
            || shared.control.stopping()
            || shared.exited().is_some()
        {
            return ENOSYS;
        }
        let log = |line: &str| shared.log_line(line);
        // Held to the end: one start at a time, and `started` is set only once the thread runs.
        let mut threads = lock(&self.threads);
        if self.started[n as usize].load(Ordering::SeqCst) {
            log(&format!(
                "[host] cannot start CPU {n}: it was started before"
            ));
            return ENOSYS;
        }
        let word = self.word_of(m, n);
        if word.is_none() {
            log(&format!(
                "[host] this kernel's kw_prof has no interrupt words: the end may wait for CPU {n}"
            ));
        }
        lock(&self.words)[n as usize] = word;
        if let Err(e) = self.start_watcher() {
            log(&format!("[host] cannot start CPU {n}: {e}"));
            return ENOSYS;
        }
        let smp = self.clone();
        let spawned = thread::Builder::new()
            .name(format!("cpu-{n}"))
            .spawn(move || cpu_thread(smp, n, idle));
        match spawned {
            Ok(t) => {
                threads.push((n, t));
                self.started[n as usize].store(true, Ordering::SeqCst);
                0
            }
            Err(e) => {
                log(&format!("[host] cannot start CPU {n}: {e}"));
                ENOSYS
            }
        }
    }

    /// Starts `irq0` with the first other CPU, which is the first that can send an IPI.
    fn start_watcher(&self) -> std::io::Result<()> {
        let mut w = lock(&self.watcher);
        if w.is_none() {
            let ctl = self.parts.shared.control.clone();
            let (memory, word0) = (self.parts.memory.clone(), self.parts.word0);
            let t = thread::Builder::new()
                .name("irq0".into())
                .spawn(move || watch_word0(&ctl, &memory, word0))?;
            *w = Some(t);
            self.watching.store(true, Ordering::Relaxed);
        }
        Ok(())
    }

    /// CPU `cpu`'s interrupt word from `kw_prof`: version 2, the word inside memory and aligned.
    fn word_of(&self, m: &GuestMem, cpu: u32) -> Option<u64> {
        let prof = self.parts.prof?;
        if m.read_u32(prof).ok()? != PROF_VERSION {
            return None;
        }
        let at = prof
            .checked_add(PROF_WORDS)?
            .checked_add(4 * u64::from(cpu))?;
        let word = u64::from(m.read_u32(at).ok()?);
        (word.is_multiple_of(4) && word.checked_add(4)? <= m.len()).then_some(word)
    }

    /// A fatal of CPU `cpu`, as `js/core/kernel.ts`'s `fatal` of the message that CPU posts:
    /// the exit when it is the machine's.
    fn fatal(&self, cpu: u32, why: &str) -> Option<Exit> {
        let shared = &self.parts.shared;
        if shared.discard.load(Ordering::Relaxed) {
            return None;
        }
        let why = format!("CPU {cpu}: {why}");
        shared.log_line(&format!("[host] fatal: {why}"));
        let exit = Exit {
            code: 255,
            reason: why,
        };
        cpu::record(shared, exit.clone()).then_some(exit)
    }

    /// Another CPU's run ended before CPU 0's (`js/core/cpu.ts` stopCpu0): stops the machine
    /// with `recorded` when that CPU recorded the exit, then raises the stop IPI on CPU 0's word,
    /// which CPU 0 takes even while it spins with interrupts off, for a CPU that is gone.
    fn stop_cpu0(&self, recorded: Option<Exit>) {
        let p = &self.parts;
        if let Some(exit) = recorded {
            p.shared.control.stop(exit);
        }
        if self.ending() || p.word0 == 0 {
            return;
        }
        // A view of its own: this CPU's Store may be gone (a fatal before its run).
        let (ram, mut store) = (Ram::Shared(p.memory.clone()), Store::new(&p.engine, ()));
        self.raise(&ram.view(&mut store), 0, p.word0, IPI_STOP);
    }

    /// Raises `bits` in CPU `cpu`'s interrupt word at `word` and wakes all its waiters, as the
    /// kernel's `kw_irq_raise` does: CPU 0's word has the watcher's wait too.
    fn raise(&self, m: &GuestMem, cpu: u32, word: u64, bits: u32) {
        let _ = m.or_u32(word, bits);
        let _ = self.parts.memory.atomic_notify(word, u32::MAX);
        // User code on the lane reads no word: its vCPU is forced out (6.5).
        if let LaneSlot::Open(_, kicker, _) = &*self.parts.shared.lane() {
            kicker.kick(cpu);
        }
    }

    /// Ends the other CPUs after CPU 0's run returned: they stop at their next stop point (their
    /// clock among them), and every 1 ms each CPU's word gets a kick and a notify; 2 s at most.
    /// Their ends, by CPU; one line per CPU left (after a panic, a kernel without the D7 fix).
    pub(crate) fn end(&self) -> Vec<CpuEnd> {
        let ended = self.end_within(END_WAIT);
        let log = |line: &str| self.parts.shared.log_line(line);
        for cpu in &ended.left {
            log(&format!(
                "[host] CPU {cpu} did not stop within 2 s; left running"
            ));
        }
        if !ended.watcher {
            log("[host] the interrupt watcher did not stop; left running");
        }
        ended.ends
    }

    /// `end` at a JIT reset (2 s): a CPU left running would spin in the old memory for good, so
    /// it is the text of a fatal.
    pub(crate) fn end_for_reset(&self) -> Result<Vec<CpuEnd>, String> {
        let ended = self.end_within(END_WAIT);
        if let Some(cpu) = ended.left.first() {
            return Err(format!("jit reset: CPU {cpu} did not stop"));
        }
        if !ended.watcher {
            return Err("jit reset: the interrupt watcher did not stop".into());
        }
        Ok(ended.ends)
    }

    fn end_within(&self, wait: Duration) -> Ended {
        self.ending.store(true, Ordering::SeqCst);
        let deadline = Instant::now() + wait;
        let words = lock(&self.words).clone();
        let mut running = std::mem::take(&mut *lock(&self.threads));
        let mut ends = Vec::new();
        let p = &self.parts;
        let (ram, mut store) = (Ram::Shared(p.memory.clone()), Store::new(&p.engine, ()));
        let m = ram.view(&mut store);
        loop {
            for (cpu, _) in &running {
                // An idle CPU with no timer armed reads its clock only to take an interrupt.
                if let Some(w) = words[*cpu as usize] {
                    self.raise(&m, *cpu, w, IPI_KICK);
                }
            }
            let (done, rest): (Vec<_>, Vec<_>) =
                running.into_iter().partition(|(_, t)| t.is_finished());
            running = rest;
            ends.extend(done.into_iter().filter_map(|(_, t)| t.join().ok()));
            if running.is_empty() || Instant::now() >= deadline {
                break;
            }
            thread::sleep(Duration::from_millis(1));
        }
        let mut left: Vec<u32> = running.iter().map(|(cpu, _)| *cpu).collect();
        left.sort_unstable();
        let n = left.len() as u32;
        p.shared.left_running.fetch_add(n, Ordering::Relaxed);
        self.watching.store(false, Ordering::Relaxed);
        let irq0 = lock(&self.watcher).take();
        let until = deadline + WATCH_WAIT;
        let watcher = match irq0 {
            Some(t) => close_watcher(&p.shared.control, &p.memory, p.word0, t, until),
            None => true,
        };
        ends.sort_by_key(|e| e.cpu);
        Ended {
            ends,
            left,
            watcher,
        }
    }
}

/// How the other CPUs ended: their ends, the CPUs left running, and whether `irq0` ended.
struct Ended {
    ends: Vec<CpuEnd>,
    left: Vec<u32>,
    watcher: bool,
}

/// The `irq0` thread (D3.4): in each idle period of CPU 0 it waits on CPU 0's word and ends the
/// period once another CPU raises it. It returns once the watch is closed.
pub(crate) fn watch_word0(ctl: &Control, memory: &SharedMemory, word0: u64) {
    let mut seen = 0;
    while let Some(seq) = ctl.next_idle(seen) {
        seen = seq;
        // A raised word returns at once; a word it cannot wait on ends the watch, never a spin.
        if memory.atomic_wait32(word0, 0, None).is_err() {
            return;
        }
        ctl.ipi();
    }
}

/// Closes the watch and notifies CPU 0's word every 1 ms until `irq0` ends or `deadline`;
/// true when it ended.
fn close_watcher(
    ctl: &Control,
    memory: &SharedMemory,
    word0: u64,
    irq0: JoinHandle<()>,
    deadline: Instant,
) -> bool {
    ctl.close_watch();
    loop {
        // Inside its wait32 only a notify reaches it.
        let _ = memory.atomic_notify(word0, u32::MAX);
        if irq0.is_finished() {
            let _ = irq0.join();
            return true;
        }
        if Instant::now() >= deadline {
            return false;
        }
        thread::sleep(Duration::from_millis(1));
    }
}

/// The thread of CPU `cpu`. A Rust panic on it is that CPU's fatal (255): the machine ends.
fn cpu_thread(smp: Arc<Smp>, cpu: u32, idle: i64) -> CpuEnd {
    let ran = panic::catch_unwind(AssertUnwindSafe(|| run_secondary(&smp, cpu, idle)));
    ran.unwrap_or_else(|p| {
        let recorded = smp.fatal(cpu, &format!("host panic: {}", cpu::panic_text(&*p)));
        smp.stop_cpu0(recorded);
        CpuEnd {
            cpu,
            counts: Counts::default(),
        }
    })
}

/// Builds CPU `cpu`, runs it until the machine ends, drops it (rule T1).
fn run_secondary(smp: &Arc<Smp>, cpu: u32, idle: i64) -> CpuEnd {
    let mut end = CpuEnd {
        cpu,
        counts: Counts::default(),
    };
    if smp.ending() {
        return end;
    }
    let recorded = match Cpu::secondary(smp, cpu, idle) {
        Ok(mut c) => {
            let recorded = c.run_secondary();
            end.counts = c.counts();
            recorded
        }
        Err(why) => smp.fatal(cpu, &why),
    };
    smp.stop_cpu0(recorded);
    end
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::api::{Command, Machine};
    use crate::console::{Control, Wake};
    use crate::machine::tests::{Sink, lookup};
    use crate::machine::{Initrd, Options};
    use crate::mem::Ram;
    use crate::testdir::TempDir;
    use std::io;
    use std::path::{Path, PathBuf};
    use std::sync::mpsc;
    use wasmtime::{MemoryType, Store};

    /// CPU 0's word in the watcher tests.
    const WORD: u64 = 1024;
    const LONG: Option<Duration> = Some(Duration::from_secs(30));
    const SHORT: Option<Duration> = Some(Duration::from_millis(20));

    /// A shared memory, a Control and the real `irq0` loop on the word at `WORD`.
    struct Watched {
        engine: Engine,
        memory: SharedMemory,
        ctl: Arc<Control>,
        irq0: Option<JoinHandle<()>>,
    }

    impl Watched {
        fn new() -> Watched {
            let engine = Engine::new(&crate::engine::config()).unwrap();
            let memory = SharedMemory::new(&engine, MemoryType::shared(1, 1)).unwrap();
            let ctl = Control::new();
            let (c, m) = (ctl.clone(), memory.clone());
            let irq0 = thread::spawn(move || watch_word0(&c, &m, WORD));
            Watched {
                engine,
                memory,
                ctl,
                irq0: Some(irq0),
            }
        }

        /// The memory as a CPU thread sees it.
        fn ram(&self) -> (Ram, Store<()>) {
            (
                Ram::Shared(self.memory.clone()),
                Store::new(&self.engine, ()),
            )
        }
    }

    impl Drop for Watched {
        fn drop(&mut self) {
            if let Some(t) = self.irq0.take() {
                let ended = close_watcher(
                    &self.ctl,
                    &self.memory,
                    WORD,
                    t,
                    Instant::now() + LONG.unwrap(),
                );
                assert!(ended || thread::panicking(), "irq0 did not end");
            }
        }
    }

    /// Another CPU's IPI to CPU 0: an OR into its word, then a notify.
    fn raise(memory: &SharedMemory, m: &GuestMem) {
        m.or_u32(WORD, 1 << 2).unwrap();
        memory.atomic_notify(WORD, 1).unwrap();
    }

    #[test]
    fn an_ipi_racing_the_idle_entry_still_ends_the_wait() {
        const ROUNDS: u32 = 10_000;
        let w = Watched::new();
        let (go, go_rx) = mpsc::channel::<()>();
        let (sent_tx, sent) = mpsc::channel::<()>();
        let (engine, memory) = (w.engine.clone(), w.memory.clone());
        let sender = thread::spawn(move || {
            let (ram, mut store) = (Ram::Shared(memory.clone()), Store::new(&engine, ()));
            let m = ram.view(&mut store);
            let mut x = 0x9e37_79b9_7f4a_7c15_u64;
            for () in go_rx {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                // 0 to 50 µs after CPU 0 cleared the word: before, inside or after its entry.
                let at = Instant::now() + Duration::from_nanos(x % 50_001);
                while Instant::now() < at {
                    std::hint::spin_loop();
                }
                raise(&memory, &m);
                if sent_tx.send(()).is_err() {
                    return;
                }
            }
        });
        let (ram, mut store) = w.ram();
        let m = ram.view(&mut store);
        let pending = || m.load_u32(WORD).is_ok_and(|v| v != 0);
        let timeout = Duration::from_secs(1);
        for round in 0..ROUNDS {
            m.and_u32(WORD, 0).unwrap();
            go.send(()).unwrap();
            let t = Instant::now();
            let wake = w.ctl.wait_idle_watched(Some(timeout), &pending);
            // A wait that ran to its timeout lost the wake, whatever it reports then.
            let took = t.elapsed();
            assert!(
                wake == Wake::Ipi && took < timeout,
                "round {round}: {wake:?} after {took:?}"
            );
            sent.recv().unwrap();
        }
        drop(go);
        sender.join().unwrap();
    }

    #[test]
    fn an_ipi_while_cpu_0_runs_ends_the_next_idle_at_once() {
        let w = Watched::new();
        let (ram, mut store) = w.ram();
        let m = ram.view(&mut store);
        let pending = || m.load_u32(WORD).is_ok_and(|v| v != 0);
        // An idle period puts the watcher in its wait, where the IPI wakes it while CPU 0 runs.
        assert_eq!(w.ctl.wait_idle_watched(SHORT, &pending), Wake::Timeout);
        thread::sleep(Duration::from_millis(20));
        raise(&w.memory, &m);
        thread::sleep(Duration::from_millis(20));
        let t = Instant::now();
        assert_eq!(w.ctl.wait_idle_watched(LONG, &pending), Wake::Ipi);
        assert!(t.elapsed() < Duration::from_secs(1), "{:?}", t.elapsed());
        // The raised word alone ends the wait, without a watcher.
        let lone = Control::new();
        let t = Instant::now();
        assert_eq!(lone.wait_idle_watched(LONG, &pending), Wake::Ipi);
        assert!(t.elapsed() < Duration::from_secs(1), "{:?}", t.elapsed());
    }

    #[test]
    fn a_closed_watch_opens_again_for_the_next_core() {
        let mut w = Watched::new();
        let irq0 = w.irq0.take().unwrap();
        w.ctl.close_watch();
        ends(irq0);
        w.ctl.reopen_watch();
        let (c, memory) = (w.ctl.clone(), w.memory.clone());
        w.irq0 = Some(thread::spawn(move || watch_word0(&c, &memory, WORD)));
        let (ram, mut store) = w.ram();
        let m = ram.view(&mut store);
        raise(&w.memory, &m);
        // Only the new watcher can end this wait: `pending` says nothing.
        let quiet = || false;
        let wait = Some(Duration::from_secs(5));
        assert_eq!(w.ctl.wait_idle_watched(wait, &quiet), Wake::Ipi);
    }

    #[test]
    fn a_watched_wait_without_an_ipi_sleeps() {
        let w = Watched::new();
        let (ram, mut store) = w.ram();
        let m = ram.view(&mut store);
        let pending = || m.load_u32(WORD).is_ok_and(|v| v != 0);
        for round in 0..5 {
            let t = Instant::now();
            let wake = w.ctl.wait_idle_watched(SHORT, &pending);
            assert_eq!(wake, Wake::Timeout, "round {round}");
            assert!(t.elapsed() >= SHORT.unwrap(), "round {round}");
        }
    }

    /// Waits up to 5 s for `t` to end.
    fn ends(t: JoinHandle<()>) {
        let since = Instant::now();
        while !t.is_finished() {
            assert!(since.elapsed() < Duration::from_secs(5), "irq0 did not end");
            thread::sleep(Duration::from_millis(1));
        }
        t.join().unwrap();
    }

    #[test]
    fn the_watcher_ends_when_closed_even_inside_its_wait() {
        let mut w = Watched::new();
        let quiet = || false;
        // An idle period puts the watcher in its wait32 on the word, which a close cannot end.
        assert_eq!(w.ctl.wait_idle_watched(SHORT, &quiet), Wake::Timeout);
        thread::sleep(Duration::from_millis(30));
        let irq0 = w.irq0.take().unwrap();
        w.ctl.close_watch();
        thread::sleep(Duration::from_millis(50));
        assert!(!irq0.is_finished(), "it was not inside its wait");
        w.memory.atomic_notify(WORD, 1).unwrap();
        ends(irq0);
        assert_eq!(w.ctl.next_idle(0), None);
        // One that waits for an idle period ends on the close alone.
        let mut w = Watched::new();
        let irq0 = w.irq0.take().unwrap();
        w.ctl.close_watch();
        ends(irq0);
    }

    /// `UNKERNEL_TEST_SMP_KERNEL` with the base shell beside it on each of `counts` CPUs, CPU
    /// `cpu`'s `sched_yield` panicking: the machine ends 255 with that text, every CPU stopped.
    fn a_host_panic_ends_the_machine(cpu: u32, counts: &[u32]) {
        let Some(kernel) = std::env::var_os("UNKERNEL_TEST_SMP_KERNEL").map(PathBuf::from) else {
            eprintln!("skipped: set UNKERNEL_TEST_SMP_KERNEL");
            return;
        };
        let base = kernel.with_file_name("initramfs").join("base.cpio");
        if !base.is_file() {
            eprintln!("skipped: no initramfs/base.cpio beside UNKERNEL_TEST_SMP_KERNEL");
            return;
        }
        let dir = TempDir::new();
        for &cpus in counts {
            ends_255(&kernel, &base, &dir, cpus, cpu);
        }
    }

    fn ends_255(kernel: &Path, base: &Path, dir: &TempDir, cpus: u32, cpu: u32) {
        let opts = Options {
            kernel: Some(kernel.to_path_buf()),
            initrd: Initrd::File(base.to_path_buf()),
            cache_dir: Some(dir.cache()),
            cpus,
            panic_on_yield: Some(cpu),
            ..Options::default()
        };
        let log = Sink::default();
        let (o, g) = (Box::new(io::sink()), Box::new(log.clone()));
        let m = Machine::start_in(opts.clone(), lookup(&opts), Control::new(), o, g)
            .unwrap_or_else(|e| panic!("the machine starts: {e:?} {}", log.text()));
        // A busy loop per CPU: the panicking CPU runs user code, so it yields. The answer does
        // not matter.
        let each: Vec<String> = (1..=cpus).map(|n| n.to_string()).collect();
        let busy = format!(
            "for c in {}; do (i=0; while [ $i -lt 200000 ]; do i=$((i+1)); done) & done; wait",
            each.join(" ")
        );
        let limit = Duration::from_secs(180);
        let cmd = Command::new("sh").args(["-c", busy.as_str()]);
        let _ = m.exec(&cmd.open_timeout(limit).run_timeout(limit));
        let exit = m.wait_timeout(Duration::from_secs(5));
        let why = format!("CPU {cpu}: host panic: test panic");
        let text = log.text();
        let got = exit.map(|e| (e.code, e.reason));
        assert_eq!(got, Some((255, why.clone())), "{cpus} CPUs: {text}");
        assert!(text.contains(&format!("[host] fatal: {why}\n")), "{text}");
        assert!(!text.contains("did not stop"), "{text}");
    }

    #[test]
    fn a_host_panic_on_a_secondary_cpu_ends_the_machine() {
        a_host_panic_ends_the_machine(1, &[2, 4]);
    }

    #[test]
    fn a_host_panic_on_cpu_0_ends_the_machine() {
        a_host_panic_ends_the_machine(0, &[1, 2, 4]);
    }

    /// 2 CPUs over a module with no exports, whose CPU 1 would fail at its build.
    fn bare_smp(ctl: Arc<Control>) -> Arc<Smp> {
        let engine = Engine::new(&crate::engine::config()).unwrap();
        let memory = SharedMemory::new(&engine, MemoryType::shared(1, 1)).unwrap();
        let module = Module::new(&engine, "(module)").unwrap();
        let shared = Shared::new(ctl, Box::new(io::sink()), Box::new(io::sink()));
        Smp::new(SmpParts {
            shared: Arc::new(shared),
            engine,
            module,
            memory,
            cpus: 2,
            clock: MachineClock::new(),
            jit: JitConfig {
                enabled: false,
                tuning: Default::default(),
                fma: false,
                wide_mul: false,
            },
            budget: JitBudget::new(0),
            word0: WORD,
            init_flag: 0,
            prof: None,
            resume: false,
        })
    }

    #[test]
    fn no_cpu_starts_after_a_stop_or_an_exit() {
        for recorded in [false, true] {
            let ctl = Control::new();
            let smp = bare_smp(ctl.clone());
            let exit = Exit {
                code: 0,
                reason: "halt".into(),
            };
            match recorded {
                true => assert!(smp.parts.shared.exit_once(exit)),
                false => ctl.stop(exit),
            }
            let p = &smp.parts;
            let (ram, mut store) = (Ram::Shared(p.memory.clone()), Store::new(&p.engine, ()));
            assert_eq!(smp.start(&ram.view(&mut store), 1, 0), ENOSYS, "{recorded}");
            assert!(!smp.all_started(), "{recorded}");
            assert!(smp.end().is_empty(), "{recorded}");
        }
    }

    fn count(asked: u32, smp: bool, shared: bool) -> (u32, String) {
        let lines = Mutex::new(String::new());
        let log = |l: &str| {
            let mut s = lock(&lines);
            s.push_str(l);
            s.push('\n');
        };
        let kind = KernelKind {
            smp,
            shared,
            lane: false,
        };
        let n = cpu_count(asked, kind, &log);
        (n, lines.into_inner().unwrap())
    }

    #[test]
    fn the_cpu_count_follows_node() {
        for (asked, smp, want) in [
            (0, true, 1),
            (1, true, 1),
            (2, true, 2),
            (4, true, 4),
            (16, true, 16),
            (0, false, 1),
            (1, false, 1),
        ] {
            assert_eq!(
                count(asked, smp, smp),
                (want, String::new()),
                "{asked} {smp}"
            );
        }
        assert_eq!(
            count(17, true, true),
            (
                16,
                "[host] 17 CPUs asked: the SMP kernel runs on at most 16\n".into()
            )
        );
        assert_eq!(
            count(2, false, false),
            (
                1,
                "[host] this kernel is not SMP: 2 CPUs asked, it runs on one\n".into()
            )
        );
        assert_eq!(
            count(2, true, false),
            (
                1,
                "[host] this kernel's memory is not shared: 2 CPUs asked, it runs on one\n".into()
            )
        );
    }
}
