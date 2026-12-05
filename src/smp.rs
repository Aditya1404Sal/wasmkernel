// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The CPUs of a many-CPU machine (`js/core/cpu.ts`): how many the kernel gets, and the other
//! CPUs, each on a thread of its own with its own Store, instance and task stacks on the kernel's
//! shared memory. CPU 0 keeps every device and runs on the machine's thread.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use wasmtime::{Engine, Module, SharedMemory};

use crate::console::Exit;
use crate::cpu::{self, Counts, Cpu};
use crate::jit::{JitBudget, JitConfig};
use crate::load::KernelKind;
use crate::machine::Shared;
use crate::mem::GuestMem;

/// NR_CPUS of the SMP kernel (`js/core/cpu.ts` MAX_CPUS): a kernel asked for more gets this many.
pub(crate) const MAX_CPUS: u32 = 16;
/// KW_IPI_STOP (kernel asm/irq.h): the stop IPI, which the kernel takes even with interrupts off.
#[allow(dead_code)] // raised on CPU 0's word when another CPU ends the machine (Task 8)
pub(crate) const IPI_STOP: u32 = 1 << 26;
/// `kw_prof`'s version that holds the interrupt words.
const PROF_VERSION: u32 = 2;
/// Where `kw_prof`'s `irq_word[NR_CPUS]` starts.
const PROF_WORDS: u64 = 56;
/// -ENOSYS: the answer of `wasm_cpu_start` for a CPU that will not run.
const ENOSYS: i32 = -38;
/// How long the end waits for the other CPUs.
const END_WAIT: Duration = Duration::from_secs(2);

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
    pub t0: Instant,
    pub jit: JitConfig,
    pub budget: Arc<JitBudget>,
    /// CPU 0's interrupt word, `wasm_host_irqs`.
    #[allow(dead_code)] // the stop bit of a CPU that ends the machine (Task 8)
    pub word0: u64,
    /// The address of `__wasm_init_memory_flag`, 0 without it.
    pub init_flag: u64,
    /// The address of `kw_prof`, None without that export.
    pub prof: Option<u64>,
}

/// What a CPU other than 0 leaves when its thread ends.
#[allow(dead_code)] // read by the stats lines (Task 10)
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
}

impl Smp {
    pub(crate) fn new(p: SmpParts) -> Arc<Smp> {
        let n = p.cpus as usize;
        Arc::new(Smp {
            started: (0..n).map(|_| AtomicBool::new(false)).collect(),
            words: Mutex::new(vec![None; n]),
            ending: AtomicBool::new(false),
            threads: Mutex::new(Vec::new()),
            parts: p,
        })
    }

    pub(crate) fn cpus(&self) -> u32 {
        self.parts.cpus
    }

    pub(crate) fn ending(&self) -> bool {
        self.ending.load(Ordering::Relaxed)
    }

    /// `wasm_cpu_start(cpu, idle)` on CPU 0, whose memory `m` is: 0 once CPU `cpu`'s thread
    /// runs, else -38. The thread builds the CPU; its failures end the machine.
    pub(crate) fn start(self: &Arc<Self>, m: &GuestMem, cpu: i32, idle: i64) -> i32 {
        let Some(n) = u32::try_from(cpu)
            .ok()
            .filter(|&n| n >= 1 && n < self.cpus())
        else {
            return ENOSYS;
        };
        if self.ending() {
            return ENOSYS;
        }
        let log = |line: &str| self.parts.shared.log_line(line);
        if self.started[n as usize].swap(true, Ordering::SeqCst) {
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
        let smp = self.clone();
        let spawned = thread::Builder::new()
            .name(format!("cpu-{n}"))
            .spawn(move || run_secondary(smp, n, idle));
        match spawned {
            Ok(t) => {
                lock(&self.threads).push((n, t));
                0
            }
            Err(e) => {
                log(&format!("[host] cannot start CPU {n}: {e}"));
                ENOSYS
            }
        }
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

    /// A fatal of CPU `cpu`, as `js/core/kernel.ts`'s `fatal` of the message that CPU posts.
    fn fatal(&self, cpu: u32, why: &str) {
        let shared = &self.parts.shared;
        let why = format!("CPU {cpu}: {why}");
        shared.log_line(&format!("[host] fatal: {why}"));
        let exit = Exit {
            code: 255,
            reason: why,
        };
        if cpu::record(shared, exit.clone()) {
            shared.control.stop(exit);
        }
    }

    /// Ends the other CPUs after CPU 0's run returned: they stop at their next stop point, and
    /// a CPU waiting on its word is woken every 1 ms; 2 s at most. Their ends, by CPU.
    pub(crate) fn end(&self) -> Vec<CpuEnd> {
        self.ending.store(true, Ordering::SeqCst);
        let deadline = Instant::now() + END_WAIT;
        let words: Vec<u64> = lock(&self.words).iter().flatten().copied().collect();
        let mut running = std::mem::take(&mut *lock(&self.threads));
        let mut ends = Vec::new();
        loop {
            for &w in &words {
                let _ = self.parts.memory.atomic_notify(w, u32::MAX);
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
        for (cpu, _) in running {
            self.parts.shared.log_line(&format!(
                "[host] CPU {cpu} did not stop within 2 s; left running"
            ));
        }
        ends.sort_by_key(|e| e.cpu);
        ends
    }
}

/// The thread of CPU `cpu`: builds it, runs it until the machine ends, drops it (rule T1).
fn run_secondary(smp: Arc<Smp>, cpu: u32, idle: i64) -> CpuEnd {
    let mut end = CpuEnd {
        cpu,
        counts: Counts::default(),
    };
    if smp.ending() {
        return end;
    }
    match Cpu::secondary(&smp, cpu, idle) {
        Ok(mut c) => {
            c.run_secondary();
            end.counts = c.counts();
        }
        Err(why) => smp.fatal(cpu, &why),
    }
    end
}

#[cfg(test)]
mod tests {
    use super::*;

    fn count(asked: u32, smp: bool, shared: bool) -> (u32, String) {
        let lines = Mutex::new(String::new());
        let log = |l: &str| {
            let mut s = lock(&lines);
            s.push_str(l);
            s.push('\n');
        };
        let n = cpu_count(asked, KernelKind { smp, shared }, &log);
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
