// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The host side of kwemu's JIT (`.agents/rust.md`, JIT). kwemu writes a small wasm module into
//! guest memory; the host compiles it and puts its function `f` into a slot of the kernel's
//! function table, which kwemu then calls with `call_indirect`. A free puts the slot's first
//! content back.
//!
//! wasmtime frees a module only when its Store ends. So a budget limits how many modules the
//! machine's Stores take together; after that kwemu runs new code on its interpreter.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::future::Future;
use std::pin::pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::task::{Context, Poll, Waker};
use std::time::Instant;

use wasmtime::{
    Caller, Engine, Extern, ExternType, Func, FuncType, Instance, Linker, Module, Ref, Store,
    StoreLimits, StoreLimitsBuilder, Table, ValType,
};

use crate::console::Control;
use crate::mem::Ram;

const U: &str = "unkernel";
/// kwemu's emit buffer is 32 KiB; a module much larger is not from kwemu (`js/core/jit.ts`).
pub(crate) const MAX_JIT_MODULE: u64 = 1 << 20;
/// Available, 32-bit memory, the kernel's table as `env.table`, SIMD: offered whenever the JIT is.
pub(crate) const BASE_CAPS: i32 = 1 | 2 | 16 | 32;
/// The kernel's memory is shared: compiled modules import it as a shared memory.
pub(crate) const CAP_SHARED: i32 = 8;
/// The engine's relaxed multiply-adds are fused (`fma_fused`).
const CAP_FMA: i32 = 64;
/// Tail calls between kwemu's functions and modules.
const CAP_TAIL: i32 = 128;
/// Module format v2.
const CAP_V2: i32 = 256;
/// Compiled code enters the next compiled module itself; needs `CAP_TAIL`.
const CAP_CHAIN: i32 = 512;
/// The engine compiles `i64.mul_wide_u` and `_s`, which kwemu uses for UMULH and SMULH.
const CAP_WIDE_MUL: i32 = 1024;
/// Compiles before the cost is judged: the first ones carry the engine's warm-up.
const COST_MIN_COMPILES: u64 = 64;
/// From this cost on compiles count as slow, and kwemu doubles its compile threshold (Node's value).
const COST_SLOW_US_PER_KIB: f64 = 68.0;
/// Slow compiles count as normal again only below this, so the answer does not flip on noise.
const COST_NORMAL_US_PER_KIB: f64 = 54.0;
/// The budget when `Options::jit_budget` is not set, for the whole machine. A module costs about
/// 95 KiB of host memory (measured 2026-11-25), so this keeps the JIT's memory under 1 GiB.
pub(crate) const DEFAULT_JIT_BUDGET: u32 = 1 << 13;
/// Instances of a Store beside its JIT modules: the kernel, and room to spare.
const OTHER_INSTANCES: usize = 16;
/// Failure lines logged before going quiet, as in `js/core/jit.ts`.
const MAX_LOGGED: u32 = 5;

/// The JIT counters of one CPU, for `--stats`.
#[derive(Default, Clone, Debug)]
pub(crate) struct JitStats {
    /// The kernel called `kw_host_jit_caps`: its kwemu has the JIT.
    pub asked: bool,
    pub compiled: u64,
    /// Slots that hold a compiled module now.
    pub live: u64,
    pub max_live: u64,
    /// Slots given back, and modules replaced by a compile into an installed slot.
    pub freed: u64,
    /// Compiles that failed, and frees of slots the host did not install.
    pub failed: u64,
    /// Compiles refused because the budget was used up.
    pub refused: u64,
    pub compile_ns: u64,
    pub max_compile_ns: u64,
    /// Bytes of wasm in the compiled modules.
    pub bytes: u64,
}

/// What the `KW_JIT_*` variables choose, as in `js/core/jit.ts`; read once, into `Options`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JitTuning {
    tail: bool,
    v2: bool,
    chain: bool,
    cost_pin: Option<i32>,
}

impl Default for JitTuning {
    /// No variable set.
    fn default() -> Self {
        Self::from_env(|_| None)
    }
}

impl JitTuning {
    /// `env` reads a variable. A value other than the ones each variable takes counts as unset.
    pub fn from_env(env: impl Fn(&str) -> Option<String>) -> Self {
        let is = |name: &str, value: &str| env(name).as_deref() == Some(value);
        // wasmtime always has tail calls, so only KW_JIT_TAIL=0 turns them off.
        let tail = !is("KW_JIT_TAIL", "0");
        Self {
            tail,
            v2: is("KW_JIT_V2", "1"),
            chain: tail && !is("KW_JIT_CHAIN", "0"),
            cost_pin: match env("KW_JIT_COST").as_deref() {
                Some("1") => Some(1),
                Some("2") => Some(2),
                _ => None,
            },
        }
    }

    /// `kw_host_jit_caps` with the JIT on; `fma` and `wide_mul` are the probes' answers.
    pub(crate) fn caps(&self, fma: bool, wide_mul: bool) -> i32 {
        let bit = |on: bool, cap: i32| if on { cap } else { 0 };
        BASE_CAPS
            | bit(fma, CAP_FMA)
            | bit(wide_mul, CAP_WIDE_MUL)
            | bit(self.tail, CAP_TAIL)
            | bit(self.v2, CAP_V2)
            | bit(self.chain, CAP_CHAIN)
    }

    /// `KW_JIT_COST=1|2`: the compile result whatever compiles cost.
    pub(crate) fn cost_pin(&self) -> Option<i32> {
        self.cost_pin
    }
}

/// Node's `FMA_PROBE` before its function bodies: a (f64x2.relaxed_madd), b (f64x2.relaxed_nmadd),
/// c and d (the same on f32x4), each of three parameters.
const FMA_PROBE_HEAD: [u8; 54] = [
    0, 97, 115, 109, 1, 0, 0, 0, 1, 15, 2, 0x60, 3, 0x7c, 0x7c, 0x7c, 1, 0x7c, 0x60, 3, 0x7d, 0x7d,
    0x7d, 1, 0x7d, 3, 5, 4, 0, 0, 1, 1, 7, 17, 4, 1, 97, 0, 0, 1, 98, 0, 1, 1, 99, 0, 2, 1, 100, 0,
    3, 10, 85, 4,
];

/// Node's `fmaBody`: lane 0 of relaxed op `op` over the three parameters splatted (`t`: 0x7c
/// f64, 0x7d f32).
fn fma_body(t: u8, op: u8) -> [u8; 21] {
    let (splat, lane) = if t == 0x7c {
        (0x14, 0x21)
    } else {
        (0x13, 0x1f)
    };
    [
        20, 0, 0x20, 0, 0xfd, splat, 0x20, 1, 0xfd, splat, 0x20, 2, 0xfd, splat, 0xfd, op, 2, 0xfd,
        lane, 0, 0x0b,
    ]
}

/// Whether the engine's relaxed multiply-adds are fused, as Node's `jitFma`: x * x - y with
/// operands whose fused result (2^-54, 2^-24) differs from the unfused one (0). An error is false.
fn probe_fma(engine: &Engine) -> bool {
    let wasm = [
        &FMA_PROBE_HEAD[..],
        &fma_body(0x7c, 0x87),
        &fma_body(0x7c, 0x88),
        &fma_body(0x7d, 0x85),
        &fma_body(0x7d, 0x86),
    ]
    .concat();
    let fused = || -> wasmtime::Result<bool> {
        let module = Module::new(engine, &wasm)?;
        let mut store = Store::new(engine, ());
        let i = Instance::new(&mut store, &module, &[])?;
        let a = i.get_typed_func::<(f64, f64, f64), f64>(&mut store, "a")?;
        let b = i.get_typed_func::<(f64, f64, f64), f64>(&mut store, "b")?;
        let c = i.get_typed_func::<(f32, f32, f32), f32>(&mut store, "c")?;
        let d = i.get_typed_func::<(f32, f32, f32), f32>(&mut store, "d")?;
        let (x, y) = (1.0 + 2f64.powi(-27), 1.0 + 2f64.powi(-26));
        let (fx, fy) = (1.0 + 2f32.powi(-12), 1.0 + 2f32.powi(-11));
        Ok(a.call(&mut store, (x, x, -y))? == 2f64.powi(-54)
            && b.call(&mut store, (x, x, y))? == -2f64.powi(-54)
            && c.call(&mut store, (fx, fx, -fy))? == 2f32.powi(-24)
            && d.call(&mut store, (fx, fx, fy))? == -2f32.powi(-24))
    };
    fused().unwrap_or(false)
}

/// `probe_fma` once per process: every Engine of the host has the same settings. It runs
/// outside any import, so no second Store runs inside a host call.
pub(crate) fn fma_fused(engine: &Engine) -> bool {
    static FUSED: OnceLock<bool> = OnceLock::new();
    *FUSED.get_or_init(|| probe_fma(engine))
}

/// Node's WIDE_MUL_PROBE (js/core/jit.ts:249-256): one function that runs `i64.mul_wide_u` and
/// `i64.mul_wide_s` and drops the results.
const WIDE_MUL_PROBE: [u8; 40] = [
    0, 97, 115, 109, 1, 0, 0, 0, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0, 10, 20, 1, 18, 0, 66, 0, 66, 0,
    0xfc, 0x15, 26, 26, 66, 0, 66, 0, 0xfc, 0x16, 26, 26, 11,
];

/// Whether the engine compiles the wide multiplies, as Node's validation of the probe.
fn probe_wide_mul(engine: &Engine) -> bool {
    Module::new(engine, WIDE_MUL_PROBE).is_ok()
}

/// `probe_wide_mul` once per process, like `fma_fused`.
pub(crate) fn wide_mul(engine: &Engine) -> bool {
    static WIDE: OnceLock<bool> = OnceLock::new();
    *WIDE.get_or_init(|| probe_wide_mul(engine))
}

/// `kw_host_jit_compile`'s answer to a compile that worked, and the new `slow`: the pin, else 0
/// (no opinion) for the first compiles, then 2 while compiles are slow, else 1.
fn cost_result(
    pin: Option<i32>,
    compiled: u64,
    compile_ns: u64,
    bytes: u64,
    slow: bool,
) -> (i32, bool) {
    if let Some(pin) = pin {
        return (pin, slow);
    }
    if compiled < COST_MIN_COMPILES || bytes == 0 {
        return (0, slow);
    }
    let us = (compile_ns as f64 / 1000.0) / (bytes as f64 / 1024.0);
    let limit = if slow {
        COST_NORMAL_US_PER_KIB
    } else {
        COST_SLOW_US_PER_KIB
    };
    let slow = us >= limit;
    (if slow { 2 } else { 1 }, slow)
}

/// What every CPU's JIT is set up with: the same on each.
#[derive(Clone, Copy, Debug)]
pub(crate) struct JitConfig {
    pub enabled: bool,
    pub tuning: JitTuning,
    /// The FMA probe passed (`fma_fused`).
    pub fma: bool,
    /// The wide multiply probe passed (`wide_mul`).
    pub wide_mul: bool,
}

/// The modules the machine's Stores may keep, together: one count for every CPU.
pub(crate) struct JitBudget {
    limit: usize,
    kept: AtomicUsize,
    /// The budget line was logged: once per machine.
    logged: AtomicBool,
    /// At the budget a JIT reset is asked for (D3.11), woken through this; None: the interpreter.
    resets: Option<Arc<Control>>,
    /// A compile was refused and a reset is wanted.
    want: AtomicBool,
}

impl JitBudget {
    #[cfg(test)]
    pub(crate) fn new(limit: usize) -> Arc<JitBudget> {
        JitBudget::with_resets(limit, None)
    }

    /// A budget whose end asks for a JIT reset, which `control` wakes CPU 0 for.
    pub(crate) fn with_resets(limit: usize, resets: Option<Arc<Control>>) -> Arc<JitBudget> {
        Arc::new(JitBudget {
            limit,
            kept: AtomicUsize::new(0),
            logged: AtomicBool::new(false),
            resets,
            want: AtomicBool::new(false),
        })
    }

    pub(crate) fn limit(&self) -> usize {
        self.limit
    }

    /// The budget ends in a JIT reset rather than the interpreter.
    pub(crate) fn resets(&self) -> bool {
        self.resets.is_some()
    }

    /// Set when `take` failed and resets are on.
    pub(crate) fn want_reset(&self) -> bool {
        self.want.load(Ordering::Relaxed)
    }

    /// After a reset: no Store keeps a module, and none is wanted.
    pub(crate) fn reset(&self) {
        self.kept.store(0, Ordering::SeqCst);
        self.want.store(false, Ordering::SeqCst);
    }

    /// A compile was refused: with resets on, one is wanted and CPU 0 is woken for it once;
    /// false when the budget ends on the interpreter.
    fn refused(&self) -> bool {
        let Some(control) = &self.resets else {
            return false;
        };
        if !self.want.swap(true, Ordering::SeqCst) {
            control.wake_snapshot();
        }
        true
    }

    /// Asks for a reset as a refused compile does.
    #[cfg(test)]
    pub(crate) fn force(&self) {
        self.refused();
    }

    /// Takes one module of the budget; false when it is used up.
    fn take(&self) -> bool {
        self.kept
            .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |k| {
                (k < self.limit).then_some(k + 1)
            })
            .is_ok()
    }

    /// Gives back a module that `take` counted and no Store kept.
    fn give(&self) {
        self.kept.fetch_sub(1, Ordering::SeqCst);
    }
}

/// The JIT state of one CPU, kept in the data of its Store.
pub(crate) struct JitHost {
    enabled: bool,
    budget: Arc<JitBudget>,
    tuning: JitTuning,
    /// The FMA probe passed (`fma_fused`).
    fma: bool,
    /// The wide multiply probe passed (`wide_mul`).
    wide_mul: bool,
    /// The compiles were judged slow (`cost_result`).
    slow: bool,
    /// Modules given to this Store. It keeps each one until it ends, also after a free.
    kept: u32,
    attached: Option<(Ram, Table)>,
    /// Slot -> the function it held before the first compile into it (kwemu's stub).
    saved: HashMap<u32, Func>,
    stats: JitStats,
    limits: StoreLimits,
    log: Vec<String>,
    failures_logged: u32,
}

impl JitHost {
    pub(crate) fn new(cfg: JitConfig, budget: Arc<JitBudget>) -> Self {
        let instances = budget.limit.saturating_add(OTHER_INSTANCES);
        Self {
            enabled: cfg.enabled,
            budget,
            tuning: cfg.tuning,
            fma: cfg.fma,
            wide_mul: cfg.wide_mul,
            slow: false,
            kept: 0,
            attached: None,
            saved: HashMap::new(),
            stats: JitStats::default(),
            limits: StoreLimitsBuilder::new().instances(instances).build(),
            log: Vec::new(),
            failures_logged: 0,
        }
    }

    /// A JIT with this one's setup and budget and nothing compiled, for a new Store.
    pub(crate) fn fresh(&self) -> JitHost {
        let cfg = JitConfig {
            enabled: self.enabled,
            tuning: self.tuning,
            fma: self.fma,
            wide_mul: self.wide_mul,
        };
        JitHost::new(cfg, self.budget.clone())
    }

    pub(crate) fn budget(&self) -> &Arc<JitBudget> {
        &self.budget
    }

    /// The kernel's memory and function table: after instantiation, before `_start`.
    pub(crate) fn attach(&mut self, ram: Ram, table: Table) {
        self.attached = Some((ram, table));
    }

    pub(crate) fn stats(&self) -> &JitStats {
        &self.stats
    }

    /// The host's lines since the last call: an import cannot reach the log itself.
    pub(crate) fn take_log(&mut self) -> Vec<String> {
        std::mem::take(&mut self.log)
    }

    fn caps(&mut self) -> i32 {
        self.stats.asked = true;
        match &self.attached {
            Some((ram, _)) if self.enabled => {
                let shared = if ram.shared().is_some() {
                    CAP_SHARED
                } else {
                    0
                };
                self.tuning.caps(self.fma, self.wide_mul) | shared
            }
            _ => 0,
        }
    }

    fn failed(&mut self, what: String) {
        self.stats.failed += 1;
        if self.failures_logged < MAX_LOGGED {
            self.failures_logged += 1;
            let last = if self.failures_logged == MAX_LOGGED {
                " (further JIT messages suppressed)"
            } else {
                ""
            };
            self.log.push(format!("[host] jit: {what}{last}"));
        }
    }

    fn count_live(&mut self) {
        self.stats.live = self.saved.len() as u64;
        self.stats.max_live = self.stats.max_live.max(self.stats.live);
    }
}

/// Store data that holds a `JitHost`. `Send`, because wasmtime's async imports ask for it.
pub(crate) trait HasJit: Send {
    fn jit(&mut self) -> &mut JitHost;
    /// The machine is in a snapshot's discard mode: compiles are refused.
    fn discarding(&self) -> bool {
        false
    }
}

/// Sets the Store's instance limit to the machine's budget plus 16. The limits on memories and
/// tables stay wasmtime's: they count what a module defines, and a JIT module imports both.
pub(crate) fn limit_instances<T: HasJit + 'static>(store: &mut Store<T>) {
    store.limiter(|data| &mut data.jit().limits);
}

/// Defines unkernel.kw_host_jit_caps ()->i32, kw_host_jit_compile (i64,i64,i32,i32)->i32, kw_host_jit_free (i32)->().
pub(crate) fn add_jit_imports<T: HasJit + 'static>(linker: &mut Linker<T>) -> wasmtime::Result<()> {
    linker.func_wrap(U, "kw_host_jit_caps", |mut c: Caller<'_, T>| {
        c.data_mut().jit().caps()
    })?;
    // `flags` bit 0 asks a lazy engine to compile at once; Cranelift always has.
    linker.func_wrap_async(
        U,
        "kw_host_jit_compile",
        |mut c: Caller<'_, T>, (ptr, len, slot, _flags): (i64, i64, i32, i32)| {
            // Async in form only: wasmtime refuses the synchronous `Instance::new` on this Store.
            // No await: the task cannot suspend here (R3).
            Box::new(async move { compile_import(&mut c, ptr as u64, len as u64, slot) })
        },
    )?;
    linker.func_wrap(U, "kw_host_jit_free", |mut c: Caller<'_, T>, slot: i32| {
        free(&mut c, slot)
    })?;
    Ok(())
}

/// `kw_host_jit_compile`: the cost answer (0, 1 or 2) when the module is installed, else -1
/// and the slot is as it was.
fn compile_import<T: HasJit + 'static>(
    c: &mut Caller<'_, T>,
    ptr: u64,
    len: u64,
    slot: i32,
) -> i32 {
    if c.data().discarding() {
        return -1;
    }
    let j = c.data_mut().jit();
    if !j.budget.take() {
        if !j.budget.refused() && !j.budget.logged.swap(true, Ordering::SeqCst) {
            j.log.push(format!(
                "[host] JIT budget used up ({} modules): new code runs on the interpreter",
                j.budget.limit
            ));
        }
        j.stats.refused += 1;
        return -1;
    }
    let kept = j.kept;
    let t = Instant::now();
    let done = compile(c, ptr, len, slot);
    let ns = u64::try_from(t.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let j = c.data_mut().jit();
    // A module turned down before the Store saw it uses no budget.
    if j.kept == kept {
        j.budget.give();
    }
    j.stats.compile_ns = j.stats.compile_ns.saturating_add(ns);
    j.stats.max_compile_ns = j.stats.max_compile_ns.max(ns);
    j.count_live();
    match done {
        Ok(()) => {
            let s = &j.stats;
            let pin = j.tuning.cost_pin();
            let (answer, slow) = cost_result(pin, s.compiled, s.compile_ns, s.bytes, j.slow);
            j.slow = slow;
            answer
        }
        Err(why) => {
            j.failed(format!("compile into slot {slot} failed: {why}"));
            -1
        }
    }
}

/// Checks the range, the slot and the module, instantiates it, puts `f` into the slot. An error
/// leaves the slot as it was.
fn compile<T: HasJit + 'static>(
    c: &mut Caller<'_, T>,
    ptr: u64,
    len: u64,
    slot: i32,
) -> Result<(), String> {
    let j = c.data_mut().jit();
    let Some((ram, table)) = j.attached.clone().filter(|_| j.enabled) else {
        return Err("the JIT is off".into());
    };
    if len == 0 || len > MAX_JIT_MODULE {
        return Err(format!("bad module length {len}"));
    }
    let wasm = ram
        .view(&mut *c)
        .get(ptr, len)
        .map_err(|_| format!("the module at {ptr:#x}+{len} is outside memory"))?
        .to_vec();
    // Slot 0 is the null function. The slot must hold one: kwemu's stub, or a module of ours.
    let index = u32::try_from(slot).ok().filter(|&s| s != 0);
    let first = index.and_then(|i| table.get(&mut *c, u64::from(i)));
    let (Some(index), Some(Ref::Func(Some(first)))) = (index, first) else {
        return Err("the slot holds no function".into());
    };
    // kwemu calls a slot as f(x, cpu, irqp, jl: i64) -> i64; another type would trap there.
    let params = std::iter::repeat_n(ValType::I64, 4);
    let jit_fn = FuncType::new(c.engine(), params, [ValType::I64]);
    if !FuncType::eq(&first.ty(&*c), &jit_fn) {
        return Err("the slot holds a function of another type".into());
    }

    let module = Module::from_binary(c.engine(), &wasm).map_err(|e| reason(&e))?;
    let mut imports = Vec::new();
    for import in module.imports() {
        imports.push(match (import.module(), import.name(), import.ty()) {
            ("env", "memory", ExternType::Memory(_)) => ram.to_extern(),
            ("env", "table", ExternType::Table(_)) => Extern::Table(table),
            (m, n, _) => return Err(format!("the import {m}.{n} is not allowed")),
        });
    }
    match module.get_export("f") {
        Some(ExternType::Func(ty)) if FuncType::eq(&ty, &jit_fn) => {}
        Some(ExternType::Func(_)) => return Err("the export f has another type".into()),
        _ => return Err("the module exports no function f".into()),
    }

    // From here the Store keeps the module, also when its instantiation fails.
    c.data_mut().jit().kept += 1;
    let instance = {
        let mut starting = pin!(Instance::new_async(&mut *c, &module, &imports));
        match starting
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        {
            Poll::Ready(r) => r.map_err(|e| reason(&e))?,
            // kwemu's modules have no start function. The drop ends one that suspended.
            Poll::Pending => return Err("the module suspended while it started".into()),
        }
    };
    let f = instance
        .get_func(&mut *c, "f")
        .ok_or("the module exports no function f")?;
    table
        .set(&mut *c, u64::from(index), Ref::Func(Some(f)))
        .map_err(|e| reason(&e))?;

    let j = c.data_mut().jit();
    // An installed slot keeps its first content; the module it held counts as freed.
    match j.saved.entry(index) {
        Entry::Occupied(_) => j.stats.freed += 1,
        Entry::Vacant(slot) => {
            slot.insert(first);
        }
    }
    j.stats.compiled += 1;
    j.stats.bytes += len;
    Ok(())
}

/// `kw_host_jit_free`: puts the slot's first content back. Only slots the host installed.
fn free<T: HasJit + 'static>(c: &mut Caller<'_, T>, slot: i32) {
    let j = c.data_mut().jit();
    let first = u32::try_from(slot)
        .ok()
        .and_then(|index| j.saved.remove(&index).map(|first| (index, first)));
    let (Some((index, first)), Some(&(_, table))) = (first, j.attached.as_ref()) else {
        j.failed(format!(
            "free of slot {slot}, which holds no compiled module"
        ));
        return;
    };
    let put_back = table.set(&mut *c, u64::from(index), Ref::Func(Some(first)));
    let j = c.data_mut().jit();
    match put_back {
        Ok(()) => j.stats.freed += 1,
        Err(e) => j.failed(format!("free of slot {slot} failed: {}", reason(&e))),
    }
    j.count_live();
}

/// One line for a log line: the first cause of the error.
fn reason(e: &wasmtime::Error) -> String {
    let text = e.root_cause().to_string();
    text.lines().next().unwrap_or_default().to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::future::{Future, poll_fn};
    use std::pin::pin;
    use std::sync::Arc;
    use std::task::{Context, Poll, Waker};

    use wasmtime::{Caller, Engine, Instance, Linker, Memory, Module, Ref, Store, Table};

    struct Data(JitHost);
    impl HasJit for Data {
        fn jit(&mut self) -> &mut JitHost {
            &mut self.0
        }
    }

    /// The test "kernel": a memory of one page, a table of 8 slots with a stub in slots 1 to 6,
    /// and exports that call the three JIT imports and a slot.
    const KERNEL: &str = r#"(module
      (type $f (func (param i64 i64 i64 i64) (result i64)))
      (import "unkernel" "kw_host_jit_caps" (func $caps (result i32)))
      (import "unkernel" "kw_host_jit_compile" (func $compile (param i64 i64 i32 i32) (result i32)))
      (import "unkernel" "kw_host_jit_free" (func $free (param i32)))
      (import "test" "suspend" (func $suspend))
      (memory (export "memory") 1)
      (table (export "__indirect_function_table") 8 funcref)
      (func $stub (type $f) (i64.const -1))
      (elem (i32.const 1) func $stub $stub $stub $stub $stub $stub)
      (func (export "suspending") (type $f) (call $suspend) (i64.const -2))
      (func (export "caps") (result i32) (call $caps))
      (func (export "compile") (param i64 i64 i32) (result i32)
        (call $compile (local.get 0) (local.get 1) (local.get 2) (i32.const 0)))
      (func (export "free") (param i32) (call $free (local.get 0)))
      (func (export "call") (param i32 i64) (result i64)
        (call_indirect (type $f)
          (local.get 1) (i64.const 0) (i64.const 0) (i64.const 0) (local.get 0))))"#;

    /// Where the tests put a JIT module in guest memory.
    const AT: u64 = 4096;

    /// Polls `f` once. A `Pending` is a task that suspends outside `wasm_switch_to` (rule R3).
    fn now<F: Future>(f: F) -> F::Output {
        let mut f = pin!(f);
        match f.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
            Poll::Ready(v) => v,
            Poll::Pending => panic!("a JIT import suspended"),
        }
    }

    struct K {
        store: Store<Data>,
        inst: Instance,
        memory: Memory,
        table: Table,
    }

    fn k_with(enabled: bool, budget: u32, tuning: JitTuning) -> K {
        k_on(enabled, JitBudget::new(budget as usize), tuning)
    }

    /// A `K` whose JIT takes from `budget`, which other `K`s may share.
    fn k_on(enabled: bool, budget: Arc<JitBudget>, tuning: JitTuning) -> K {
        let engine = Engine::new(&crate::engine::config()).unwrap();
        let module = Module::new(&engine, KERNEL).unwrap();
        let mut linker = Linker::new(&engine);
        add_jit_imports(&mut linker).unwrap();
        // An import that suspends once, as `wasm_switch_to` does.
        linker
            .func_wrap_async("test", "suspend", |_: Caller<'_, Data>, (): ()| {
                Box::new(async {
                    let mut suspended = false;
                    poll_fn(|_| match std::mem::replace(&mut suspended, true) {
                        true => Poll::Ready(()),
                        false => Poll::Pending,
                    })
                    .await
                })
            })
            .unwrap();
        let fma = fma_fused(&engine);
        let cfg = JitConfig {
            enabled,
            tuning,
            fma,
            wide_mul: wide_mul(&engine),
        };
        let mut store = Store::new(&engine, Data(JitHost::new(cfg, budget)));
        limit_instances(&mut store);
        let inst = now(linker.instantiate_async(&mut store, &module)).unwrap();
        let memory = inst.get_memory(&mut store, "memory").unwrap();
        let table = inst
            .get_table(&mut store, "__indirect_function_table")
            .unwrap();
        store.data_mut().0.attach(Ram::Plain(memory), table);
        K {
            store,
            inst,
            memory,
            table,
        }
    }

    fn k(enabled: bool) -> K {
        k_with(enabled, 1000, JitTuning::default())
    }

    fn k_budget(budget: u32) -> K {
        k_with(true, budget, JitTuning::default())
    }

    /// The JIT on, with the `KW_JIT_*` variables `vars` and no others.
    fn k_env(vars: &[(&str, &str)]) -> K {
        k_with(true, 1000, tuning(vars))
    }

    fn tuning(vars: &[(&str, &str)]) -> JitTuning {
        let vars: HashMap<String, String> = vars
            .iter()
            .map(|&(k, v)| (k.to_string(), v.to_string()))
            .collect();
        JitTuning::from_env(|k| vars.get(k).cloned())
    }

    /// Bit 6 as the probe answers it on this machine.
    fn fma_bit() -> i32 {
        if fma_fused(&Engine::new(&crate::engine::config()).unwrap()) {
            64
        } else {
            0
        }
    }

    impl K {
        fn caps(&mut self) -> i32 {
            let f = self
                .inst
                .get_typed_func::<(), i32>(&mut self.store, "caps")
                .unwrap();
            now(f.call_async(&mut self.store, ())).unwrap()
        }

        /// Calls the import with any range; an error here is a trap of the import.
        fn compile_raw(&mut self, ptr: u64, len: u64, slot: i32) -> i32 {
            let f = self
                .inst
                .get_typed_func::<(i64, i64, i32), i32>(&mut self.store, "compile")
                .unwrap();
            now(f.call_async(&mut self.store, (ptr as i64, len as i64, slot))).unwrap()
        }

        /// Copies `module` into guest memory and asks the host to compile it into `slot`.
        fn compile(&mut self, module: &[u8], slot: i32) -> i32 {
            let at = AT as usize;
            self.memory.data_mut(&mut self.store)[at..at + module.len()].copy_from_slice(module);
            self.compile_raw(AT, module.len() as u64, slot)
        }

        fn free(&mut self, slot: i32) {
            let f = self
                .inst
                .get_typed_func::<i32, ()>(&mut self.store, "free")
                .unwrap();
            now(f.call_async(&mut self.store, slot)).unwrap()
        }

        /// Calls the function in `slot` as kwemu does, with `call_indirect`.
        fn call(&mut self, slot: i32, a: i64) -> i64 {
            let f = self
                .inst
                .get_typed_func::<(i32, i64), i64>(&mut self.store, "call")
                .unwrap();
            now(f.call_async(&mut self.store, (slot, a))).unwrap()
        }

        fn stats(&self) -> &JitStats {
            self.store.data().0.stats()
        }

        /// The host's log lines so far; taken, as every `sched_yield`, `poll_oneoff` and
        /// `Cpu::run` take them.
        fn log(&mut self) -> String {
            self.store.data_mut().0.take_log().join("\n")
        }
    }

    fn wat(text: &str) -> Vec<u8> {
        wat::parse_str(text).unwrap()
    }

    /// An export `f` of kwemu's type, for modules that are bad in another way.
    const F: &str = r#"(func (export "f") (param i64 i64 i64 i64) (result i64) (i64.const 7))"#;

    /// A JIT module as kwemu makes it: both imports, and `f` returns `a + k`.
    fn good(k: i64) -> Vec<u8> {
        wat(&format!(
            r#"(module
              (import "env" "memory" (memory 0))
              (import "env" "table" (table 0 funcref))
              (func (export "f") (param i64 i64 i64 i64) (result i64)
                (i64.add (local.get 0) (i64.const {k}))))"#
        ))
    }

    #[test]
    fn caps_follow_the_probe_and_the_environment() {
        let f = fma_bit();
        let w = 1024;
        assert_eq!(k(true).caps(), 51 | f | 128 | 512 | w);
        #[cfg(target_arch = "aarch64")]
        assert_eq!(k(true).caps(), 1779);
        for (vars, caps) in [
            (&[("KW_JIT_TAIL", "1")][..], 51 | f | 128 | 512 | w),
            (&[("KW_JIT_TAIL", "0")], 51 | f | w),
            (&[("KW_JIT_CHAIN", "0")], 51 | f | 128 | w),
            (&[("KW_JIT_V2", "1")], 51 | f | 128 | 256 | 512 | w),
            // Chaining needs tail calls.
            (&[("KW_JIT_TAIL", "0"), ("KW_JIT_CHAIN", "1")], 51 | f | w),
        ] {
            assert_eq!(k_env(vars).caps(), caps, "{vars:?}");
        }
        assert_eq!(k(false).caps(), 0);
        assert_eq!(unattached().caps(), 0);
        // A host whose probe failed does not offer the bit.
        let cfg = JitConfig {
            enabled: true,
            tuning: JitTuning::default(),
            fma: false,
            wide_mul: false,
        };
        assert_eq!(
            JitTuning::default().caps(cfg.fma, cfg.wide_mul),
            51 | 128 | 512
        );
    }

    #[test]
    fn the_wide_mul_probe_compiles_on_this_engine() {
        assert!(probe_wide_mul(
            &Engine::new(&crate::engine::config()).unwrap()
        ));
        let mut off = crate::engine::config();
        off.wasm_wide_arithmetic(false);
        assert!(!probe_wide_mul(&Engine::new(&off).unwrap()));
    }

    #[test]
    fn wide_multiply_gives_the_high_words() {
        let engine = Engine::new(&crate::engine::config()).unwrap();
        let wasm = wat(r#"(module
              (func (export "umulh") (param i64 i64) (result i64)
                (i64.mul_wide_u (local.get 0) (local.get 1)) (return))
              (func (export "smulh") (param i64 i64) (result i64)
                (i64.mul_wide_s (local.get 0) (local.get 1)) (return)))"#);
        let module = Module::new(&engine, wasm).unwrap();
        let mut store = Store::new(&engine, ());
        let i = Instance::new(&mut store, &module, &[]).unwrap();
        let mut hi = |name: &str, a: i64, b: i64| {
            i.get_typed_func::<(i64, i64), i64>(&mut store, name)
                .unwrap()
                .call(&mut store, (a, b))
                .unwrap()
        };
        assert_eq!(hi("umulh", -1, -1) as u64, 0xFFFF_FFFF_FFFF_FFFE);
        assert_eq!(hi("umulh", 1 << 63, 4), 2);
        assert_eq!(hi("smulh", -1, -1), 0);
        assert_eq!(hi("smulh", i64::MIN, 2), -1);
        assert_eq!(hi("smulh", i64::MIN, i64::MIN), 0x4000_0000_0000_0000);
    }

    /// A JIT on with a budget of 8, attached to no kernel.
    fn unattached() -> JitHost {
        let cfg = JitConfig {
            enabled: true,
            tuning: JitTuning::default(),
            fma: true,
            wide_mul: true,
        };
        JitHost::new(cfg, JitBudget::new(8))
    }

    #[test]
    fn odd_jit_variables_count_as_unset() {
        for vars in [
            [("KW_JIT_COST", "3")],
            [("KW_JIT_COST", "")],
            [("KW_JIT_V2", "true")],
            [("KW_JIT_V2", "")],
            [("KW_JIT_TAIL", "no")],
            [("KW_JIT_TAIL", "")],
            [("KW_JIT_CHAIN", "")],
        ] {
            assert_eq!(tuning(&vars), JitTuning::default(), "{vars:?}");
        }
    }

    #[test]
    fn the_fma_probe_is_fused_where_cranelift_fuses() {
        let fused = probe_fma(&Engine::new(&crate::engine::config()).unwrap());
        #[cfg(target_arch = "aarch64")]
        assert!(fused);
        #[cfg(target_arch = "x86_64")]
        assert_eq!(
            fused,
            is_x86_feature_detected!("avx") && is_x86_feature_detected!("fma")
        );
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        let _ = fused;
        // An engine that refuses the probe's module answers false.
        let mut no_relaxed = crate::engine::config();
        no_relaxed.wasm_relaxed_simd(false);
        assert!(!probe_fma(&Engine::new(&no_relaxed).unwrap()));
    }

    /// f tail-calls slot 4 with kwemu's type, as a chained module enters the next one.
    const CHAIN: &str = r#"(module (type $t (func (param i64 i64 i64 i64) (result i64)))
      (import "env" "memory" (memory 0)) (import "env" "table" (table 0 funcref))
      (func (export "f") (type $t)
        (return_call_indirect (type $t)
          (local.get 0) (local.get 1) (local.get 2) (local.get 3) (i32.const 4))))"#;

    /// A v2-shaped module: type 0 for every function, a mutable global, `return_call` both
    /// ways, only f exported.
    const V2: &str = r#"(module (type $t (func (param i64 i64 i64 i64) (result i64)))
      (import "env" "memory" (memory 0)) (import "env" "table" (table 0 funcref))
      (global $hops (mut i32) (i32.const 0))
      (func $f (export "f") (type $t)
        (global.set $hops (i32.add (global.get $hops) (i32.const 1)))
        (return_call $c (local.get 0) (local.get 1) (local.get 2) (local.get 3)))
      (func $c (type $t)
        (if (result i64) (i64.lt_u (local.get 0) (i64.const 30))
          (then (return_call $f
            (i64.add (local.get 0) (i64.const 10)) (local.get 1) (local.get 2) (local.get 3)))
          (else (i64.add (i64.mul (local.get 0) (i64.const 1000))
            (i64.extend_i32_u (global.get $hops)))))))"#;

    #[test]
    fn a_chained_module_jumps_through_the_kernels_table() {
        let mut t = k(true);
        assert_eq!(t.compile(&wat(CHAIN), 3), 0);
        assert_eq!(t.compile(&good(1), 4), 0);
        assert_eq!(t.call(3, 10), 11);
        // The kernel's stub, reached by a tail call into another instance.
        t.free(4);
        assert_eq!(t.call(3, 10), -1);
        // The table is read at each call: the jump reaches the new module.
        assert_eq!(t.compile(&good(5), 4), 0);
        assert_eq!(t.call(3, 10), 15);
    }

    #[test]
    fn a_v2_shaped_module_installs_and_runs() {
        let mut t = k(true);
        assert_eq!(t.compile(&wat(V2), 3), 0);
        // Three hops through f and c.
        assert_eq!(t.call(3, 10), 30003);
    }

    #[test]
    fn the_cost_rule_follows_node() {
        let k100 = 100 * 1024; // (pin, compiled, compile_ns, bytes, slow) -> (answer, slow)
        assert_eq!(cost_result(None, 63, 1 << 40, k100, false), (0, false));
        assert_eq!(cost_result(None, 64, 6_800_000, k100, false), (2, true)); // 68 us/KiB
        assert_eq!(cost_result(None, 64, 6_790_000, k100, false), (1, false)); // 67.9
        assert_eq!(cost_result(None, 64, 5_400_000, k100, true), (2, true)); // 54: still slow
        assert_eq!(cost_result(None, 64, 5_390_000, k100, true), (1, false)); // 53.9: back to 1
        assert_eq!(cost_result(None, 64, 1 << 40, 0, true), (0, true));
        assert_eq!(cost_result(Some(1), 500, 1 << 40, k100, true), (1, true));
        assert_eq!(cost_result(Some(2), 1, 0, 0, false), (2, false));
    }

    #[test]
    fn compile_results_follow_the_cost_rule() {
        let mut t = k(true);
        for i in 0..63 {
            assert_eq!(t.compile(&good(i), 1 + (i as i32) % 6), 0, "compile {i}");
        }
        // A Cranelift compile costs far over 68 us/KiB.
        assert_eq!(t.compile(&good(63), 1 + 63 % 6), 2);
        assert_eq!(t.stats().compiled, 64);
        let mut t = k_env(&[("KW_JIT_COST", "1")]);
        assert_eq!(t.compile(&good(1), 3), 1);
    }

    #[test]
    fn compile_installs_and_free_restores() {
        let mut t = k(true);
        assert_eq!(t.call(3, 10), -1);
        assert_eq!(t.compile(&good(1), 3), 0);
        assert_eq!(t.call(3, 10), 11);
        t.free(3);
        assert_eq!(t.call(3, 10), -1);
        assert_eq!(
            (t.stats().compiled, t.stats().live, t.stats().freed),
            (1, 0, 1)
        );
    }

    #[test]
    fn recompile_into_an_installed_slot_keeps_the_first_stub() {
        let mut t = k(true);
        assert_eq!(t.compile(&good(1), 3), 0);
        assert_eq!(t.compile(&good(2), 3), 0);
        assert_eq!(t.call(3, 10), 12);
        t.free(3);
        assert_eq!(t.call(3, 10), -1);
    }

    #[test]
    fn compile_rejects_bad_ranges() {
        let mut t = k(true);
        for (ptr, len) in [
            (0u64, 0u64),
            (0, MAX_JIT_MODULE + 1),
            (65_000, 4_000),
            (u64::MAX, 8),
        ] {
            assert!(t.compile_raw(ptr, len, 3) < 0);
        }
        assert!(t.compile(&good(1), 0) < 0); // slot 0
        assert!(t.compile(&good(1), 7) < 0); // a null slot
        assert!(t.compile(&good(1), 99) < 0); // outside the table
        assert_eq!(t.call(3, 10), -1);
        assert_eq!(t.stats().compiled, 0);
    }

    #[test]
    fn bad_modules_fail_without_a_trap() {
        let mut t = k(true);
        assert!(t.compile(b"\0asm\x01\0\0\0garbage", 3) < 0);
        assert!(
            t.compile(
                &wat(r#"(module (import "env" "other" (func)) (func (export "f")))"#),
                3
            ) < 0
        ); // a foreign import
        assert!(t.compile(&wat(r#"(module (import "env" "memory" (memory 0)))"#), 3) < 0); // no export f
        assert_eq!(t.stats().failed, 3);
        assert_eq!(t.call(3, 10), -1);
    }

    #[test]
    fn budget_refuses_and_the_guest_goes_on() {
        let mut t = k_budget(2);
        assert_eq!(t.compile(&good(1), 1), 0);
        assert_eq!(t.compile(&good(1), 2), 0);
        assert!(t.compile(&good(1), 3) < 0);
        assert_eq!(t.stats().refused, 1);
        assert_eq!(t.call(3, 10), -1);
        assert_eq!(t.log().matches("JIT budget used up").count(), 1);
    }

    #[test]
    fn the_jit_budget_is_one_per_machine() {
        // Two CPUs' JITs on one budget of 3.
        let budget = JitBudget::new(3);
        let mut a = k_on(true, budget.clone(), JitTuning::default());
        let mut b = k_on(true, budget, JitTuning::default());
        assert_eq!(a.compile(&good(1), 1), 0);
        assert_eq!(b.compile(&good(2), 1), 0);
        assert_eq!(a.compile(&good(3), 2), 0);
        assert!(b.compile(&good(4), 2) < 0);
        assert!(a.compile(&good(5), 3) < 0);
        assert_eq!((a.stats().refused, b.stats().refused), (1, 1));
        assert_eq!((a.stats().compiled, b.stats().compiled), (2, 1));
        let logs = format!("{}\n{}", a.log(), b.log());
        let line = "[host] JIT budget used up (3 modules): new code runs on the interpreter";
        assert_eq!(logs.matches(line).count(), 1, "{logs}");
        assert_eq!(b.call(1, 10), 12);
    }

    #[test]
    fn free_of_a_slot_the_host_did_not_install_changes_nothing() {
        let mut t = k(true);
        t.free(4);
        assert_eq!(t.call(4, 1), -1);
        assert_eq!(t.stats().freed, 0);
    }

    #[test]
    fn an_f_of_another_type_fails_and_uses_no_budget() {
        let mut t = k_budget(1);
        // kwemu's call_indirect would trap on each of these.
        for f in [
            r#"(func (export "f"))"#,
            r#"(func (export "f") (param i64 i64 i64 i64) (result i32) (i32.const 7))"#,
            r#"(func (export "f") (param i64 i64 i64) (result i64) (i64.const 7))"#,
            r#"(func (export "f") (param i32 i64 i64 i64) (result i64) (i64.const 7))"#,
            r#"(func (export "f") (param i64 i64 i64 i64) (result i64 i64) (i64.const 7) (i64.const 7))"#,
        ] {
            let module = wat(&format!(
                r#"(module (import "env" "memory" (memory 0)) {f})"#
            ));
            assert!(t.compile(&module, 3) < 0, "{f}");
        }
        assert_eq!(t.call(3, 10), -1);
        assert_eq!((t.stats().compiled, t.stats().failed), (0, 5));
        // None of them used the budget of 1.
        assert_eq!(t.compile(&good(1), 3), 0);
        assert_eq!(t.call(3, 10), 11);
    }

    #[test]
    fn a_slot_that_holds_a_function_of_another_type_is_refused() {
        let mut t = k_budget(1);
        // Slot 5 gets a kernel function of the type () -> i32.
        let caps = t.inst.get_func(&mut t.store, "caps").unwrap();
        t.table.set(&mut t.store, 5, Ref::Func(Some(caps))).unwrap();
        assert!(t.compile(&good(1), 5) < 0);
        assert_eq!((t.stats().compiled, t.stats().failed), (0, 1));
        // The slot keeps its content: the function in it answers as `caps` does.
        let held = t.table.get(&mut t.store, 5).unwrap();
        let held = held.unwrap_func().unwrap().typed::<(), i32>(&t.store);
        let caps =
            JitTuning::default().caps(fma_fused(t.store.engine()), wide_mul(t.store.engine()));
        assert_eq!(
            now(held.unwrap().call_async(&mut t.store, ())).unwrap(),
            caps
        );
        // The refusal used no budget, and a free of that slot changes nothing.
        t.free(5);
        assert_eq!(t.compile(&good(1), 3), 0);
        let held = t.table.get(&mut t.store, 5).unwrap();
        assert!(
            held.unwrap_func()
                .unwrap()
                .typed::<(), i32>(&t.store)
                .is_ok()
        );
    }

    #[test]
    fn the_budget_line_is_printed_once_and_names_the_budget() {
        let mut t = k_budget(1);
        assert_eq!(t.compile(&good(1), 1), 0);
        assert_eq!(t.log(), "");
        for _ in 0..3 {
            assert!(t.compile(&good(1), 2) < 0);
        }
        assert_eq!(
            t.log(),
            "[host] JIT budget used up (1 modules): new code runs on the interpreter"
        );
        // A refusal is not a failure, takes no compile time, and the installed code still runs.
        assert_eq!((t.stats().refused, t.stats().failed), (3, 0));
        assert_eq!(t.call(1, 10), 11);
        // A free gives no budget back: the Store still holds the module.
        t.free(1);
        assert!(t.compile(&good(1), 1) < 0);
        assert_eq!(t.log(), "");
    }

    #[test]
    fn odd_slots_and_values_never_trap() {
        let mut t = k(true);
        for slot in [-1, i32::MIN, 8, i32::MAX] {
            assert!(t.compile(&good(1), slot) < 0);
            t.free(slot);
        }
        t.free(0);
        t.free(7);
        // A range that ends exactly at the end of memory is in memory, and is not a module.
        assert!(t.compile_raw(65_536 - 8, 8, 3) < 0);
        assert!(t.compile_raw(65_536, 1, 3) < 0);
        assert!(t.compile_raw(1 << 40, 8, 3) < 0);
        assert_eq!(t.stats().compiled, 0);
        // Slot 0 is refused also when it holds a function.
        let any = t.inst.get_func(&mut t.store, "suspending").unwrap();
        t.table.set(&mut t.store, 0, Ref::Func(Some(any))).unwrap();
        assert!(t.compile(&good(1), 0) < 0);
        // The length limit comes before the range.
        let mut t = k(true);
        assert!(t.compile_raw(0, MAX_JIT_MODULE + 1, 3) < 0);
        assert!(t.log().ends_with("bad module length 1048577"));
        for slot in 1..=6 {
            assert_eq!(t.call(slot, 10), -1);
        }
    }

    #[test]
    fn counters_follow_compiles_and_frees() {
        let mut t = k(true);
        assert!(!t.stats().asked);
        t.caps();
        assert!(t.stats().asked);
        let (a, b) = (good(1), good(2));
        assert_eq!(t.compile(&a, 1), 0);
        assert_eq!(t.compile(&b, 2), 0);
        // A second compile into slot 1 replaces a module: that one counts as freed.
        assert_eq!(t.compile(&b, 1), 0);
        let s = t.stats().clone();
        assert_eq!(
            (s.compiled, s.live, s.max_live, s.freed, s.failed),
            (3, 2, 2, 1, 0)
        );
        assert_eq!(s.bytes, (a.len() + 2 * b.len()) as u64);
        assert!(s.compile_ns >= s.max_compile_ns && s.max_compile_ns > 0);
        t.free(1);
        t.free(2);
        t.free(2);
        let s = t.stats();
        assert_eq!((s.live, s.max_live, s.freed, s.failed), (0, 2, 3, 1));
    }

    #[test]
    fn a_module_with_a_wrong_import_type_or_a_wrong_f_fails() {
        let mut t = k(true);
        // env.memory as a function, a memory larger than the kernel's, f as a global.
        for bad in [
            format!(r#"(module (import "env" "memory" (func)) {F})"#),
            format!(r#"(module (import "env" "memory" (memory 2)) {F})"#),
            format!(r#"(module (import "env" "table" (table 0 externref)) {F})"#),
            r#"(module (global (export "f") i32 (i32.const 0)))"#.to_string(),
        ] {
            assert!(t.compile(&wat(&bad), 3) < 0, "{bad}");
        }
        assert_eq!((t.stats().failed, t.stats().compiled), (4, 0));
        assert_eq!(t.call(3, 10), -1);
    }

    #[test]
    fn a_module_that_fails_or_suspends_while_it_starts_never_suspends_the_import() {
        let mut t = k(true);
        // A start function that traps, and data outside memory.
        for bad in [
            format!(r#"(module (func $s unreachable) (start $s) {F})"#),
            format!(
                r#"(module (import "env" "memory" (memory 0)) (data (i32.const 65530) "0123456789") {F})"#
            ),
        ] {
            assert!(t.compile(&wat(&bad), 3) < 0, "{bad}");
        }
        assert!(
            t.log().ends_with("wasm trap: out of bounds memory access"),
            "the modules did not fail while they started"
        );
        // A start function that reaches an import which suspends, through the kernel's table.
        let suspending = t.inst.get_func(&mut t.store, "suspending").unwrap();
        t.table
            .set(&mut t.store, 6, Ref::Func(Some(suspending)))
            .unwrap();
        let starts = wat(r#"(module
              (type $f (func (param i64 i64 i64 i64) (result i64)))
              (import "env" "table" (table 0 funcref))
              (func $s (drop (call_indirect (type $f)
                (i64.const 0) (i64.const 0) (i64.const 0) (i64.const 0) (i32.const 6))))
              (start $s)
              (func (export "f") (type $f) (i64.const 7)))"#);
        // `now` in compile_raw panics if the import suspends.
        assert!(t.compile(&starts, 3) < 0);
        assert!(
            t.log().ends_with("the module suspended while it started"),
            "the start function did not reach the suspending import"
        );
        assert_eq!((t.stats().failed, t.stats().compiled), (3, 0));
        assert_eq!(t.call(3, 10), -1);
        // The Store still works.
        assert_eq!(t.compile(&good(1), 3), 0);
        assert_eq!(t.call(3, 10), 11);
    }

    #[test]
    fn modules_that_fail_while_they_start_use_up_the_budget() {
        // The Store keeps such a module too.
        let mut t = k_budget(1);
        let traps = wat(&format!(r#"(module (func $s unreachable) (start $s) {F})"#));
        assert!(t.compile(&traps, 3) < 0);
        assert!(t.compile(&good(1), 3) < 0);
        assert_eq!((t.stats().failed, t.stats().refused), (1, 1));
        // A module the host turns down before the Store sees it does not.
        let mut t = k_budget(1);
        assert!(t.compile(b"\0asm\x01\0\0\0garbage", 3) < 0);
        assert!(t.compile(&wat("(module)"), 3) < 0);
        assert_eq!(t.compile(&good(1), 3), 0);
    }

    #[test]
    fn the_store_takes_the_budget_plus_16_instances() {
        let mut t = k_budget(2);
        let empty = Module::new(t.store.engine(), "(module)").unwrap();
        // The kernel is the first instance.
        for _ in 0..17 {
            now(Instance::new_async(&mut t.store, &empty, &[])).unwrap();
        }
        assert!(now(Instance::new_async(&mut t.store, &empty, &[])).is_err());
    }

    #[test]
    fn only_the_first_failures_are_logged() {
        let mut t = k(true);
        for _ in 0..8 {
            assert!(t.compile(b"\0asm\x01\0\0\0garbage", 3) < 0);
        }
        let log = t.log();
        assert_eq!(log.lines().count(), 5, "{log}");
        assert!(
            log.starts_with("[host] jit: compile into slot 3 failed: "),
            "{log}"
        );
        assert!(log.ends_with("(further JIT messages suppressed)"), "{log}");
    }

    #[test]
    fn nothing_is_compiled_when_the_jit_is_off_or_not_attached() {
        let mut t = k(false);
        assert!(t.compile(&good(1), 3) < 0);
        assert_eq!(t.call(3, 10), -1);
        assert_eq!((t.stats().failed, t.stats().compiled), (1, 0));
        assert_eq!(unattached().caps(), 0);
    }

    /// A `K` over a shared memory the kernel defines, instead of a plain one.
    fn shared_k() -> (Store<Data>, Instance, Ram) {
        let engine = Engine::new(&crate::engine::config()).unwrap();
        let src = KERNEL.replace(
            "(memory (export \"memory\") 1)",
            "(memory (export \"memory\") 1 1 shared)",
        );
        let module = Module::new(&engine, src).unwrap();
        let mut linker = Linker::new(&engine);
        add_jit_imports(&mut linker).unwrap();
        linker
            .func_wrap("test", "suspend", |_: Caller<'_, Data>| {})
            .unwrap();
        let fma = fma_fused(&engine);
        let cfg = JitConfig {
            enabled: true,
            tuning: JitTuning::default(),
            fma,
            wide_mul: wide_mul(&engine),
        };
        let mut store = Store::new(&engine, Data(JitHost::new(cfg, JitBudget::new(1000))));
        limit_instances(&mut store);
        let inst = now(linker.instantiate_async(&mut store, &module)).unwrap();
        let ram = Ram::Shared(inst.get_shared_memory(&mut store, "memory").unwrap());
        let table = inst
            .get_table(&mut store, "__indirect_function_table")
            .unwrap();
        store.data_mut().0.attach(ram.clone(), table);
        (store, inst, ram)
    }

    #[test]
    fn a_shared_jit_module_links_with_cap_shared() {
        let (mut store, inst, ram) = shared_k();
        let caps = inst.get_typed_func::<(), i32>(&mut store, "caps").unwrap();
        assert_ne!(
            now(caps.call_async(&mut store, ())).unwrap() & CAP_SHARED,
            0
        );
        let compile = inst
            .get_typed_func::<(i64, i64, i32), i32>(&mut store, "compile")
            .unwrap();
        let try_compile = |store: &mut Store<Data>, memory: &str| {
            let module = wat(&format!(
                r#"(module
                  (import "env" "memory" {memory})
                  (import "env" "table" (table 0 funcref))
                  (func (export "f") (param i64 i64 i64 i64) (result i64) (i64.const 9)))"#
            ));
            ram.view(&mut *store)
                .get_mut(AT, module.len() as u64)
                .unwrap()
                .copy_from_slice(&module);
            now(compile.call_async(&mut *store, (AT as i64, module.len() as i64, 3))).unwrap()
        };
        assert_eq!(try_compile(&mut store, "(memory 0 65536 shared)"), 0);
        assert_eq!(store.data().0.stats().compiled, 1);
        // A plain import cannot take the shared memory: a failed compile, logged, no panic.
        assert!(try_compile(&mut store, "(memory 0)") < 0);
        assert_eq!(store.data().0.stats().failed, 1);
        assert!(
            store
                .data_mut()
                .0
                .take_log()
                .join("\n")
                .contains("[host] jit: compile into slot 3 failed")
        );
    }
}
