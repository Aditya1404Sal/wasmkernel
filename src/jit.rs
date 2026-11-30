// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The host side of kwemu's JIT (`.agents/rust.md`, JIT). kwemu writes a small wasm module into
//! guest memory; the host compiles it and puts its function `f` into a slot of the kernel's
//! function table, which kwemu then calls with `call_indirect`. A free puts the slot's first
//! content back.
//!
//! wasmtime frees a module only when its Store ends. So a budget limits how many modules one
//! Store takes; after that kwemu runs new code on its interpreter.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::future::Future;
use std::pin::pin;
use std::task::{Context, Poll, Waker};
use std::time::Instant;

use wasmtime::{
    Caller, Extern, ExternType, Func, FuncType, Instance, Linker, Memory, Module, Ref, Store,
    StoreLimits, StoreLimitsBuilder, Table, ValType,
};

use crate::mem::GuestMem;

const U: &str = "unkernel";
/// kwemu's emit buffer is 32 KiB; a module much larger is not from kwemu (`js/core/jit.ts`).
pub(crate) const MAX_JIT_MODULE: u64 = 1 << 20;
/// Available, 32-bit memory, the kernel's table as `env.table`, SIMD.
pub(crate) const JIT_CAPS: i32 = 1 | 2 | 16 | 32;
/// The budget when `Options::jit_budget` is not set. A module costs about 95 KiB of host
/// memory (measured 2026-11-25), so this keeps the JIT's memory under 1 GiB.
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

/// The JIT state of one CPU, kept in the data of its Store.
pub(crate) struct JitHost {
    enabled: bool,
    budget: u32,
    /// Modules given to the Store. It keeps each one until it ends, also after a free.
    kept: u32,
    attached: Option<(Memory, Table)>,
    /// Slot -> the function it held before the first compile into it (kwemu's stub).
    saved: HashMap<u32, Func>,
    stats: JitStats,
    limits: StoreLimits,
    log: Vec<String>,
    failures_logged: u32,
}

impl JitHost {
    pub(crate) fn new(enabled: bool, budget: u32) -> Self {
        let instances = (budget as usize).saturating_add(OTHER_INSTANCES);
        Self {
            enabled,
            budget,
            kept: 0,
            attached: None,
            saved: HashMap::new(),
            stats: JitStats::default(),
            limits: StoreLimitsBuilder::new().instances(instances).build(),
            log: Vec::new(),
            failures_logged: 0,
        }
    }

    /// The kernel's memory and function table: after instantiation, before `_start`.
    pub(crate) fn attach(&mut self, memory: Memory, table: Table) {
        self.attached = Some((memory, table));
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
        if self.enabled && self.attached.is_some() {
            JIT_CAPS
        } else {
            0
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
}

/// Sets the Store's instance limit to the budget plus 16. The limits on memories and tables
/// stay wasmtime's: they count what a module defines, and a JIT module imports both.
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

/// `kw_host_jit_compile`: 0 when the module is installed, else -1 and the slot is as it was.
fn compile_import<T: HasJit + 'static>(
    c: &mut Caller<'_, T>,
    ptr: u64,
    len: u64,
    slot: i32,
) -> i32 {
    let j = c.data_mut().jit();
    if j.kept >= j.budget {
        if j.stats.refused == 0 {
            j.log.push(format!(
                "[host] JIT budget used up ({} modules): new code runs on the interpreter",
                j.budget
            ));
        }
        j.stats.refused += 1;
        return -1;
    }
    let t = Instant::now();
    let done = compile(c, ptr, len, slot);
    let ns = u64::try_from(t.elapsed().as_nanos()).unwrap_or(u64::MAX);
    let j = c.data_mut().jit();
    j.stats.compile_ns = j.stats.compile_ns.saturating_add(ns);
    j.stats.max_compile_ns = j.stats.max_compile_ns.max(ns);
    j.count_live();
    match done {
        Ok(()) => 0,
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
    let Some((memory, table)) = j.attached.filter(|_| j.enabled) else {
        return Err("the JIT is off".into());
    };
    if len == 0 || len > MAX_JIT_MODULE {
        return Err(format!("bad module length {len}"));
    }
    let wasm = GuestMem::new(memory.data_mut(&mut *c))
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
            ("env", "memory", ExternType::Memory(_)) => Extern::Memory(memory),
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
    let (Some((index, first)), Some((_, table))) = (first, j.attached) else {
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

    fn k_with(enabled: bool, budget: u32) -> K {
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
        let mut store = Store::new(&engine, Data(JitHost::new(enabled, budget)));
        limit_instances(&mut store);
        let inst = now(linker.instantiate_async(&mut store, &module)).unwrap();
        let memory = inst.get_memory(&mut store, "memory").unwrap();
        let table = inst
            .get_table(&mut store, "__indirect_function_table")
            .unwrap();
        store.data_mut().0.attach(memory, table);
        K {
            store,
            inst,
            memory,
            table,
        }
    }

    fn k(enabled: bool) -> K {
        k_with(enabled, 1000)
    }

    fn k_budget(budget: u32) -> K {
        k_with(true, budget)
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
    fn caps_are_51_when_on_and_0_when_off() {
        assert_eq!(k(true).caps(), 51);
        assert_eq!(k(false).caps(), 0);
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
        assert_eq!(now(held.unwrap().call_async(&mut t.store, ())).unwrap(), 51);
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
        assert_eq!(JitHost::new(true, 8).caps(), 0);
    }
}
