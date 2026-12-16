// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The stress test of the task stacks. `switch.wat` stands in for the kernel. `Model` decides every
//! switch and knows which task must run next, so a wrong or a stale stack shows as a mismatch.

use std::fmt;
use std::future::{Future, poll_fn};
use std::ops::Range;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll, Waker};

use wasmtime::{
    Caller, Engine, Instance, Linker, Module, Ref, StackCreator, StackMemory, Store,
    StoreContextMut, Table,
};

use super::{
    Entry, HasSwitch, HostError, LiveTasks, MAX_DROPS, Stop, SwitchState, Tasks,
    add_stack_drop_import, add_switch_import,
};
use crate::engine;

/// The model starts no further task while this many stacks exist.
const MAX_STACKS: usize = 512;

struct Seed(u64);

#[derive(Clone, Copy)]
struct Limit {
    switches: u64,
    min_tasks: u64,
    max_depth: u32,
}

/// The limit of `run_model_with`.
const SHORT: Limit = Limit {
    switches: 20_000,
    min_tasks: 2_000,
    max_depth: 500,
};

/// One switch of a scripted run: the running task drops `drops`, then switches to `next`.
#[derive(Clone, Copy)]
struct Step {
    next: i64,
    is_new: bool,
    drops: &'static [i64],
}

impl Step {
    const fn new(next: i64) -> Step {
        Step {
            next,
            is_new: true,
            drops: &[],
        }
    }
    const fn resume(next: i64) -> Step {
        Step {
            next,
            is_new: false,
            drops: &[],
        }
    }
}

/// A task id that never has a stack.
const UNKNOWN: i64 = 999;

#[derive(Clone, Copy)]
enum Inject {
    Nothing,
    /// `pick` returns the error "boom" in the first deep task at or after this switch.
    TrapAtSwitch(u64),
    /// Every n-th `pick` compiles and instantiates a module and puts its function into the table.
    JitEvery(u64),
    /// At this switch `pick` names a task that never had a stack, with `is_new = 0`.
    ResumeUnknownAt(u64),
    /// At this switch `test.sleepy` returns `Pending` once.
    ForeignPendingAt(u64),
    /// At this switch `pick` panics.
    PanicAtSwitch(u64),
    /// A task that starts at or after this switch recurses until its wasm stack is used up.
    OverflowAtSwitch(u64),
    /// `before_switch` refuses the switch with this number (counted from 1) with `Refused`.
    RefuseSwitch(u64),
    /// From this switch on, the note of the task that switched is lost before the import reads it.
    LoseResumeAt(u64),
    /// Before 1 in 64 switches the running task drops up to three random parked tasks (and at times
    /// itself); a dropped task is dead and comes back only on a fresh stack.
    Drop,
    /// At this switch the running task drops `UNKNOWN` this many times.
    DropFloodAt(u64, usize),
    /// The model makes these switches and then stops; `Limit::switches` must be the script's length.
    Script(&'static [Step]),
}

/// The error `pick` returns when the model has made `Limit::switches` switches.
#[derive(Debug)]
struct Done;
impl fmt::Display for Done {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the model is done")
    }
}
impl std::error::Error for Done {}

/// The error of the model's `before_switch`.
#[derive(Debug)]
struct Refused;
impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the model refuses the switch")
    }
}
impl std::error::Error for Refused {}

/// A fiber stack like wasmtime's own: one guard page, then the stack. Counted while it lives.
struct CountedStack {
    /// The whole mapping; the guard page comes first.
    base: *mut u8,
    len: usize,
    page: usize,
    live: Arc<AtomicUsize>,
}

// SAFETY: the value owns its mapping, and the pointer is only that mapping's address.
unsafe impl Send for CountedStack {}
// SAFETY: as for `Send`; `&self` only reads the address and the sizes.
unsafe impl Sync for CountedStack {}

// SAFETY: a private mapping of whole pages, a `PROT_NONE` guard page below, unmapped in `Drop`.
unsafe impl StackMemory for CountedStack {
    fn top(&self) -> *mut u8 {
        self.base.wrapping_add(self.len)
    }
    fn range(&self) -> Range<usize> {
        self.base as usize + self.page..self.base as usize + self.len
    }
    fn guard_range(&self) -> Range<*mut u8> {
        self.base..self.base.wrapping_add(self.page)
    }
}

impl Drop for CountedStack {
    fn drop(&mut self) {
        // SAFETY: the mapping that `new_stack` made, unmapped once; wasmtime no longer uses it.
        unsafe { libc::munmap(self.base.cast(), self.len) };
        self.live.fetch_sub(1, Ordering::Relaxed);
    }
}

/// Makes the fiber stacks of the test Engine, and counts those that are not freed yet.
struct CountedStacks(Arc<AtomicUsize>);

// SAFETY: every stack is a new mapping of its own, zeroed by the system, with a guard page.
unsafe impl StackCreator for CountedStacks {
    fn new_stack(&self, size: usize, _zeroed: bool) -> wasmtime::Result<Box<dyn StackMemory>> {
        // SAFETY: `sysconf` has no preconditions.
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
        let len = size.next_multiple_of(page) + page;
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON;
        // SAFETY: a new anonymous mapping at an address that the system chooses.
        let base = unsafe { libc::mmap(std::ptr::null_mut(), len, libc::PROT_NONE, flags, -1, 0) };
        wasmtime::ensure!(base != libc::MAP_FAILED, "no memory for a fiber stack");
        let stack = CountedStack {
            base: base.cast(),
            len,
            page,
            live: self.0.clone(),
        };
        self.0.fetch_add(1, Ordering::Relaxed);
        let access = libc::PROT_READ | libc::PROT_WRITE;
        // SAFETY: inside the mapping made above: all of it but the guard page.
        let rc = unsafe { libc::mprotect(stack.base.add(page).cast(), len - page, access) };
        wasmtime::ensure!(rc == 0, "a fiber stack could not be made writable");
        Ok(Box::new(stack))
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Life {
    Unborn,
    Parked,
    Running,
    Dead,
}

#[derive(Clone, Copy)]
struct Task {
    life: Life,
    /// How deep it recursed when it last started.
    depth: u32,
    /// Its place in `Model::parked` while it is parked.
    at: usize,
    /// How often it started: `depth` is called only by `_start` and `ret_from_fork`.
    starts: u32,
}

struct Model {
    switch: SwitchState,
    rng: u64,
    limit: Limit,
    inject: Inject,
    /// By task id. Ids start at 1, the boot task.
    tasks: Vec<Task>,
    /// The ids of the parked tasks, in no order.
    parked: Vec<i64>,
    /// The tasks whose stack was dropped; each may start again on a fresh stack.
    dropped: Vec<i64>,
    /// The ids the running task hands to `wasm_stack_drop` before its switch.
    to_drop: Vec<i64>,
    /// Parked tasks dropped, and dropped tasks started again.
    drops: u64,
    revived: u64,
    running: i64,
    /// The note that the last switch must cause: (the task that runs now, the task that switched to it).
    expect: Option<(i64, i64)>,
    /// The task that must start on a fresh stack now, that is: call `depth` before its next `pick`.
    fresh: Option<i64>,
    /// The fiber stacks of the Engine that are not freed yet.
    live_stacks: Arc<AtomicUsize>,
    /// How often `pick` saw another number of fiber stacks than the model allows.
    stack_miscounts: u64,
    /// The machine's live task count, which the driver keeps.
    live: Arc<LiveTasks>,
    /// How often `pick` saw a live count other than the parked tasks + 1, and the largest seen.
    live_miscounts: u64,
    peak_live: u32,
    /// `choose` starts a new task only while the parked tasks + 1 are fewer than this.
    room: usize,
    picks: u64,
    switches: u64,
    notes: u64,
    tasks_started: u64,
    note_mismatches: u64,
    modules_made: u64,
    trap_depth: Option<u32>,
    /// How often `first_let_go` was called.
    first_let_go: u32,
    table: Option<Table>,
    jit_wasm: Vec<u8>,
}

impl HasSwitch for Model {
    fn switch(&mut self) -> &mut SwitchState {
        // Only the import's read finds the note set: the driver sets it after its own access.
        if matches!(self.inject, Inject::LoseResumeAt(n) if self.switches >= n) {
            self.switch.resume = None;
        }
        &mut self.switch
    }
    // `pick` has already counted the switch that the task asks for now.
    fn before_switch(&mut self) -> wasmtime::Result<()> {
        match self.inject {
            Inject::RefuseSwitch(n) if self.switches == n => Err(wasmtime::Error::new(Refused)),
            _ => Ok(()),
        }
    }

    fn first_let_go(&mut self) {
        self.first_let_go += 1;
    }
}

impl Model {
    fn new(seed: Seed, limit: Limit, inject: Inject) -> Model {
        let task = |life| Task {
            life,
            depth: 0,
            at: 0,
            starts: 0,
        };
        Model {
            switch: SwitchState::default(),
            rng: seed.0.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
            limit,
            inject,
            tasks: vec![task(Life::Unborn), task(Life::Running)],
            parked: Vec::new(),
            dropped: Vec::new(),
            to_drop: Vec::new(),
            drops: 0,
            revived: 0,
            running: 1,
            expect: None,
            fresh: Some(1),
            live_stacks: Arc::default(),
            stack_miscounts: 0,
            live: LiveTasks::new(None),
            live_miscounts: 0,
            peak_live: 0,
            room: MAX_STACKS,
            picks: 0,
            switches: 0,
            notes: 0,
            tasks_started: 1,
            note_mismatches: 0,
            modules_made: 0,
            trap_depth: None,
            first_let_go: 0,
            table: None,
            jit_wasm: wat::parse_str(r#"(module (func (export "f") (result i64) (i64.const 7)))"#)
                .unwrap(),
        }
    }

    /// xorshift64.
    fn rand(&mut self) -> u64 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng
    }

    fn new_id(&mut self) -> i64 {
        self.tasks.push(Task {
            life: Life::Unborn,
            depth: 0,
            at: 0,
            starts: 0,
        });
        (self.tasks.len() - 1) as i64
    }

    fn park(&mut self, id: i64) {
        self.tasks[id as usize].life = Life::Parked;
        self.tasks[id as usize].at = self.parked.len();
        self.parked.push(id);
    }

    fn unpark(&mut self, id: i64) {
        let at = self.tasks[id as usize].at;
        self.parked.swap_remove(at);
        if let Some(&moved) = self.parked.get(at) {
            self.tasks[moved as usize].at = at;
        }
    }

    fn count(&self, life: Life) -> usize {
        self.tasks.iter().filter(|t| t.life == life).count()
    }

    /// `test.pick`: what the running task `me` does next: (next, is_new, prev_dead).
    fn pick(&mut self, me: i64) -> wasmtime::Result<(i64, i32, i32)> {
        self.picks += 1;
        // The wrong stack runs, the last switch never reached its task, or a task that had to
        // start on a fresh stack runs on its old one.
        if me != self.running || self.expect.is_some() || self.fresh.is_some() {
            self.note_mismatches += 1;
        }
        // R6: a stack for each parked task and one for `me`; the Store may keep one more for reuse.
        let stacks = self.live_stacks.load(Ordering::Relaxed);
        if !(self.parked.len() + 1..=self.parked.len() + 2).contains(&stacks) {
            self.stack_miscounts += 1;
        }
        // The live count has no reuse slack: each parked task and `me`, exactly.
        let live = self.live.count();
        self.peak_live = self.peak_live.max(live);
        if live as usize != self.parked.len() + 1 {
            self.live_miscounts += 1;
        }
        if self.switches == self.limit.switches {
            return Err(wasmtime::Error::new(Done));
        }
        let depth = self.tasks[me as usize].depth;
        match self.inject {
            Inject::TrapAtSwitch(n) if self.switches >= n && depth >= self.limit.max_depth / 2 => {
                self.trap_depth = Some(depth);
                return Err(wasmtime::Error::msg("boom"));
            }
            Inject::PanicAtSwitch(n) if self.switches == n => panic!("the model panics on purpose"),
            Inject::ResumeUnknownAt(n) if self.switches == n => {
                // The driver parks `me` and then finds no stack for the other task.
                self.park(me);
                return Ok((self.new_id(), 0, 0));
            }
            Inject::DropFloodAt(n, count) if self.switches == n => {
                self.to_drop.extend(std::iter::repeat_n(UNKNOWN, count));
            }
            _ => {}
        }
        let (next, is_new, dead) = match self.inject {
            Inject::Script(script) => self.scripted(me, script[self.switches as usize]),
            _ => self.choose(me),
        };
        if dead {
            self.tasks[me as usize].life = Life::Dead;
        } else {
            self.park(me);
        }
        self.tasks[next as usize].life = Life::Running;
        self.tasks_started += u64::from(is_new);
        self.fresh = is_new.then_some(next);
        self.running = next;
        self.expect = Some((next, me));
        self.switches += 1;
        Ok((next, i32::from(is_new), i32::from(dead)))
    }

    /// The random switch of `pick`: (next, is_new, prev_dead).
    fn choose(&mut self, me: i64) -> (i64, bool, bool) {
        // Fixed odds: 3 in 16 a new task (while there is room), 1 in 16 a parked task on a fresh
        // stack, else a parked task as it is; in 1 of 8 switches the running task dies.
        let roll = self.rand() % 16;
        let dead = self.rand().is_multiple_of(8);
        let behind =
            self.tasks_started + (self.limit.switches - self.switches) <= self.limit.min_tasks;
        let room = self.parked.len() + 1 < self.room;
        let (next, is_new) = if self.parked.is_empty() || behind || (roll < 3 && room) {
            (self.fresh_id(), true)
        } else {
            let at = (self.rand() % self.parked.len() as u64) as usize;
            let other = self.parked[at];
            self.unpark(other);
            (other, roll == 15)
        };
        // Rare enough that the parked tasks still grow to `MAX_STACKS`.
        if matches!(self.inject, Inject::Drop) && self.rand().is_multiple_of(64) {
            for _ in 0..1 + self.rand() % 3 {
                if self.parked.is_empty() {
                    break;
                }
                let at = (self.rand() % self.parked.len() as u64) as usize;
                self.drop_parked(self.parked[at]);
            }
            // The driver must ignore a drop of the task that switches.
            if self.rand().is_multiple_of(4) {
                self.to_drop.push(me);
            }
        }
        (next, is_new, dead)
    }

    /// A task for a fresh stack: under `Inject::Drop` at times one whose stack was dropped.
    fn fresh_id(&mut self) -> i64 {
        if matches!(self.inject, Inject::Drop)
            && !self.dropped.is_empty()
            && self.rand().is_multiple_of(2)
        {
            let at = (self.rand() % self.dropped.len() as u64) as usize;
            self.revived += 1;
            return self.dropped.swap_remove(at);
        }
        self.new_id()
    }

    /// The parked task `id` is dropped: it can start again only on a fresh stack.
    fn drop_parked(&mut self, id: i64) {
        self.unpark(id);
        self.tasks[id as usize].life = Life::Dead;
        self.dropped.push(id);
        self.to_drop.push(id);
        self.drops += 1;
    }

    /// The scripted switch of `pick`: (next, is_new, prev_dead).
    fn scripted(&mut self, me: i64, step: Step) -> (i64, bool, bool) {
        for &id in step.drops {
            match self.tasks.get(id as usize) {
                Some(t) if id != me && t.life == Life::Parked => self.drop_parked(id),
                _ => self.to_drop.push(id),
            }
        }
        while self.tasks.len() as i64 <= step.next {
            self.new_id();
        }
        if self.tasks[step.next as usize].life == Life::Parked {
            self.unpark(step.next);
        }
        (step.next, step.is_new, false)
    }

    /// `test.depth`: how deep the task `me`, which starts now, recurses before its loop.
    fn depth(&mut self, me: i64) -> i32 {
        // Only the task that the model just started may ask, and only once.
        if me != self.running || self.fresh.take() != Some(me) {
            self.note_mismatches += 1;
        }
        self.tasks[me as usize].starts += 1;
        if matches!(self.inject, Inject::OverflowAtSwitch(n) if self.switches >= n) {
            return i32::MAX;
        }
        let depth = (self.rand() % (u64::from(self.limit.max_depth) + 1)) as u32;
        self.tasks[me as usize].depth = depth;
        depth as i32
    }

    /// `test.note`: the task `me` runs, and `from` is the task that switched to it.
    fn note(&mut self, me: i64, from: i64) {
        self.notes += 1;
        if self.expect.take() != Some((me, from)) {
            self.note_mismatches += 1;
        }
    }
}

/// Drives a future that must not suspend: one poll.
fn ready<F: Future>(future: F) -> F::Output {
    let mut future = std::pin::pin!(future);
    match future
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
    {
        Poll::Ready(value) => value,
        Poll::Pending => panic!("the future suspended"),
    }
}

/// The JIT-like work: a module compiled now, instantiated in the running task's Store, its
/// function put into the table. Other tasks are parked meanwhile.
fn jit(c: &mut Caller<'_, Model>) -> wasmtime::Result<()> {
    let module = Module::new(c.engine(), &c.data().jit_wasm)?;
    let instance = ready(Instance::new_async(&mut *c, &module, &[]))?;
    let f = instance.get_func(&mut *c, "f").expect("the export f");
    let table = c.data().table.expect("the table");
    let slot = 1 + c.data().modules_made % 7;
    table.set(&mut *c, slot, Ref::Func(Some(f)))?;
    c.data_mut().modules_made += 1;
    Ok(())
}

/// Every table slot that `jit` filled holds a function that works; called while tasks are parked.
fn check_table(tasks: &mut Tasks<Model>) {
    let table = tasks.store().data().table.expect("the table");
    for slot in 1..8 {
        let f = table.get(tasks.store(), slot).expect("the slot");
        let f = f.unwrap_func().expect("a function");
        let f = f.typed::<(), i64>(tasks.store()).unwrap();
        assert_eq!(ready(f.call_async(tasks.store(), ())).unwrap(), 7);
    }
}

/// Instantiates `switch.wat` with the model as host; `start` is the export the boot task calls.
fn boot(model: Model, start: &str) -> Tasks<Model> {
    let mut config = engine::config();
    config.with_host_stack(Arc::new(CountedStacks(model.live_stacks.clone())));
    let engine = Engine::new(&config).unwrap();
    let module = Module::new(&engine, include_str!("switch.wat")).unwrap();
    let mut linker = Linker::new(&engine);
    add_switch_import(&mut linker).unwrap();
    add_stack_drop_import(&mut linker).unwrap();
    linker
        .func_wrap("test", "pick", |mut c: Caller<'_, Model>, me: i64| {
            if let Inject::JitEvery(n) = c.data().inject
                && (c.data().picks + 1).is_multiple_of(n)
            {
                jit(&mut c)?;
            }
            c.data_mut().pick(me)
        })
        .unwrap();
    linker
        .func_wrap("test", "dropping", |mut c: Caller<'_, Model>| {
            c.data_mut().to_drop.pop().unwrap_or(0)
        })
        .unwrap();
    linker
        .func_wrap("test", "depth", |mut c: Caller<'_, Model>, me: i64| {
            c.data_mut().depth(me)
        })
        .unwrap();
    linker
        .func_wrap(
            "test",
            "note",
            |mut c: Caller<'_, Model>, me: i64, from: i64| c.data_mut().note(me, from),
        )
        .unwrap();
    linker
        .func_wrap_async("test", "sleepy", |c: Caller<'_, Model>, (): ()| {
            Box::new(async move {
                if matches!(c.data().inject, Inject::ForeignPendingAt(n) if c.data().switches == n)
                {
                    let mut first = true;
                    poll_fn(|_| match std::mem::take(&mut first) {
                        true => Poll::Pending,
                        false => Poll::Ready(()),
                    })
                    .await;
                }
            })
        })
        .unwrap();
    let live = model.live.clone();
    let mut store = Store::new(&engine, model);
    let instance = ready(linker.instantiate_async(&mut store, &module)).unwrap();
    store.data_mut().table = instance.get_table(&mut store, "__indirect_function_table");
    let start = instance
        .get_typed_func::<(), ()>(&mut store, start)
        .unwrap();
    let ret_from_fork = instance
        .get_typed_func::<(i64, i64), ()>(&mut store, "ret_from_fork")
        .unwrap();
    Tasks::new(store, Entry::Start(start), ret_from_fork, live)
}

struct Outcome {
    stop: Stop,
    /// `Tasks::switches` at the stop.
    switches: u64,
    tasks_started: u64,
    /// `Tasks::parked` at the stop.
    parked_at_end: usize,
    model_parked_at_end: usize,
    note_mismatches: u64,
    modules_made: u64,
    /// How often, at a `pick`, the live fiber stacks were not parked tasks + 1 or + 2.
    stack_miscounts: u64,
    /// The fiber stacks that still lived after `Tasks` was dropped.
    stacks_after_drop: usize,
    /// `Tasks::dropped` at the stop.
    dropped: u64,
    /// `Tasks::let_go` at the stop, and the calls of `first_let_go`.
    let_go: (u64, u32),
    /// The parked tasks the model dropped, and the dropped tasks it started again.
    model_drops: u64,
    revived: u64,
    /// By task id: how often each task started.
    starts: Vec<u32>,
    /// The model's `live_miscounts` and `peak_live`.
    live_miscounts: u64,
    peak_live: u32,
    /// The live task count at the stop, and after `Tasks` was dropped.
    live_at_stop: u32,
    live_after_drop: u32,
}

fn run_model(seed: Seed, limit: Limit) -> Outcome {
    run(seed, limit, Inject::Nothing)
}

fn run_model_with(seed: Seed, inject: Inject) -> Outcome {
    run(seed, SHORT, inject)
}

fn run(seed: Seed, limit: Limit, inject: Inject) -> Outcome {
    run_of(Model::new(seed, limit, inject))
}

/// Boots `model` at `_start`, runs it to its stop, checks it, and drops it.
fn run_of(model: Model) -> Outcome {
    let (limit, inject) = (model.limit, model.inject);
    let live_stacks = model.live_stacks.clone();
    let live = model.live.clone();
    let mut tasks = boot(model, "_start");
    let stop = tasks.run();
    let (switches, parked_at_end, dropped) = (tasks.switches(), tasks.parked(), tasks.dropped());
    let let_go = (tasks.let_go(), tasks.store().data().first_let_go);
    // A stop is final: the driver does not poll anything again.
    assert!(matches!(tasks.run(), Stop::Protocol(_)));
    if let Inject::JitEvery(_) = inject {
        check_table(&mut tasks);
    }
    // A context, not `&mut Store`: the Store cannot be swapped out under the parked tasks.
    let store: StoreContextMut<'_, Model> = tasks.store();
    let model = store.data();
    assert_eq!(model.parked.len(), model.count(Life::Parked));
    if matches!(&stop, Stop::Error(e) if e.is::<Done>()) {
        // The driver made every switch of the model, and each one reached its task.
        assert_eq!((model.switches, model.notes), (switches, switches));
        assert!(model.tasks_started >= limit.min_tasks);
    }
    if let Inject::TrapAtSwitch(_) = inject {
        assert!(model.trap_depth.is_some_and(|d| d >= limit.max_depth / 2));
    }
    let mut outcome = Outcome {
        stop,
        switches,
        tasks_started: model.tasks_started,
        parked_at_end,
        model_parked_at_end: model.count(Life::Parked),
        note_mismatches: model.note_mismatches,
        modules_made: model.modules_made,
        stack_miscounts: model.stack_miscounts,
        stacks_after_drop: 0,
        dropped,
        let_go,
        model_drops: model.drops,
        revived: model.revived,
        starts: model.tasks.iter().map(|t| t.starts).collect(),
        live_miscounts: model.live_miscounts,
        peak_live: model.peak_live,
        live_at_stop: live.count(),
        live_after_drop: 0,
    };
    // Unwinds every parked task, then frees the Store.
    drop(tasks);
    outcome.stacks_after_drop = live_stacks.load(Ordering::Relaxed);
    outcome.live_after_drop = live.count();
    outcome
}

/// Runs `script` and stops at the pick after its last switch.
fn run_script(script: &'static [Step]) -> Outcome {
    run_of(script_model(script))
}

/// The model of `run_script`.
fn script_model(script: &'static [Step]) -> Model {
    let limit = Limit {
        switches: script.len() as u64,
        min_tasks: 0,
        max_depth: 50,
    };
    Model::new(Seed(13), limit, Inject::Script(script))
}

fn run_export(name: &str) -> Stop {
    boot(Model::new(Seed(1), SHORT, Inject::Nothing), name).run()
}

// R1 at compile time: if `Tasks` were `Send`, both impls would fit and this would not build.
trait AmbiguousIfSend<A> {
    fn check() {}
}
impl<T: ?Sized> AmbiguousIfSend<()> for T {}
impl<T: ?Sized + Send> AmbiguousIfSend<u8> for T {}
const _: fn() = <Tasks<Model> as AmbiguousIfSend<_>>::check;

#[test]
fn stress_100k_switches_10k_tasks() {
    let r = run_model(
        Seed(1),
        Limit {
            switches: 100_000,
            min_tasks: 10_000,
            max_depth: 200,
        },
    );
    assert!(matches!(&r.stop, Stop::Error(e) if e.is::<Done>()));
    assert_eq!(r.switches, 100_000);
    assert!(r.tasks_started >= 10_000);
    // the driver's map holds as many tasks as the model has parked
    assert_eq!(r.parked_at_end, r.model_parked_at_end);
    assert_eq!(r.note_mismatches, 0);
    // R6: no stack of a dead or restarted task was kept during the run, and none after the drop
    assert_eq!(r.stack_miscounts, 0);
    assert_eq!(r.stacks_after_drop, 0);
    // the live count followed every start and every drop
    assert_eq!((r.live_miscounts, r.live_after_drop), (0, 0));
}

#[test]
fn three_seeds_agree_with_the_model() {
    for s in [2, 3, 4] {
        let r = run_model(
            Seed(s),
            Limit {
                switches: 20_000,
                min_tasks: 2_000,
                max_depth: 500,
            },
        );
        assert!(matches!(&r.stop, Stop::Error(e) if e.is::<Done>()));
        assert_eq!(r.note_mismatches, 0);
        assert_eq!(r.parked_at_end, r.model_parked_at_end);
    }
}

#[test]
fn a_trap_in_a_deep_task_stops_the_run_and_drops_cleanly() {
    // `pick` returns Err("boom") inside task code
    let r = run_model_with(Seed(5), Inject::TrapAtSwitch(5_000));
    assert!(matches!(&r.stop, Stop::Error(e) if e.root_cause().to_string().contains("boom")));
    // `run_model_with` then drops Tasks; reaching this line without a crash is the check
}

#[test]
fn instantiating_modules_while_tasks_are_parked_is_safe() {
    // every 50th `pick` instantiates a module in the same Store and puts `f` into table slot 1..7
    let r = run_model_with(Seed(6), Inject::JitEvery(50));
    assert!(matches!(&r.stop, Stop::Error(e) if e.is::<Done>()));
    assert_eq!(r.note_mismatches, 0);
    assert!(r.modules_made >= 100);
}

#[test]
fn a_panic_in_an_import_passes_through_run_and_drops_cleanly() {
    let model = Model::new(Seed(9), SHORT, Inject::PanicAtSwitch(1_000));
    let mut tasks = boot(model, "_start");
    let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| tasks.run()));
    assert!(run.is_err());
    // The task that panicked is gone, the others are still parked; the drop unwinds them.
    assert!(tasks.parked() > 0);
    assert!(matches!(tasks.run(), Stop::Protocol(_)));
}

#[test]
fn a_stack_overflow_in_a_task_is_a_trap_and_drops_cleanly() {
    // a real wasm trap, at the stack limit of one task, while other tasks are parked
    let r = run_model_with(Seed(10), Inject::OverflowAtSwitch(1_000));
    let trap = match &r.stop {
        Stop::Error(e) => e.downcast_ref::<wasmtime::Trap>().copied(),
        _ => None,
    };
    assert_eq!(trap, Some(wasmtime::Trap::StackOverflow));
    assert!(r.switches >= 1_000 && r.parked_at_end > 0);
    assert_eq!(r.parked_at_end, r.model_parked_at_end);
}

#[test]
fn an_error_from_before_switch_ends_the_run_without_that_switch() {
    let r = run_model_with(Seed(11), Inject::RefuseSwitch(1_000));
    assert!(matches!(&r.stop, Stop::Error(e) if e.root_cause().is::<Refused>()));
    // N - 1: the import returned the error before it recorded the 1,000th request
    assert_eq!(r.switches, 999);
    assert!(r.parked_at_end > 0);
    // `run_model_with` then drops Tasks; reaching this line without a crash is the check
}

#[test]
fn a_resume_without_a_task_is_a_host_error() {
    let r = run_model_with(Seed(12), Inject::LoseResumeAt(10));
    let host = match &r.stop {
        Stop::Error(e) => e.downcast_ref::<HostError>().map(ToString::to_string),
        _ => None,
    };
    assert_eq!(
        host.as_deref(),
        Some("wasm_switch_to resumed without a task")
    );
    assert_eq!(r.stacks_after_drop, 0);
}

#[test]
fn start_that_returns_is_reported() {
    assert!(matches!(
        run_export("returns_at_once"),
        Stop::Returned { entry: true }
    ));
}

#[test]
fn switch_to_a_task_without_a_stack_is_a_protocol_error() {
    assert!(matches!(
        run_model_with(Seed(7), Inject::ResumeUnknownAt(10)).stop,
        Stop::Protocol(_)
    ));
}

#[test]
fn a_suspension_outside_the_switch_import_is_a_protocol_error() {
    // the extra async import `test.sleepy` returns Pending once
    assert!(matches!(
        run_model_with(Seed(8), Inject::ForeignPendingAt(10)).stop,
        Stop::Protocol(_)
    ));
}

/// 1 starts 2 and 2 starts 3; 3 parks for 1, which drops 3 and resumes 2; 2 starts 3 again.
const DROP_3: &[Step] = &[
    Step::new(2),
    Step::new(3),
    Step::resume(1),
    Step {
        next: 2,
        is_new: false,
        drops: &[3],
    },
    Step::new(3),
];

#[test]
fn a_dropped_stack_is_freed_before_the_next_switch() {
    // parked before the drop: 2 and 3; after it: 1 (3 is gone, 1 parked, 2 runs)
    let before = run_script(&DROP_3[..3]);
    let after = run_script(&DROP_3[..4]);
    assert_eq!((before.parked_at_end, after.parked_at_end), (2, 1));
    assert_eq!((before.dropped, after.dropped), (0, 1));
    let again = run_script(DROP_3);
    assert!(matches!(&again.stop, Stop::Error(e) if e.is::<Done>()));
    assert_eq!(again.note_mismatches, 0);
    assert_eq!(again.dropped, 1);
    // 3 ran `ret_from_fork` twice: the switch after the drop started it on a fresh stack
    assert_eq!(again.starts[3], 2);
    assert_eq!(again.parked_at_end, again.model_parked_at_end);
    assert_eq!(again.stacks_after_drop, 0);
}

/// 2, running, drops itself and a task that never was, then resumes 1; 1 resumes 2.
const DROP_ME_AND_UNKNOWN: &[Step] = &[
    Step::new(2),
    Step {
        next: 1,
        is_new: false,
        drops: &[2, UNKNOWN],
    },
    Step::resume(2),
];

#[test]
fn a_drop_of_the_running_task_or_an_unknown_id_is_a_no_op() {
    let r = run_script(DROP_ME_AND_UNKNOWN);
    // the run went on to the end of the script, and 2 resumed on its own stack
    assert!(matches!(&r.stop, Stop::Error(e) if e.is::<Done>()));
    assert_eq!(r.switches, 3);
    assert_eq!(r.note_mismatches, 0);
    assert_eq!(r.dropped, 0);
    assert_eq!(r.starts[2], 1);
}

/// The Store data of the one-shot module below: every note, in order.
struct Notes {
    switch: SwitchState,
    seen: Vec<(i64, i64)>,
}

impl HasSwitch for Notes {
    fn switch(&mut self) -> &mut SwitchState {
        &mut self.switch
    }
}

#[test]
fn a_secondary_entry_gets_its_idle_argument() {
    let engine = Engine::new(&engine::config()).unwrap();
    let wat = r#"(module
        (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
        (import "test" "note" (func $note (param i64 i64)))
        (func (export "entry") (param $idle i64)
          (call $note (local.get $idle) (i64.const 0))
          (drop (call $switch (local.get $idle) (i64.const 2) (i32.const 1) (i32.const 0))))
        (func (export "ret_from_fork") (param $prev i64) (param $next i64)
          (call $note (local.get $next) (local.get $prev))))"#;
    let module = Module::new(&engine, wat).unwrap();
    let mut linker = Linker::new(&engine);
    add_switch_import(&mut linker).unwrap();
    linker
        .func_wrap(
            "test",
            "note",
            |mut c: Caller<'_, Notes>, me: i64, from: i64| c.data_mut().seen.push((me, from)),
        )
        .unwrap();
    let notes = Notes {
        switch: SwitchState::default(),
        seen: Vec::new(),
    };
    let mut store = Store::new(&engine, notes);
    let instance = ready(linker.instantiate_async(&mut store, &module)).unwrap();
    let entry = instance
        .get_typed_func::<i64, ()>(&mut store, "entry")
        .unwrap();
    let ret_from_fork = instance
        .get_typed_func::<(i64, i64), ()>(&mut store, "ret_from_fork")
        .unwrap();
    let mut tasks = Tasks::new(
        store,
        Entry::Secondary(entry, 1234),
        ret_from_fork,
        LiveTasks::new(None),
    );
    assert!(matches!(tasks.run(), Stop::Returned { entry: false }));
    // the idle task saw its argument; the task it started saw it as the one that switched
    assert_eq!(tasks.store().data().seen, [(1234, 0), (2, 1234)]);
    assert_eq!(tasks.parked(), 1);
}

#[test]
fn drops_past_4096_before_a_switch_are_let_go_and_the_run_goes_on() {
    // An idle CPU drains the kernel's list at each wake: more than 4,096 can come before a switch.
    let r = run_model_with(Seed(14), Inject::DropFloodAt(10, MAX_DROPS + 1));
    assert!(
        matches!(&r.stop, Stop::Error(e) if e.is::<Done>()),
        "{}",
        stop_text(&r.stop)
    );
    assert_eq!(r.note_mismatches, 0);
    assert_eq!(r.let_go, (1, 1));
    assert_eq!(r.stacks_after_drop, 0);
}

/// 3's drop comes after 4,096 others, so it is let go.
static LET_3_GO: [i64; MAX_DROPS + 1] = {
    let mut ids = [UNKNOWN; MAX_DROPS + 1];
    ids[0] = 3;
    ids
};

/// As `DROP_3`, but 3's drop is let go: its stack stays parked until 3 starts afresh.
const LET_GO_3: &[Step] = &[
    Step::new(2),
    Step::new(3),
    Step::resume(1),
    Step {
        next: 2,
        is_new: false,
        drops: &LET_3_GO,
    },
    Step::new(3),
];

#[test]
fn a_let_go_stack_stays_until_its_task_starts_afresh() {
    // parked after the drop: 1 and the let-go 3, where the model has only 1
    let before = run_script(&LET_GO_3[..4]);
    assert_eq!((before.parked_at_end, before.model_parked_at_end), (2, 1));
    assert_eq!((before.dropped, before.let_go), (0, (1, 1)));
    let after = run_script(LET_GO_3);
    assert!(matches!(&after.stop, Stop::Error(e) if e.is::<Done>()));
    assert_eq!(after.note_mismatches, 0);
    // 3's fresh start freed its old stack: the driver and the model agree again
    assert_eq!(after.starts[3], 2);
    assert_eq!((after.parked_at_end, after.model_parked_at_end), (2, 2));
    // it counted as a live task only until then: at the one pick in between
    assert_eq!(after.live_miscounts, 1);
    assert_eq!(after.stacks_after_drop, 0);
}

#[test]
fn stress_with_stack_drops_agrees_with_the_model() {
    for s in [21, 22, 23] {
        let limit = Limit {
            switches: 100_000,
            min_tasks: 10_000,
            max_depth: 200,
        };
        let r = run(Seed(s), limit, Inject::Drop);
        assert!(matches!(&r.stop, Stop::Error(e) if e.is::<Done>()));
        assert_eq!(r.switches, 100_000);
        assert!(r.tasks_started >= 10_000);
        assert_eq!(r.note_mismatches, 0);
        assert_eq!(r.parked_at_end, r.model_parked_at_end);
        // every drop of a parked task freed its stack before the next poll, and nothing else did
        assert_eq!(r.dropped, r.model_drops);
        assert!(r.model_drops >= 1_000 && r.revived >= 100);
        assert_eq!(r.stack_miscounts, 0);
        assert_eq!(r.stacks_after_drop, 0);
        // dead, dropped and restarted stacks each gave their place back
        assert_eq!((r.live_miscounts, r.live_after_drop), (0, 0));
    }
}

/// The text of a run's stop: an error's, else empty.
fn stop_text(stop: &Stop) -> String {
    match stop {
        Stop::Error(e) => e.to_string(),
        _ => String::new(),
    }
}

/// 1 starts 2 to 10 in turn; all stay parked.
const NINE_STARTS: &[Step] = &[
    Step::new(2),
    Step::new(3),
    Step::new(4),
    Step::new(5),
    Step::new(6),
    Step::new(7),
    Step::new(8),
    Step::new(9),
    Step::new(10),
];

#[test]
fn a_new_task_past_the_cap_stops_the_run() {
    let mut model = script_model(NINE_STARTS);
    model.live = LiveTasks::new(Some(8));
    let r = run_of(model);
    assert_eq!(
        stop_text(&r.stop),
        "the guest has more than 8 tasks (max_tasks)"
    );
    // 7 starts made 8 live tasks (1 to 8); the start of 9 stopped the run
    assert_eq!(r.switches, 7);
    assert_eq!((r.live_at_stop, r.parked_at_end), (8, 8));
    assert_eq!(r.live_miscounts, 0);
    assert_eq!((r.live_after_drop, r.stacks_after_drop), (0, 0));
}

#[test]
fn dropped_tasks_give_their_place_back() {
    let limit = Limit {
        switches: 100_000,
        min_tasks: 0,
        max_depth: 50,
    };
    // Dead, dropped and restarted tasks; the model starts a task only while fewer than 8 live.
    let mut model = Model::new(Seed(31), limit, Inject::Drop);
    (model.live, model.room) = (LiveTasks::new(Some(8)), 8);
    let r = run_of(model);
    assert!(
        matches!(&r.stop, Stop::Error(e) if e.is::<Done>()),
        "{}",
        stop_text(&r.stop)
    );
    assert!(r.tasks_started >= 10_000, "{} tasks", r.tasks_started);
    assert_eq!(r.peak_live, 8);
    assert_eq!(r.live_miscounts, 0);
    assert_eq!((r.live_after_drop, r.stacks_after_drop), (0, 0));
}

#[test]
fn the_count_is_shared_by_two_cpus() {
    const FIVE: &[Step] = &[
        Step::new(2),
        Step::new(3),
        Step::new(4),
        Step::new(5),
        Step::new(6),
    ];
    let live = LiveTasks::new(Some(8));
    let on = |live: &Arc<LiveTasks>| {
        let mut model = script_model(FIVE);
        model.live = live.clone();
        boot(model, "_start")
    };
    // CPU a: 1 to 5 stay parked; 6 ended with the model's last pick
    let mut a = on(&live);
    assert!(matches!(a.run(), Stop::Error(e) if e.is::<Done>()));
    assert_eq!(live.count(), 5);
    // CPU b: its 1 is the 6th, its 2 and 3 the 7th and 8th; its 4 would be the 9th
    let mut b = on(&live);
    let stop = b.run();
    assert!(stop_text(&stop).contains("more than 8 tasks"));
    assert_eq!((b.switches(), live.count()), (2, 8));
    drop(b);
    assert_eq!(live.count(), 5);
    drop(a);
    assert_eq!(live.count(), 0);
}

const NOTES_WAT: &str = r#"(module
    (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
    (import "test" "note" (func $note (param i64 i64)))
    (func (export "resume")
      (call $note (i64.const 7) (i64.const 0))
      (drop (call $switch (i64.const 1) (i64.const 2) (i32.const 1) (i32.const 0))))
    (func (export "secondary_resume") (param $idle i64)
      (call $note (local.get $idle) (i64.const 0))
      (drop (call $switch (local.get $idle) (i64.const 2) (i32.const 1) (i32.const 0))))
    (func (export "ret_from_fork") (param $prev i64) (param $next i64)
      (call $note (local.get $next) (local.get $prev))))"#;

/// A `Tasks` over `NOTES_WAT`; `entry` makes the first task from the instance.
fn notes_tasks(entry: impl FnOnce(&mut Store<Notes>, &Instance) -> Entry) -> Tasks<Notes> {
    let engine = Engine::new(&engine::config()).unwrap();
    notes_tasks_on(engine, LiveTasks::new(None), entry)
}

/// `notes_tasks` on `engine`, counted in `live`.
fn notes_tasks_on(
    engine: Engine,
    live: Arc<LiveTasks>,
    entry: impl FnOnce(&mut Store<Notes>, &Instance) -> Entry,
) -> Tasks<Notes> {
    let module = Module::new(&engine, NOTES_WAT).unwrap();
    let mut linker = Linker::new(&engine);
    add_switch_import(&mut linker).unwrap();
    linker
        .func_wrap(
            "test",
            "note",
            |mut c: Caller<'_, Notes>, me: i64, from: i64| c.data_mut().seen.push((me, from)),
        )
        .unwrap();
    let notes = Notes {
        switch: SwitchState::default(),
        seen: Vec::new(),
    };
    let mut store = Store::new(&engine, notes);
    let instance = ready(linker.instantiate_async(&mut store, &module)).unwrap();
    let ret_from_fork = instance
        .get_typed_func::<(i64, i64), ()>(&mut store, "ret_from_fork")
        .unwrap();
    let entry = entry(&mut store, &instance);
    Tasks::new(store, entry, ret_from_fork, live)
}

#[test]
fn into_data_lets_go_of_the_task_count_and_the_engine() {
    let engine = Engine::new(&engine::config()).unwrap();
    let weak = engine.weak();
    let live = LiveTasks::new(None);
    let mut tasks = notes_tasks_on(engine, live.clone(), |store, i| {
        Entry::Resume(i.get_typed_func::<(), ()>(&mut *store, "resume").unwrap())
    });
    assert!(matches!(tasks.run(), Stop::Returned { entry: false }));
    drop(tasks.into_data());
    assert_eq!(Arc::strong_count(&live), 1, "the count's Arc was kept");
    assert!(weak.upgrade().is_none(), "ret_from_fork kept the engine");
}

#[test]
fn a_resume_entry_runs_like_a_start() {
    let mut tasks = notes_tasks(|store, i| {
        Entry::Resume(i.get_typed_func::<(), ()>(&mut *store, "resume").unwrap())
    });
    assert!(matches!(tasks.run(), Stop::Returned { entry: false }));
    assert_eq!(tasks.store().data().seen, [(7, 0), (2, 1)]);
    assert_eq!(tasks.parked(), 1);
}

#[test]
fn a_secondary_resume_entry_gets_its_idle_argument() {
    let mut tasks = notes_tasks(|store, i| {
        let f = i
            .get_typed_func::<i64, ()>(&mut *store, "secondary_resume")
            .unwrap();
        Entry::SecondaryResume(f, 4321)
    });
    assert!(matches!(tasks.run(), Stop::Returned { entry: false }));
    assert_eq!(tasks.store().data().seen, [(4321, 0), (2, 4321)]);
}

/// Stops a model run after `script`, parks three tasks, and returns the data through `into_data`.
fn take_back(script: &'static [Step], run_first: bool) -> (Model, usize, Arc<AtomicUsize>) {
    let limit = Limit {
        switches: script.len() as u64,
        min_tasks: 0,
        max_depth: 50,
    };
    let model = Model::new(Seed(13), limit, Inject::Script(script));
    let live = model.live_stacks.clone();
    let mut tasks = boot(model, "_start");
    if run_first {
        assert!(matches!(tasks.run(), Stop::Error(e) if e.is::<Done>()));
    }
    let parked = tasks.parked();
    // Fibers still alive here: the model's counter sees their stacks.
    let during = live.load(Ordering::Relaxed);
    assert!(during >= parked);
    (tasks.into_data(), parked, live)
}

#[test]
fn into_data_drops_the_tasks_before_it_returns_the_data() {
    // 1 starts 2, 3 and 4 in turn: three tasks are parked when the model stops.
    const THREE: &[Step] = &[Step::new(2), Step::new(3), Step::new(4)];
    let (model, parked, live) = take_back(THREE, true);
    assert_eq!(parked, 3);
    // Every fiber stack was freed by the time `into_data` returned, and the data is the model.
    assert_eq!(live.load(Ordering::Relaxed), 0);
    assert_eq!(model.switches, 3);
    assert!(Arc::ptr_eq(&model.live_stacks, &live));
}

#[test]
fn into_data_of_a_tasks_that_never_ran() {
    const NONE: &[Step] = &[];
    let (model, parked, live) = take_back(NONE, false);
    assert_eq!(parked, 0);
    assert_eq!(model.switches, 0);
    assert_eq!(live.load(Ordering::Relaxed), 0);
}
