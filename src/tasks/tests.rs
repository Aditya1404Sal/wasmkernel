// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The stress test of design 6.3. `switch.wat` stands in for the kernel. `Model` decides every
//! switch and knows which task must run next, so a wrong or a stale stack shows as a mismatch.

use std::fmt;
use std::future::{Future, poll_fn};
use std::task::{Context, Poll, Waker};

use wasmtime::{Caller, Engine, Instance, Linker, Module, Ref, Store, StoreContextMut, Table};

use super::{HasSwitch, Stop, SwitchState, Tasks, add_switch_import};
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
    running: i64,
    /// The note that the last switch must cause: (the task that runs now, the task that switched to it).
    expect: Option<(i64, i64)>,
    picks: u64,
    switches: u64,
    notes: u64,
    tasks_started: u64,
    note_mismatches: u64,
    modules_made: u64,
    trap_depth: Option<u32>,
    table: Option<Table>,
    jit_wasm: Vec<u8>,
}

impl HasSwitch for Model {
    fn switch(&mut self) -> &mut SwitchState {
        &mut self.switch
    }
    // `pick` has already counted the switch that the task asks for now.
    fn before_switch(&mut self) -> wasmtime::Result<()> {
        match self.inject {
            Inject::RefuseSwitch(n) if self.switches == n => Err(wasmtime::Error::new(Refused)),
            _ => Ok(()),
        }
    }
}

impl Model {
    fn new(seed: Seed, limit: Limit, inject: Inject) -> Model {
        let task = |life| Task {
            life,
            depth: 0,
            at: 0,
        };
        Model {
            switch: SwitchState::default(),
            rng: seed.0.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
            limit,
            inject,
            tasks: vec![task(Life::Unborn), task(Life::Running)],
            parked: Vec::new(),
            running: 1,
            expect: None,
            picks: 0,
            switches: 0,
            notes: 0,
            tasks_started: 1,
            note_mismatches: 0,
            modules_made: 0,
            trap_depth: None,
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
        // The wrong stack runs, or the last switch never reached its task.
        if me != self.running || self.expect.is_some() {
            self.note_mismatches += 1;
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
            _ => {}
        }
        // Fixed odds: 3 in 16 a new task (while there is room), 1 in 16 a parked task on a fresh
        // stack, else a parked task as it is; in 1 of 8 switches the running task dies.
        let roll = self.rand() % 16;
        let dead = self.rand().is_multiple_of(8);
        let behind =
            self.tasks_started + (self.limit.switches - self.switches) <= self.limit.min_tasks;
        let room = self.parked.len() + 1 < MAX_STACKS;
        let (next, is_new) = if self.parked.is_empty() || behind || (roll < 3 && room) {
            (self.new_id(), true)
        } else {
            let at = (self.rand() % self.parked.len() as u64) as usize;
            let other = self.parked[at];
            self.unpark(other);
            (other, roll == 15)
        };
        if dead {
            self.tasks[me as usize].life = Life::Dead;
        } else {
            self.park(me);
        }
        self.tasks[next as usize].life = Life::Running;
        self.tasks_started += u64::from(is_new);
        self.running = next;
        self.expect = Some((next, me));
        self.switches += 1;
        Ok((next, i32::from(is_new), i32::from(dead)))
    }

    /// `test.depth`: how deep the task `me`, which starts now, recurses before its loop.
    fn depth(&mut self, me: i64) -> i32 {
        if me != self.running {
            self.note_mismatches += 1;
        }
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
    let engine = Engine::new(&engine::config()).unwrap();
    let module = Module::new(&engine, include_str!("switch.wat")).unwrap();
    let mut linker = Linker::new(&engine);
    add_switch_import(&mut linker).unwrap();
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
    let mut store = Store::new(&engine, model);
    let instance = ready(linker.instantiate_async(&mut store, &module)).unwrap();
    store.data_mut().table = instance.get_table(&mut store, "__indirect_function_table");
    let start = instance
        .get_typed_func::<(), ()>(&mut store, start)
        .unwrap();
    let ret_from_fork = instance
        .get_typed_func::<(i64, i64), ()>(&mut store, "ret_from_fork")
        .unwrap();
    Tasks::new(store, start, ret_from_fork)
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
}

fn run_model(seed: Seed, limit: Limit) -> Outcome {
    run(seed, limit, Inject::Nothing)
}

fn run_model_with(seed: Seed, inject: Inject) -> Outcome {
    run(seed, SHORT, inject)
}

fn run(seed: Seed, limit: Limit, inject: Inject) -> Outcome {
    let mut tasks = boot(Model::new(seed, limit, inject), "_start");
    let stop = tasks.run();
    let (switches, parked_at_end) = (tasks.switches(), tasks.parked());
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
    let outcome = Outcome {
        stop,
        switches,
        tasks_started: model.tasks_started,
        parked_at_end,
        model_parked_at_end: model.count(Life::Parked),
        note_mismatches: model.note_mismatches,
        modules_made: model.modules_made,
    };
    // Unwinds every parked task, then frees the Store.
    drop(tasks);
    outcome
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
    // every dead or restarted stack was dropped
    assert_eq!(r.parked_at_end, r.model_parked_at_end);
    assert_eq!(r.note_mismatches, 0);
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
fn start_that_returns_is_reported() {
    assert!(matches!(run_export("returns_at_once"), Stop::Returned));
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
