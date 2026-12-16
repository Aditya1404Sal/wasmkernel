// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Task stacks (`.agents/rust.md`): one CPU's `Store`, and every kernel task as a suspended call
//! on it.
//!
//! The kernel gives each task its own wasm stack and switches through one import,
//! `unkernel.wasm_switch_to(prev, next, is_new, prev_dead)`. Here every task is a `call_async`
//! future on the one Store, polled by hand with a no-op waker:
//!
//! 1. The first task is a `call_async` of the CPU's [`Entry`]: `_start` on CPU 0,
//!    `kw_secondary_entry(idle)` on the others (`kw_resume`, `kw_secondary_resume(idle)` at a
//!    restore).
//! 2. `wasm_switch_to` asks `HasSwitch::before_switch` first; an error from it ends the task's
//!    call, with no switch. Then it records the request in the Store's data and returns
//!    `Pending` once.
//! 3. The driver sees `Pending`, takes the request, and first drops the parked futures that
//!    `wasm_stack_drop` named since the last switch (a task the kernel moved to another CPU).
//!    Then it parks the current future under the key `prev`, or drops it when `prev_dead` is set.
//!    When `is_new` is set it drops any parked future of `next` and starts a `call_async` of
//!    `ret_from_fork(prev, next)`. Otherwise it takes the parked future of `next` and polls it;
//!    its `wasm_switch_to` then returns `prev`.
//! 4. It stops when a task's future ends, or on a broken rule ([`Stop`]). A stop is final.
//!
//! `wasm_stack_drop` only records the id: dropping a parked future runs code on the Store, which
//! must not happen inside another task's poll (R2). At most [`MAX_DROPS`] wait for one switch; a
//! later one is let go, and its stack stays until its task starts afresh here, as in the kernel.
//!
//! Every task future is counted in the machine's [`LiveTasks`], shared by the CPUs, from when it
//! is made until it is dropped. A new task past its cap stops the run ([`TooManyTasks`]).
//!
//! # Rules
//!
//! This is the only module with `unsafe` that depends on wasmtime internals. The `unsafe` is
//! sound only under these rules; the code enforces what it can.
//!
//! - R1. One `Tasks` lives on one OS thread for its whole life. It is not `Send`.
//! - R2. Exactly one task future is polled at a time. A parked future is never polled.
//! - R3. A task suspends only inside `wasm_switch_to`. A `Pending` from any other place is a host
//!   bug and ends the machine with exit 255. So every other import returns without suspending:
//!   `poll_oneoff` blocks the thread, it does not suspend the task.
//! - R4. Between two polls the driver may use the Store (for example to drop a task). No
//!   reference to the Store that it makes there lives longer than that use.
//! - R5. All task futures are dropped before the Store is dropped. `Drop` enforces the order.
//! - R6. No task future is leaked.
//! - R7. The wasmtime version is pinned exactly (`=48.0.10`). An upgrade needs a green stress test
//!   and a new reading of wasmtime's `fiber.rs` and of the places below, with and without the
//!   `wash-runtime-features` feature (wasmtime's `gc` and component model, as wash-runtime builds
//!   it).
//!
//! What the code enforces: R1 by a `PhantomData<*mut ()>`. R2 because `run` holds the only
//! `poll`, on the one future it took out of `running`, and `&mut self` keeps `run` and `store`
//! apart. R3 by `Stop::Protocol` for a `Pending` without a request; that the other imports do
//! not suspend is the duty of the code that defines them. R4 because `with_switch` keeps its
//! reference inside a closure and `store` gives a context that borrows `self`. R5 and R6
//! because a task future is owned only by `running`, by `parked` or by the local of `run`, all
//! of which are dropped while the Store lives, and because the Store cannot leave its place:
//! `store` gives a `StoreContextMut`, never a `&mut Store` that safe code could swap or replace
//! under the parked tasks. R7 by `Cargo.toml`.
//!
//! # The known gap
//!
//! Each task future holds a `&mut Store`. Several such futures exist at once, which Rust's
//! aliasing rules do not allow on paper. It works because of R2 and because wasmtime's fiber code
//! hands the Store back at each suspension. A public wasmtime API for several suspended calls on
//! one Store would remove the gap; then only this module changes.
//!
//! In wasmtime's terms: an async import suspends its fiber with `StoreFiberYield::KeepStore`
//! (`fiber.rs:298-309`), and wasmtime documents that as "the store must not be used (and that no
//! other fibers may be resumed) until this fiber resumes" (`fiber.rs:271-273`, `403-407`). This
//! module does both. No tool checks it: Miri cannot run wasm. The evidence is the reading below
//! and the stress test in `tasks/tests.rs`, which also runs the assertions of wasmtime's fiber
//! code on every switch.
//!
//! # What the argument rests on
//!
//! Read in wasmtime 48.0.10, paths under `src/runtime/`. `fiber.rs`, `func.rs`, `func/typed.rs`,
//! `linker.rs`, `vm/traphandlers.rs` and `store/gc_disabled.rs` are the same bytes as in 48.0.8,
//! where this reading was first made:
//!
//! - `func/typed.rs:129-146`: `call_async` runs the call on a fiber (`fiber.rs:906-946`). The
//!   future is a `FiberFuture`, which keeps a `&mut StoreOpaque` but uses it only in `poll` and
//!   in `drop` (`fiber.rs:979-1026`). So a future that is not polled does not touch the Store.
//! - `fiber.rs:725-790`: each resume moves the fiber's state into the Store and each suspension
//!   moves it out again, whatever the kind of yield: the wasm stack limit, the guard range, the
//!   executor and the suspend and poll-context pointers (`fiber.rs:606-634`, `683-707`), and the
//!   thread's list of wasm activations with the Store's entry and exit frame fields
//!   (`vm/traphandlers.rs:641-670`, `1260-1293`, `1365-1413`: "restores the state of the store to
//!   just before this async fiber was started"). So between two polls the Store holds no state
//!   of a parked task, and another task can run on it.
//! - `linker.rs:554-568`, `func.rs:2313-2346`, `2606-2632`: an async import is polled on the
//!   fiber, and its `Pending` suspends the fiber. The frames that stay on a parked stack hold
//!   Store references, but no value read from the Store that another task changes: what they
//!   use after the resume is the state that the resume put back.
//! - `func.rs:2396`, `2414`: the GC root scope around an import call is state in the Store that
//!   is not moved. Without `gc` it is nothing (`store/gc_disabled.rs:23-28`). With `gc` (the
//!   `wash-runtime-features` feature) it is the length of the Store's LIFO root list, and leaving
//!   a scope drops the roots above that mark (`store/gc.rs:974-983`,
//!   `gc/enabled/rooting.rs:496-537`). Only host code that holds a GC reference pushes a LIFO
//!   root (`Rooted::new`, `gc/enabled/rooting.rs:990-998`; a collection, `store/gc.rs:188-198`).
//!   The kernel and the JIT modules hold none: they have funcref tables only (a funcref is a
//!   `VMFuncRef` pointer, not a GC reference) and no `externref`, `anyref`, struct, array or
//!   exception, which an engine without `gc` refuses to validate; the host's imports and calls
//!   pass numbers only. So the list stays empty, every scope is 0, and a parked task's open scope
//!   truncates nothing. Nor is the GC heap made: an instantiation makes it only for a module that
//!   needs it (`instance.rs:311-314`).
//! - With `component-model-async`, `FiberFuture` carries `on_release` (`fiber.rs:936`, `982`) and a
//!   `ReleaseStore` yield is a `Pending` too (`fiber.rs:1011-1015`). Only the component model's
//!   own concurrency yields `ReleaseStore`; an import's `block_on` yields `KeepStore`
//!   (`fiber.rs:298-309`). A trap marks the Store trapped (`func.rs:1478-1481`), and the entry
//!   trampoline's trap path resets the Store's `current_thread` (wasmtime-internal-cranelift's
//!   `compiler.rs:1561`), which a switch does not move: only a component reads either. The
//!   suspended fibers whose GC roots wasmtime traces (`fiber.rs:464-477`,
//!   `vm/traphandlers.rs:1311-1330`) are those of that concurrency, never a parked task here,
//!   whose stack holds no GC reference.
//! - `fiber.rs:455-462`, `1020-1026`: a dropped future resumes its fiber once more, with an
//!   error. The suspended import returns it (`fiber.rs:317-324`), the wasm frames unwind as a
//!   trap, and the fiber stack goes back to the Store (`fiber.rs:759-766`). So a drop runs code
//!   on the Store, and falls under R2, R4 and R5 like a poll.

use std::collections::HashMap;
use std::future::{Future, poll_fn};
use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::pin::Pin;
use std::ptr::{self, NonNull};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::task::{Context, Poll, Waker};

use wasmtime::{AsContextMut, Caller, Linker, Store, StoreContextMut, TypedFunc, WasmParams};

/// One request of the kernel: suspend `prev`, then run `next`.
pub(crate) struct Switch {
    pub prev: i64,
    pub next: i64,
    pub is_new: bool,
    pub prev_dead: bool,
}

/// The first task of a CPU.
pub(crate) enum Entry {
    /// CPU 0's boot task: `_start`.
    Start(TypedFunc<(), ()>),
    /// A secondary CPU's first task: `kw_secondary_entry(idle)`.
    Secondary(TypedFunc<i64, ()>, i64),
    /// CPU 0 of a restored kernel: `kw_resume`.
    Resume(TypedFunc<(), ()>),
    /// Another CPU of a restored kernel: `kw_secondary_resume(idle)`.
    SecondaryResume(TypedFunc<i64, ()>, i64),
}

/// How many `wasm_stack_drop` calls may wait for one switch.
pub(crate) const MAX_DROPS: usize = 4_096;

/// The switch state of one CPU, kept in the data of its Store.
#[derive(Default)]
pub(crate) struct SwitchState {
    /// Set by `wasm_switch_to` before it suspends; taken by the driver.
    request: Option<Switch>,
    /// Set by the driver before it resumes a task: the task that switched to it.
    resume: Option<i64>,
    /// The tasks whose stacks `wasm_stack_drop` named since the last switch.
    drops: Vec<i64>,
    /// The ids let go past `MAX_DROPS` (the kernel counts its own as `lost`).
    let_go: u64,
}

/// Store data that holds a `SwitchState`. `Send`, because wasmtime's async calls ask for it.
pub(crate) trait HasSwitch: Send {
    fn switch(&mut self) -> &mut SwitchState;

    /// Called by `wasm_switch_to` before it records the request. An error ends the task's call
    /// at once, with no switch: `Tasks::run` returns it as `Stop::Error`.
    fn before_switch(&mut self) -> wasmtime::Result<()> {
        Ok(())
    }

    /// Called by `wasm_stack_drop` when it first lets an id go in this Store.
    fn first_let_go(&mut self) {}
}

/// Defines `unkernel.wasm_switch_to` (i64,i64,i32,i32)->i64: asks `before_switch`, records the
/// request, returns Pending once.
pub(crate) fn add_switch_import<T: HasSwitch + 'static>(
    linker: &mut Linker<T>,
) -> wasmtime::Result<()> {
    linker.func_wrap_async(
        "unkernel",
        "wasm_switch_to",
        |mut caller: Caller<'_, T>, (prev, next, is_new, prev_dead): (i64, i64, i32, i32)| {
            Box::new(async move {
                caller.data_mut().before_switch()?;
                caller.data_mut().switch().request = Some(Switch {
                    prev,
                    next,
                    is_new: is_new != 0,
                    prev_dead: prev_dead != 0,
                });
                // The one suspension point of a task (R3): pending once, and the driver switches.
                let mut suspended = false;
                poll_fn(|_| match std::mem::replace(&mut suspended, true) {
                    true => Poll::Ready(()),
                    false => Poll::Pending,
                })
                .await;
                let from = caller.data_mut().switch().resume.take();
                from.ok_or_else(|| HostError("wasm_switch_to resumed without a task").into())
            })
        },
    )?;
    Ok(())
}

/// Defines `unkernel.wasm_stack_drop` (i64)->(): records the id; the driver drops that task's
/// parked stack at the next switch. Past `MAX_DROPS` before a switch the id is let go.
pub(crate) fn add_stack_drop_import<T: HasSwitch + 'static>(
    linker: &mut Linker<T>,
) -> wasmtime::Result<()> {
    linker.func_wrap(
        "unkernel",
        "wasm_stack_drop",
        |mut caller: Caller<'_, T>, task: i64| {
            // Only a record: a parked future is never dropped inside another task's poll (R2).
            let s = caller.data_mut().switch();
            if s.drops.len() < MAX_DROPS {
                s.drops.push(task);
                return;
            }
            s.let_go += 1;
            if s.let_go == 1 {
                caller.data_mut().first_let_go();
            }
        },
    )?;
    Ok(())
}

/// A broken rule of the host, found inside an import: the machine ends with exit 255.
#[derive(Debug)]
pub(crate) struct HostError(pub &'static str);

impl std::fmt::Display for HostError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for HostError {}

/// The task futures of one machine, counted across its CPUs, and the cap on them.
pub(crate) struct LiveTasks {
    count: AtomicU32,
    /// None: no cap.
    max: Option<u32>,
}

impl LiveTasks {
    pub(crate) fn new(max: Option<u32>) -> Arc<LiveTasks> {
        Arc::new(LiveTasks {
            count: AtomicU32::new(0),
            max,
        })
    }

    /// The task futures that exist now, on every CPU.
    pub(crate) fn count(&self) -> u32 {
        self.count.load(Ordering::Relaxed)
    }

    /// Counts a CPU's first task, which the cap never refuses.
    fn enter(self: &Arc<Self>) -> Live {
        self.count.fetch_add(1, Ordering::Relaxed);
        Live(self.clone())
    }

    /// Counts a new task, unless the count is at the cap.
    fn try_enter(self: &Arc<Self>) -> Result<Live, TooManyTasks> {
        let max = self.max.unwrap_or(u32::MAX);
        self.count
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
                (n < max).then_some(n + 1)
            })
            .map(|_| Live(self.clone()))
            .map_err(|_| TooManyTasks(max))
    }
}

/// One counted task future; its drop gives the place back.
struct Live(Arc<LiveTasks>);

impl Drop for Live {
    fn drop(&mut self) {
        self.0.count.fetch_sub(1, Ordering::Relaxed);
    }
}

/// A new task past the machine's cap (`Options::max_tasks`): the machine ends with exit 255.
#[derive(Debug)]
pub(crate) struct TooManyTasks(pub u32);

impl std::fmt::Display for TooManyTasks {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the guest has more than {} tasks (max_tasks)", self.0)
    }
}

impl std::error::Error for TooManyTasks {}

/// Why `Tasks::run` returned.
pub(crate) enum Stop {
    /// A task's call ended with an error (a trap, or an error an import returned), or a new task
    /// passed the cap ([`TooManyTasks`]).
    Error(wasmtime::Error),
    /// A task returned: the CPU's entry (`entry`), or `ret_from_fork`.
    Returned { entry: bool },
    /// A switch to a task with no stack; a suspension outside `wasm_switch_to`; `run` after a stop.
    Protocol(&'static str),
}

/// One task: a `call_async` on the shared Store. It starts when it is first polled.
type Task = Pin<Box<dyn Future<Output = wasmtime::Result<bool>>>>;

/// One CPU's Store and its task stacks. See the module documentation for the rules.
pub(crate) struct Tasks<T: 'static> {
    /// The task to poll next; `None` while `run` polls it and after a stop.
    running: Option<Task>,
    /// The suspended tasks, by task id. Never polled here (R2).
    parked: HashMap<i64, Task>,
    /// A leaked `Box`, freed in `Drop`. Not a `Box` field: that would claim the Store as its
    /// own on every move of `Tasks`, against the references of the tasks.
    store: NonNull<Store<T>>,
    ret_from_fork: TypedFunc<(i64, i64), ()>,
    switches: u64,
    /// Parked stacks freed because `wasm_stack_drop` named them.
    dropped: u64,
    /// The machine's count, which every task future of this CPU is in.
    live: Arc<LiveTasks>,
    /// R1: not `Send`, not `Sync`.
    _one_thread: PhantomData<*mut ()>,
}

impl<T: HasSwitch + 'static> Tasks<T> {
    /// Takes the Store of one CPU. The first task, a call of `entry`, runs on the first `run`.
    /// Its task futures are counted in `live`.
    pub(crate) fn new(
        store: Store<T>,
        entry: Entry,
        ret_from_fork: TypedFunc<(i64, i64), ()>,
        live: Arc<LiveTasks>,
    ) -> Self {
        let store = NonNull::from(Box::leak(Box::new(store)));
        let one = live.enter();
        let first = match entry {
            Entry::Start(start) => Self::task(store, start, (), true, one),
            Entry::Secondary(secondary, idle) => Self::task(store, secondary, idle, true, one),
            Entry::Resume(resume) => Self::task(store, resume, (), true, one),
            Entry::SecondaryResume(resume, idle) => Self::task(store, resume, idle, true, one),
        };
        Tasks {
            running: Some(first),
            parked: HashMap::new(),
            store,
            ret_from_fork,
            switches: 0,
            dropped: 0,
            live,
            _one_thread: PhantomData,
        }
    }

    /// Makes the future of a task that calls `func`, the CPU's entry when `entry`; it ends with
    /// `entry`. Nothing runs before its first poll. It holds `live` until it is dropped.
    fn task<P>(
        store: NonNull<Store<T>>,
        func: TypedFunc<P, ()>,
        params: P,
        entry: bool,
        live: Live,
    ) -> Task
    where
        P: WasmParams + Sync + 'static,
    {
        Box::pin(async move {
            let _live = live;
            // SAFETY: the Store outlives this future (R5, R6). The reference is used only while the
            // future is polled or dropped, one at a time on one thread (R1, R2); the known gap.
            let store = unsafe { &mut *store.as_ptr() };
            func.call_async(store, params).await.map(|()| entry)
        })
    }

    /// Runs tasks until one of them ends or a rule is broken. Not to be called from an import.
    pub(crate) fn run(&mut self) -> Stop {
        let mut cx = Context::from_waker(Waker::noop());
        loop {
            // Owned by this frame while it is polled: a stop or a panic drops it before the Store.
            let Some(mut task) = self.running.take() else {
                return Stop::Protocol("run was called after a stop");
            };
            // R2: the only poll of the module, and `task` is in neither `running` nor `parked`.
            match task.as_mut().poll(&mut cx) {
                Poll::Ready(Ok(entry)) => return Stop::Returned { entry },
                Poll::Ready(Err(e)) => return Stop::Error(e),
                Poll::Pending => {}
            }
            let (request, drops) =
                self.with_switch(|s| (s.request.take(), std::mem::take(&mut s.drops)));
            let Some(switch) = request else {
                return Stop::Protocol("a task suspended outside wasm_switch_to");
            };
            for id in drops {
                // `prev` is still running; an id with no parked stack is a no-op.
                if id != switch.prev
                    && let Some(stale) = self.parked.remove(&id)
                {
                    drop(stale);
                    self.dropped += 1;
                }
            }
            if switch.prev_dead {
                // Unwinds the dead task's wasm frames and frees its stack.
                drop(task);
            } else {
                // An older stack under the same id can never run again: it is dropped, not leaked.
                drop(self.parked.insert(switch.prev, task));
            }
            let next = if switch.is_new {
                // A task that starts again on a fresh stack never resumes its old one.
                drop(self.parked.remove(&switch.next));
                // After every drop above, so a stack that went gave its place to this one.
                let live = match self.live.try_enter() {
                    Ok(live) => live,
                    Err(cap) => return Stop::Error(wasmtime::Error::new(cap)),
                };
                let params = (switch.prev, switch.next);
                Self::task(self.store, self.ret_from_fork.clone(), params, false, live)
            } else {
                let Some(next) = self.parked.remove(&switch.next) else {
                    return Stop::Protocol("switch to a task with no stack");
                };
                self.with_switch(|s| s.resume = Some(switch.prev));
                next
            };
            self.running = Some(next);
            self.switches += 1;
        }
    }

    /// The Store, only while `run` is not on the stack. A context and not `&mut Store`: the
    /// tasks point at the Store, and through a context it cannot be swapped or replaced (R5).
    pub(crate) fn store(&mut self) -> StoreContextMut<'_, T> {
        // SAFETY: the Store lives until `Drop`. `&mut self` shows that no task future is polled or
        // dropped now (R2), and the borrow ends before the next poll (R4); the known gap.
        unsafe { self.store.as_mut() }.as_context_mut()
    }

    /// Uses the switch state between two polls; the Store borrow ends inside (R4).
    fn with_switch<R>(&mut self, f: impl FnOnce(&mut SwitchState) -> R) -> R {
        f(self.store().data_mut().switch())
    }

    /// Drops every task (running and parked) first, then the Store, and returns its data (R5's
    /// order). Only between runs: after a stop, or before the first `run`.
    pub(crate) fn into_data(self) -> T {
        // `Drop` would free the Store a second time: the fields are let go here instead.
        let mut this = ManuallyDrop::new(self);
        this.running = None;
        drop(std::mem::take(&mut this.parked));
        // SAFETY: read once each, and `this` is never dropped, so each is dropped once, here.
        drop(unsafe { (ptr::read(&this.live), ptr::read(&this.ret_from_fork)) });
        // SAFETY: the `Box` that `new` leaked, taken back once; `this` is never dropped, and no
        // task future is left to use the Store (R5, R6).
        let store = unsafe { Box::from_raw(this.store.as_ptr()) };
        (*store).into_data()
    }

    /// How many tasks are suspended now.
    #[cfg(test)]
    pub(crate) fn parked(&self) -> usize {
        self.parked.len()
    }

    /// How many switches the driver has made.
    pub(crate) fn switches(&self) -> u64 {
        self.switches
    }

    /// How many parked stacks the driver freed for `wasm_stack_drop`.
    #[cfg(test)]
    pub(crate) fn dropped(&self) -> u64 {
        self.dropped
    }

    /// How many ids `wasm_stack_drop` let go past `MAX_DROPS`.
    #[cfg(test)]
    pub(crate) fn let_go(&mut self) -> u64 {
        self.with_switch(|s| s.let_go)
    }
}

impl<T: 'static> Drop for Tasks<T> {
    fn drop(&mut self) {
        // R5: the task futures go first. Each drop unwinds its task on the Store.
        self.running = None;
        self.parked.clear();
        // SAFETY: the `Box` that `new` leaked, freed only here. No task future is left to use
        // the Store (R5, R6): `running` and `parked` were their only owners.
        drop(unsafe { Box::from_raw(self.store.as_ptr()) });
    }
}

#[cfg(test)]
mod tests;
