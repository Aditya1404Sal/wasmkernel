// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The shared state of a `Sandboxes`: its owners, the slot counts, the start permits and the
//! base; open, the calls' lookup, close, list and shutdown (§6.6).
//!
//! Locks are taken in the order registry, owner table, slot (SB2), and none is held across a
//! machine call (SB1).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::thread;
use std::time::Duration;

use wasmkernel::{
    Control, Exit as MachineExit, KernelSet, Machine, Snapshot, SnapshotError, SnapshotOptions,
};

use crate::base::{self, BaseCell};
use crate::command::end_reason;
use crate::config::{Config, HostLimits, Stats};
use crate::egress;
use crate::error::{Error, Limit};
use crate::keeper::Keeper;
use crate::names::check_name;
use crate::options::options;
use crate::slot::{EndedTable, Op, Phase, Slot, SlotState, lock};
use crate::store::{self, Paths};
use crate::{Info, Opened, OwnerSpec, State, StateView};

/// The default owner's save key.
const DEFAULT_OWNER: &str = "default";

/// What the handles of one `Sandboxes` share.
pub(crate) struct Inner {
    pub(crate) config: Config,
    set: KernelSet,
    paths: Option<Paths>,
    registry: Mutex<Registry>,
    permits: Permits,
    base: BaseCell,
    live: AtomicUsize,
    bases_built: AtomicUsize,
    pub(crate) default_owner: Arc<OwnerState>,
    pub(crate) keeper: Keeper,
}

impl Drop for Inner {
    /// The last handle's drop stops the keeper; the machines stop without waiting.
    fn drop(&mut self) {
        self.keeper.stop();
    }
}

struct Registry {
    /// `shutdown` ran: no new owner, no open.
    shut: bool,
    /// Slots taken across the owners.
    slots: usize,
    owners: HashMap<u64, Arc<OwnerState>>,
    next_owner: u64,
}

/// One owner's live space.
pub(crate) struct OwnerState {
    id: u64,
    pub(crate) key: String,
    /// The folder name of this owner's saved states.
    okey: String,
    spec: OwnerSpec,
    table: Mutex<OwnerTable>,
}

#[derive(Default)]
struct OwnerTable {
    closed: bool,
    live: HashMap<String, Arc<Slot>>,
    ended: EndedTable,
    /// Slots this owner holds: its starting and running sandboxes.
    slots: usize,
    /// Names being saved now, which count against `max_saved_per_owner` before their file is there.
    saving: HashSet<String>,
}

impl OwnerTable {
    fn holds(&self, slot: &Arc<Slot>) -> bool {
        self.live
            .get(slot.name())
            .is_some_and(|s| Arc::ptr_eq(s, slot))
    }
}

/// `concurrent_starts` permits: starts, restores, saves, forks and suspends.
struct Permits {
    free: Mutex<usize>,
    freed: Condvar,
}

struct Permit<'a>(&'a Permits);

impl Permits {
    fn acquire(&self) -> Permit<'_> {
        let mut free = lock(&self.free);
        while *free == 0 {
            free = self
                .freed
                .wait(free)
                .unwrap_or_else(PoisonError::into_inner);
        }
        *free -= 1;
        Permit(self)
    }
}

impl Drop for Permit<'_> {
    fn drop(&mut self) {
        *lock(&self.0.free) += 1;
        self.0.freed.notify_one();
    }
}

/// What a start restores.
enum Source {
    Saved(PathBuf),
    Base(Arc<Snapshot>),
}

/// What `open` found under a name.
enum Found {
    /// Made now, its slots taken: its start is the caller's.
    New(Arc<Slot>),
    Old(Arc<Slot>),
}

/// A host slot and one of the owner's, else the limit that refuses.
fn take_slot(reg: &mut Registry, table: &mut OwnerTable, l: &HostLimits) -> Result<(), Error> {
    if table.slots >= l.max_sandboxes_per_owner {
        return Err(Error::LimitReached(Limit::SandboxesPerOwner));
    }
    if reg.slots >= l.max_sandboxes {
        return Err(Error::LimitReached(Limit::Sandboxes));
    }
    reg.slots += 1;
    table.slots += 1;
    Ok(())
}

/// Moves a running slot whose machine has ended to `Ended`: its reason and its machine.
fn end_if_ended(state: &mut SlotState) -> Option<(String, Machine)> {
    let Phase::Running(machine) = &state.phase else {
        return None;
    };
    let reason = end_reason(&machine.wait_timeout(Duration::ZERO)?);
    match std::mem::replace(&mut state.phase, Phase::Ended(reason.clone())) {
        Phase::Running(machine) => Some((reason, machine)),
        _ => None,
    }
}

/// A name in its owner's `saving` set until this drops.
struct Saving<'a> {
    owner: &'a OwnerState,
    name: String,
}

impl Drop for Saving<'_> {
    fn drop(&mut self) {
        lock(&self.owner.table).saving.remove(&self.name);
    }
}

/// Clears the slot's op when the call ends, also by a panic.
struct OpGuard<'a>(&'a Slot);

impl Drop for OpGuard<'_> {
    fn drop(&mut self) {
        self.0.lock().op = None;
        self.0.notify();
    }
}

/// How often a snapshot that packets in flight refuse is tried, and the wait between tries.
const SNAPSHOT_TRIES: u32 = 3;
const SNAPSHOT_RETRY: Duration = Duration::from_millis(50);

/// A snapshot of the running machine with the caches dropped; blocks.
fn snapshot_now(machine: &Machine) -> Result<Arc<Snapshot>, Error> {
    let mut tries = 0;
    loop {
        let opts = SnapshotOptions {
            stop: false,
            drop_caches: Some(true),
            ..SnapshotOptions::default()
        };
        match machine.snapshot(opts) {
            Ok(snap) => return Ok(snap),
            Err(SnapshotError::Failed(text))
                if text.ends_with(" in flight") && tries < SNAPSHOT_TRIES =>
            {
                tries += 1;
                thread::sleep(SNAPSHOT_RETRY);
            }
            Err(e) => {
                if let Some(exit) = machine.wait_timeout(Duration::ZERO) {
                    return Err(Error::SandboxEnded(end_reason(&exit)));
                }
                return Err(Error::Other(format!("the save failed: {e}")));
            }
        }
    }
}

impl OwnerState {
    fn new(id: u64, spec: OwnerSpec) -> OwnerState {
        OwnerState {
            id,
            key: spec.save_key.clone(),
            okey: store::okey(&spec.save_key),
            spec,
            table: Mutex::new(OwnerTable::default()),
        }
    }
}

impl Inner {
    pub(crate) fn new(config: Config, set: KernelSet) -> Inner {
        let default = OwnerSpec {
            save_key: DEFAULT_OWNER.into(),
            labels: Vec::new(),
        };
        let default_owner = Arc::new(OwnerState::new(0, default));
        let registry = Registry {
            shut: false,
            slots: 0,
            owners: HashMap::from([(0, default_owner.clone())]),
            next_owner: 1,
        };
        Inner {
            permits: Permits {
                free: Mutex::new(config.limits.concurrent_starts),
                freed: Condvar::new(),
            },
            paths: config.save_dir.as_deref().map(Paths::new),
            config,
            set,
            registry: Mutex::new(registry),
            base: BaseCell::new(),
            live: AtomicUsize::new(0),
            bases_built: AtomicUsize::new(0),
            default_owner,
            keeper: Keeper::new(),
        }
    }

    pub(crate) fn stats(&self) -> Stats {
        Stats {
            live: self.live.load(Ordering::SeqCst),
            bases_built: self.bases_built.load(Ordering::SeqCst),
            max_sandboxes: self.config.limits.max_sandboxes,
        }
    }

    /// The base: built on this thread by the first caller, the others wait.
    pub(crate) fn base(&self) -> Result<Arc<Snapshot>, Error> {
        self.base.get(|| {
            let key = base::base_key(&self.config, &self.set);
            if let Some(paths) = &self.paths {
                let file = paths.base(&key);
                if file.is_file() {
                    match store::read_saved(&file) {
                        Ok(snap) => return Ok(Arc::new(snap)),
                        Err(e) => tracing::warn!(
                            "{}: the saved base is unusable: {e}",
                            self.config.log_prefix
                        ),
                    }
                }
            }
            self.bases_built.fetch_add(1, Ordering::SeqCst);
            let made = base::build(&self.config, &self.set)?;
            if let Some(paths) = &self.paths
                && let Err(e) = store::write_base(paths, &key, &self.config, &self.set, &made)
            {
                tracing::warn!("{}: the base was not saved: {e}", self.config.log_prefix);
            }
            Ok(made)
        })
    }

    pub(crate) fn add_owner(&self, spec: OwnerSpec) -> Result<Arc<OwnerState>, Error> {
        let mut reg = lock(&self.registry);
        if reg.shut {
            return Err(Error::OwnerClosed);
        }
        let id = reg.next_owner;
        reg.next_owner = id.wrapping_add(1);
        let owner = Arc::new(OwnerState::new(id, spec));
        reg.owners.insert(id, owner.clone());
        Ok(owner)
    }

    /// Gives back a slot of `owner` and its host slot.
    fn release(&self, owner: &OwnerState) {
        let mut reg = lock(&self.registry);
        let mut table = lock(&owner.table);
        reg.slots = reg.slots.saturating_sub(1);
        table.slots = table.slots.saturating_sub(1);
    }

    /// A live sandbox as it is, else a fresh one from the base.
    pub(crate) fn open(&self, owner: &OwnerState, name: &str) -> Result<Opened, Error> {
        check_name(name)?;
        loop {
            let found = {
                let mut reg = lock(&self.registry);
                let mut table = lock(&owner.table);
                if reg.shut || table.closed {
                    return Err(Error::OwnerClosed);
                }
                match table.live.get(name) {
                    Some(slot) => Found::Old(slot.clone()),
                    None => {
                        take_slot(&mut reg, &mut table, &self.config.limits)?;
                        let slot = Slot::new(&owner.key, name, &self.config.log_prefix);
                        table.live.insert(name.to_string(), slot.clone());
                        table.ended.remove(name);
                        Found::New(slot)
                    }
                }
            };
            let slot = match found {
                Found::New(slot) => return self.start(owner, &slot),
                Found::Old(slot) => slot,
            };
            let mut state = slot.ready();
            if let Some((reason, machine)) = end_if_ended(&mut state) {
                drop(state);
                self.record_end(owner, &slot, &reason, machine);
                return Err(Error::SandboxEnded(reason));
            }
            match &state.phase {
                Phase::Running(_) => return Ok(Opened::Running),
                Phase::Ended(reason) => return Err(Error::SandboxEnded(reason.clone())),
                // Closed while this call waited: the name is free again.
                Phase::Closed | Phase::Starting => continue,
            }
        }
    }

    /// Starts `slot` (in its owner's table, its slots taken) from the base.
    fn start(&self, owner: &OwnerState, slot: &Arc<Slot>) -> Result<Opened, Error> {
        match self.start_machine(owner, slot) {
            Ok((machine, opened)) => {
                {
                    let table = lock(&owner.table);
                    if !table.closed && table.holds(slot) {
                        slot.lock().phase = Phase::Running(machine);
                        self.live.fetch_add(1, Ordering::SeqCst);
                        slot.notify();
                        return Ok(opened);
                    }
                }
                // The owner closed during the start: nothing stays.
                machine.stop(MachineExit {
                    code: 0,
                    reason: "the owner is closed".into(),
                });
                self.start_failed(owner, slot);
                Err(Error::OwnerClosed)
            }
            Err(e) => {
                {
                    let mut table = lock(&owner.table);
                    if table.holds(slot) {
                        table.live.remove(slot.name());
                    }
                }
                self.start_failed(owner, slot);
                Err(e)
            }
        }
    }

    fn start_failed(&self, owner: &OwnerState, slot: &Slot) {
        slot.lock().phase = Phase::Closed;
        slot.notify();
        self.release(owner);
    }

    /// The machine of `slot`: from its saved state if it has one, else from the base.
    fn start_machine(&self, owner: &OwnerState, slot: &Slot) -> Result<(Machine, Opened), Error> {
        let saved = self
            .paths
            .as_ref()
            .map(|p| p.snapshot(&owner.okey, slot.name()))
            .filter(|file| file.is_file());
        let source = match saved {
            Some(file) => Source::Saved(file),
            None => Source::Base(self.base()?),
        };
        let _permit = self.permits.acquire();
        let (snap, opened) = match source {
            Source::Saved(file) => (Arc::new(store::read_saved(&file)?), Opened::Restored),
            Source::Base(base) => (base, Opened::Fresh),
        };
        let net = egress::net(&self.config, &owner.key, slot.name());
        let (out, log) = slot.writers();
        let opts = options(&self.config, &self.set, net, Some(snap));
        let machine = Machine::start(opts, Control::new(), out, log).map_err(|e| {
            if opened == Opened::Restored {
                return Error::RestoreFailed(format!("exit {}: {}", e.code, e.reason));
            }
            Error::Other(format!(
                "the start failed: exit {}: {}; the console's end: {}",
                e.code,
                e.reason,
                slot.console_end()
            ))
        })?;
        Ok((machine, opened))
    }

    fn find(&self, owner: &OwnerState, name: &str) -> Result<Arc<Slot>, Error> {
        let table = lock(&owner.table);
        if table.closed {
            return Err(Error::OwnerClosed);
        }
        if let Some(slot) = table.live.get(name) {
            return Ok(slot.clone());
        }
        match table.ended.get(name) {
            Some(reason) => Err(Error::SandboxEnded(reason.into())),
            None => Err(Error::NoSuchSandbox),
        }
    }

    /// The sandbox and its machine, once no start and no op holds it.
    pub(crate) fn running(
        &self,
        owner: &OwnerState,
        name: &str,
    ) -> Result<(Arc<Slot>, Machine), Error> {
        loop {
            let slot = self.find(owner, name)?;
            let mut state = slot.ready();
            if let Some((reason, machine)) = end_if_ended(&mut state) {
                drop(state);
                self.record_end(owner, &slot, &reason, machine);
                return Err(Error::SandboxEnded(reason));
            }
            match &state.phase {
                Phase::Running(machine) => {
                    let machine = machine.clone();
                    drop(state);
                    return Ok((slot, machine));
                }
                Phase::Ended(reason) => return Err(Error::SandboxEnded(reason.clone())),
                // Closed while this call waited: look the name up again.
                Phase::Closed | Phase::Starting => continue,
            }
        }
    }

    /// Runs `f` on the running sandbox `name`; a `SandboxEnded` answer moves it to `Ended` now.
    pub(crate) fn call<T>(
        &self,
        owner: &OwnerState,
        name: &str,
        f: impl FnOnce(&Arc<Slot>, Machine) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let (slot, machine) = self.running(owner, name)?;
        let done = f(&slot, machine);
        if let Err(Error::SandboxEnded(_)) = &done {
            let ended = {
                let mut state = slot.lock();
                if state.op.is_none() {
                    end_if_ended(&mut state)
                } else {
                    None
                }
            };
            if let Some((reason, machine)) = ended {
                self.record_end(owner, &slot, &reason, machine);
            }
        }
        done
    }

    /// After `end_if_ended`, with no slot lock held: the name to the ended table, the slots back.
    fn record_end(&self, owner: &OwnerState, slot: &Arc<Slot>, reason: &str, machine: Machine) {
        slot.notify();
        {
            let mut table = lock(&owner.table);
            if table.holds(slot) {
                table.live.remove(slot.name());
                table
                    .ended
                    .insert(slot.name().to_string(), reason.to_string());
            }
        }
        tracing::info!(
            owner = %owner.key,
            sandbox = slot.name(),
            "{}: {} ended: {reason}; the console's end: {}",
            self.config.log_prefix,
            slot.name(),
            slot.console_end()
        );
        drop(machine);
        self.live.fetch_sub(1, Ordering::SeqCst);
        self.release(owner);
    }

    /// Moves every running sandbox whose machine has ended to `Ended`, without a call; it waits
    /// for no op and blocks on nothing (the keeper's sweep).
    pub(crate) fn settle_ended(&self) {
        let owners: Vec<Arc<OwnerState>> = lock(&self.registry).owners.values().cloned().collect();
        for owner in owners {
            let slots: Vec<Arc<Slot>> = lock(&owner.table).live.values().cloned().collect();
            for slot in slots {
                let ended = {
                    let mut state = slot.lock();
                    if state.op.is_none() {
                        end_if_ended(&mut state)
                    } else {
                        None
                    }
                };
                if let Some((reason, machine)) = ended {
                    self.record_end(&owner, &slot, &reason, machine);
                }
            }
        }
    }

    /// The sandbox's state; it waits for no op.
    pub(crate) fn state(&self, owner: &OwnerState, name: &str) -> Result<State, Error> {
        let slot = match self.find(owner, name) {
            Ok(slot) => slot,
            Err(Error::SandboxEnded(reason)) => return Ok(State::Ended(reason)),
            Err(e) => return Err(e),
        };
        let (state, ended) = {
            let mut state = slot.lock();
            let ended = if state.op.is_none() {
                end_if_ended(&mut state)
            } else {
                None
            };
            let shown = match &state.phase {
                Phase::Starting | Phase::Running(_) => Ok(State::Running),
                Phase::Ended(reason) => Ok(State::Ended(reason.clone())),
                Phase::Closed => Err(Error::NoSuchSandbox),
            };
            (shown, ended)
        };
        if let Some((reason, machine)) = ended {
            self.record_end(owner, &slot, &reason, machine);
        }
        state
    }

    /// The owner's sandboxes by name: running and ended ones; it waits for no op.
    pub(crate) fn list(&self, owner: &OwnerState) -> Result<Vec<Info>, Error> {
        let (slots, ended) = {
            let table = lock(&owner.table);
            if table.closed {
                return Err(Error::OwnerClosed);
            }
            let slots: Vec<Arc<Slot>> = table.live.values().cloned().collect();
            let ended: Vec<String> = table.ended.names().map(String::from).collect();
            (slots, ended)
        };
        let starting: Vec<String> = slots.iter().map(|s| s.name().to_string()).collect();
        let mut infos: BTreeMap<String, StateView> = ended
            .into_iter()
            .map(|name| (name, StateView::Ended))
            .collect();
        for slot in slots {
            let (view, ended) = {
                let mut state = slot.lock();
                let ended = if state.op.is_none() {
                    end_if_ended(&mut state)
                } else {
                    None
                };
                let view = match &state.phase {
                    Phase::Running(_) => Some(StateView::Running),
                    Phase::Ended(_) => Some(StateView::Ended),
                    Phase::Starting | Phase::Closed => None,
                };
                (view, ended)
            };
            if let Some((reason, machine)) = ended {
                self.record_end(owner, &slot, &reason, machine);
            }
            if let Some(view) = view {
                infos.insert(slot.name().to_string(), view);
            }
        }
        if let Some(paths) = &self.paths {
            for name in store::saved_names(paths, &owner.okey) {
                // A name that is starting shows once it runs.
                if !infos.contains_key(&name) && !starting.contains(&name) {
                    infos.insert(name, StateView::SavedOnly);
                }
            }
        }
        Ok(infos
            .into_iter()
            .map(|(name, state)| Info {
                saved_bytes: self
                    .paths
                    .as_ref()
                    .and_then(|p| store::saved_bytes(p, &owner.okey, &name)),
                name,
                state,
            })
            .collect())
    }

    pub(crate) fn delete_saved(&self, owner: &OwnerState, name: &str) -> Result<(), Error> {
        check_name(name)?;
        if lock(&owner.table).closed {
            return Err(Error::OwnerClosed);
        }
        let paths = self.save_paths()?;
        store::delete_saved(paths, &owner.okey, name)
    }

    fn save_paths(&self) -> Result<&Paths, Error> {
        self.paths
            .as_ref()
            .ok_or_else(|| Error::NotSupported("save-dir is not set".into()))
    }

    /// Takes `op` on the running sandbox `name` once no start and no op holds it; `Busy` while a
    /// command runs (a saved state never holds a half-run command).
    fn begin_op(
        &self,
        owner: &OwnerState,
        name: &str,
        op: Op,
    ) -> Result<(Arc<Slot>, Machine), Error> {
        loop {
            let slot = self.find(owner, name)?;
            let mut state = slot.ready();
            if let Some((reason, machine)) = end_if_ended(&mut state) {
                drop(state);
                self.record_end(owner, &slot, &reason, machine);
                return Err(Error::SandboxEnded(reason));
            }
            match &state.phase {
                Phase::Running(machine) => {
                    let machine = machine.clone();
                    if !slot.jobs().is_empty() {
                        return Err(Error::Busy("a command is running".into()));
                    }
                    state.op = Some(op);
                    drop(state);
                    return Ok((slot, machine));
                }
                Phase::Ended(reason) => return Err(Error::SandboxEnded(reason.clone())),
                Phase::Closed | Phase::Starting => continue,
            }
        }
    }

    /// Saves the sandbox `name` now (op `Save`); the machine runs on; the size on disk.
    pub(crate) fn save(&self, owner: &OwnerState, name: &str) -> Result<u64, Error> {
        let paths = self.save_paths()?;
        let (slot, machine) = self.begin_op(owner, name, Op::Save)?;
        let done = {
            let _op = OpGuard(&slot);
            self.write_state(paths, owner, name, &machine)
        };
        if let Err(Error::SandboxEnded(_)) = &done {
            let ended = end_if_ended(&mut slot.lock());
            if let Some((reason, machine)) = ended {
                self.record_end(owner, &slot, &reason, machine);
            }
        }
        done
    }

    /// The limit check, then the snapshot and the files, under a start permit.
    fn write_state(
        &self,
        paths: &Paths,
        owner: &OwnerState,
        name: &str,
        machine: &Machine,
    ) -> Result<u64, Error> {
        let _saving = self.reserve_saved(paths, owner, name)?;
        let _permit = self.permits.acquire();
        let snap = snapshot_now(machine)?;
        store::write_saved(
            paths,
            &owner.spec,
            name,
            &self.config,
            &self.set,
            &snap,
            None,
        )
        .map_err(|e| Error::Other(format!("the save failed: {e}")))
    }

    /// Counts `name` against `max_saved_per_owner` (the files there and the saves under way)
    /// until the returned guard drops; a name that is saved already is replaced, not counted twice.
    fn reserve_saved<'a>(
        &self,
        paths: &Paths,
        owner: &'a OwnerState,
        name: &str,
    ) -> Result<Saving<'a>, Error> {
        let mut table = lock(&owner.table);
        let mut names: HashSet<String> =
            store::saved_names(paths, &owner.okey).into_iter().collect();
        names.extend(table.saving.iter().cloned());
        if names.len() >= self.config.limits.max_saved_per_owner && !names.contains(name) {
            return Err(Error::LimitReached(Limit::SavedPerOwner));
        }
        table.saving.insert(name.to_string());
        Ok(Saving {
            owner,
            name: name.to_string(),
        })
    }

    /// Stops the sandbox `name`; its name is free.
    pub(crate) fn close(&self, owner: &OwnerState, name: &str) -> Result<(), Error> {
        let slot = {
            let mut table = lock(&owner.table);
            if table.closed {
                return Err(Error::OwnerClosed);
            }
            match table.live.get(name) {
                Some(slot) => slot.clone(),
                None => {
                    return table
                        .ended
                        .remove(name)
                        .map(drop)
                        .ok_or(Error::NoSuchSandbox);
                }
            }
        };
        self.close_slot(owner, &slot, "closed")
    }

    /// Op `Close`: waits for a start or an op, frees the name, then stops the machine.
    fn close_slot(&self, owner: &OwnerState, slot: &Arc<Slot>, why: &str) -> Result<(), Error> {
        {
            let mut state = slot.ready();
            match state.phase {
                Phase::Closed => return Err(Error::NoSuchSandbox),
                Phase::Ended(_) => {
                    drop(state);
                    lock(&owner.table).ended.remove(slot.name());
                    return Ok(());
                }
                Phase::Starting | Phase::Running(_) => {}
            }
            state.op = Some(Op::Close);
        }
        {
            let mut table = lock(&owner.table);
            if table.holds(slot) {
                table.live.remove(slot.name());
            }
        }
        let phase = {
            let mut state = slot.lock();
            state.op = None;
            std::mem::replace(&mut state.phase, Phase::Closed)
        };
        slot.notify();
        if let Phase::Running(machine) = phase {
            machine.stop(MachineExit {
                code: 0,
                reason: why.into(),
            });
            drop(machine);
            self.live.fetch_sub(1, Ordering::SeqCst);
            self.release(owner);
        }
        Ok(())
    }

    /// Marks the owner closed and takes its live sandboxes out of its table.
    fn drain(owner: &OwnerState) -> Vec<Arc<Slot>> {
        let mut table = lock(&owner.table);
        table.closed = true;
        table.ended = EndedTable::default();
        table.live.drain().map(|(_, slot)| slot).collect()
    }

    /// Closes the owner's sandboxes without saving; later calls answer `OwnerClosed`.
    pub(crate) fn close_owner(&self, owner: &Arc<OwnerState>) {
        let slots = Self::drain(owner);
        lock(&self.registry).owners.remove(&owner.id);
        let all = slots.into_iter().map(|s| (owner.clone(), s)).collect();
        self.close_all(all, "the owner is closed");
    }

    /// Closes every owner's sandboxes without saving and stops the keeper; returns once the
    /// machines have ended.
    pub(crate) fn shutdown(&self) {
        let owners: Vec<Arc<OwnerState>> = {
            let mut reg = lock(&self.registry);
            reg.shut = true;
            reg.owners.drain().map(|(_, owner)| owner).collect()
        };
        let all = owners
            .iter()
            .flat_map(|o| Self::drain(o).into_iter().map(|s| (o.clone(), s)))
            .collect();
        self.close_all(all, "shut down");
        self.keeper.stop();
    }

    /// Closes the sandboxes in parallel, each on a scoped thread, and waits for them all.
    fn close_all(&self, slots: Vec<(Arc<OwnerState>, Arc<Slot>)>, why: &str) {
        thread::scope(|scope| {
            for (owner, slot) in &slots {
                let close = || {
                    let _ = self.close_slot(owner, slot, why);
                };
                let spawned = thread::Builder::new()
                    .name("wks-job".into())
                    .spawn_scoped(scope, close);
                if spawned.is_err() {
                    close();
                }
            }
        });
    }
}
