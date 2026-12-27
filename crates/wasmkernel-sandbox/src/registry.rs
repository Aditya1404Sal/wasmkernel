// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The shared state of a `Sandboxes`: its owners, the slot counts, the start permits and the
//! base; open, the calls' lookup (a suspended sandbox restored first), close, list and shutdown
//! (§6.6). The ops that save a sandbox are in `save.rs`.
//!
//! Locks are taken in the order registry, owner table, slot (SB2), and none is held across a
//! machine call (SB1).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use wasmkernel::{Control, DataArg, Exit as MachineExit, KernelSet, Machine, Snapshot};

use crate::base::{self, BaseCell, BaseDisk};
use crate::command::end_reason;
use crate::config::{Config, Stats};
use crate::disk;
use crate::egress;
use crate::error::{Error, Limit};
use crate::keeper::Keeper;
use crate::maps;
use crate::names::check_name;
use crate::options::options;
use crate::running::Job;
use crate::slot::{EndedTable, Op, Phase, Slot, SlotState, lock};
use crate::store::{self, Paths};
use crate::{Info, Opened, OwnerSpec, State, StateView};

/// The default owner's save key.
const DEFAULT_OWNER: &str = "default";

/// The next owner's id, unique in the process across every `Sandboxes`.
static NEXT_OWNER: AtomicU64 = AtomicU64::new(1);

/// What the handles of one `Sandboxes` share.
pub(crate) struct Inner {
    pub(crate) config: Config,
    pub(crate) set: KernelSet,
    pub(crate) paths: Option<Paths>,
    /// Where the base's files are: `base_dir`, else `save_dir`.
    base_paths: Option<Paths>,
    pub(crate) registry: Mutex<Registry>,
    pub(crate) permits: Permits,
    base: BaseCell,
    /// The base build's machine while it runs: `shutdown` stops it.
    building: Mutex<Option<Arc<Control>>>,
    /// The keeper's threads that close dropped owners: `shutdown` waits for them.
    pub(crate) closing: Mutex<Vec<JoinHandle<()>>>,
    /// Starts from a slot's `Starting` to the end of `finish_start`: `shutdown` waits for them,
    /// also the ones a closed owner left.
    starts: Mutex<usize>,
    start_ended: Condvar,
    pub(crate) live: AtomicUsize,
    bases_built: AtomicUsize,
    pub(crate) default_owner: Arc<OwnerState>,
    pub(crate) keeper: Keeper,
}

impl Drop for Inner {
    /// The last handle's drop stops the keeper and gives back the map budget of the machines it
    /// drops; they stop without waiting.
    fn drop(&mut self) {
        self.keeper.stop();
        let slots = self
            .registry
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .slots;
        let slots = u64::try_from(slots).unwrap_or(u64::MAX);
        maps::give_back(maps::budget_of(&self.config).saturating_mul(slots));
    }
}

pub(crate) struct Registry {
    /// `shutdown` ran: no new owner, no open.
    pub(crate) shut: bool,
    /// Slots taken across the owners.
    slots: usize,
    pub(crate) owners: HashMap<u64, Arc<OwnerState>>,
}

/// One owner's live space.
pub(crate) struct OwnerState {
    pub(crate) id: u64,
    pub(crate) key: String,
    /// The folder name of this owner's saved states.
    pub(crate) okey: String,
    pub(crate) spec: OwnerSpec,
    pub(crate) table: Mutex<OwnerTable>,
}

#[derive(Default)]
pub(crate) struct OwnerTable {
    pub(crate) closed: bool,
    pub(crate) live: HashMap<String, Arc<Slot>>,
    ended: EndedTable,
    /// Slots this owner holds: its starting and running sandboxes.
    slots: usize,
    /// Names being saved now, which count against `max_saved_per_owner` before their file is there.
    pub(crate) saving: HashSet<String>,
    /// Saves that have ended: a listing of the folder taken across one may miss its file.
    pub(crate) saves_ended: u64,
}

impl OwnerTable {
    fn holds(&self, slot: &Arc<Slot>) -> bool {
        self.live
            .get(slot.name())
            .is_some_and(|s| Arc::ptr_eq(s, slot))
    }
}

/// `concurrent_starts` permits: starts, restores, saves, forks and suspends.
pub(crate) struct Permits {
    free: Mutex<usize>,
    freed: Condvar,
}

pub(crate) struct Permit<'a>(&'a Permits);

impl Permits {
    pub(crate) fn acquire(&self) -> Permit<'_> {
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

/// What `close_slot` closes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Closing {
    /// Any sandbox, once its start or op ends.
    Any,
    /// Only a suspended one.
    Suspended,
    /// Any but one still starting, without waiting for it.
    NotStarting,
}

/// What `open` found under a name.
enum Found<'a> {
    /// Made now, its slots taken: its start is the caller's, and so is its count.
    New(Arc<Slot>, InFlight<'a>),
    Old(Arc<Slot>),
}

/// One start in `Inner::starts`, from its raise to `finish_start`. Dropped before that (an unwind),
/// it fails the start as `keep_start` does; dropped, it lowers the count and wakes `shutdown`.
pub(crate) struct InFlight<'a> {
    inner: &'a Inner,
    /// The start's owner and slot, until `finish_start` has kept or failed it.
    start: Option<(&'a OwnerState, Arc<Slot>)>,
}

impl Drop for InFlight<'_> {
    fn drop(&mut self) {
        if let Some((owner, slot)) = self.start.take() {
            self.inner.fail_start(owner, &slot);
        }
        let mut starts = lock(&self.inner.starts);
        *starts = starts.saturating_sub(1);
        drop(starts);
        self.inner.start_ended.notify_all();
    }
}

/// A host slot, one of the owner's and the machine's map budget, else the limit that refuses.
fn take_slot(reg: &mut Registry, table: &mut OwnerTable, cfg: &Config) -> Result<(), Error> {
    let l = &cfg.limits;
    if table.slots >= l.max_sandboxes_per_owner {
        return Err(Error::LimitReached(Limit::SandboxesPerOwner));
    }
    if reg.slots >= l.max_sandboxes {
        return Err(Error::LimitReached(Limit::Sandboxes));
    }
    maps::take(maps::budget_of(cfg))?;
    reg.slots += 1;
    table.slots += 1;
    Ok(())
}

/// Moves a running slot whose machine has ended to `Ended`: its reason and its machine.
pub(crate) fn end_if_ended(state: &mut SlotState) -> Option<(String, Machine)> {
    let Phase::Running(machine) = &state.phase else {
        return None;
    };
    let reason = end_reason(&machine.wait_timeout(Duration::ZERO)?);
    match std::mem::replace(&mut state.phase, Phase::Ended(reason.clone())) {
        Phase::Running(machine) => Some((reason, machine)),
        _ => None,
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
        let id = NEXT_OWNER.fetch_add(1, Ordering::Relaxed);
        let default_owner = Arc::new(OwnerState::new(id, default));
        let paths = config.save_dir.as_deref().map(Paths::new);
        if let Some(paths) = &paths {
            paths.clear_live();
        }
        let base_paths = config.base_dir.as_deref().map(Paths::new).or(paths.clone());
        let registry = Registry {
            shut: false,
            slots: 0,
            owners: HashMap::from([(id, default_owner.clone())]),
        };
        Inner {
            permits: Permits {
                free: Mutex::new(config.limits.concurrent_starts),
                freed: Condvar::new(),
            },
            paths,
            base_paths,
            config,
            set,
            registry: Mutex::new(registry),
            base: BaseCell::new(),
            building: Mutex::new(None),
            closing: Mutex::new(Vec::new()),
            starts: Mutex::new(0),
            start_ended: Condvar::new(),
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

    /// The base: built on this thread by the first caller, the others wait. `covered`: the
    /// caller's slot reservation covers the base machine, which stops before the slot's starts.
    /// Without `build_base`, a base folder with none is `NoBase`.
    pub(crate) fn base(&self, covered: bool) -> Result<Arc<Snapshot>, Error> {
        if lock(&self.registry).shut {
            return Err(Error::OwnerClosed);
        }
        self.base.get(|| {
            let key = base::base_key(&self.config, &self.set);
            if let Some(paths) = &self.base_paths {
                let file = paths.base(&key);
                // A base state made with a data disk restores only onto a copy of that disk.
                let disk_kept =
                    self.config.data_disk_mib.is_none() || disk::exists(&paths.base_disk(&key));
                if file.is_file() && disk_kept {
                    match store::read_saved(&file) {
                        Ok(snap) => return Ok(Arc::new(snap)),
                        Err(e) => tracing::warn!(
                            "{}: the saved base is unusable: {e}",
                            self.config.log_prefix
                        ),
                    }
                }
            }
            if !self.config.build_base {
                return Err(Error::NoBase(key));
            }
            // Under the registry's lock: `shutdown` stops this machine, or the build sees `shut`.
            let control = {
                let reg = lock(&self.registry);
                if reg.shut {
                    return Err(Error::OwnerClosed);
                }
                let control = Control::new();
                *lock(&self.building) = Some(control.clone());
                control
            };
            self.bases_built.fetch_add(1, Ordering::SeqCst);
            let files = self
                .base_paths
                .as_ref()
                .filter(|_| self.config.data_disk_mib.is_some())
                .map(|paths| (paths.base_disk(&key), paths.base(&key)));
            let disk = files
                .as_ref()
                .map(|(file, snapshot)| BaseDisk { file, snapshot });
            let made = base::build(&self.config, &self.set, control, covered, disk);
            *lock(&self.building) = None;
            let made = made?;
            if let Some(paths) = &self.base_paths
                && let Err(e) = store::write_base(paths, &key, &self.config, &self.set, &made)
            {
                // A shared folder is the base's purpose: one only in memory helps no other process.
                if self.config.base_dir.is_some() {
                    return Err(Error::Other(format!(
                        "the base was not saved in base_dir: {e}"
                    )));
                }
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
        let id = NEXT_OWNER.fetch_add(1, Ordering::Relaxed);
        let owner = Arc::new(OwnerState::new(id, spec));
        reg.owners.insert(id, owner.clone());
        Ok(owner)
    }

    /// Gives back a slot of `owner`, its host slot and its machine's map budget.
    pub(crate) fn release(&self, owner: &OwnerState) {
        let mut reg = lock(&self.registry);
        let mut table = lock(&owner.table);
        reg.slots = reg.slots.saturating_sub(1);
        table.slots = table.slots.saturating_sub(1);
        maps::give_back(maps::budget_of(&self.config));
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
                        let (slot, inflight) = self.add_slot(&mut reg, &mut table, owner, name)?;
                        Found::New(slot, inflight)
                    }
                }
            };
            let slot = match found {
                Found::New(slot, inflight) => return self.start(owner, &slot, false, inflight),
                Found::Old(slot) => slot,
            };
            let mut state = slot.ready();
            if let Some((reason, machine)) = end_if_ended(&mut state) {
                drop(state);
                // The name is free now: the next pass starts it again (§6.6).
                self.record_end(owner, &slot, &reason, machine);
                continue;
            }
            if matches!(state.phase, Phase::Suspended) {
                drop(state);
                match self.wake(owner, &slot)? {
                    Some(opened) => return Ok(opened),
                    None => continue,
                }
            }
            match &state.phase {
                Phase::Running(_) => {
                    slot.touch();
                    return Ok(Opened::Running);
                }
                // Ended (its end is being recorded) or closed while this call waited: the name
                // is free again.
                Phase::Ended(_) | Phase::Closed | Phase::Starting | Phase::Suspended => continue,
            }
        }
    }

    /// Takes the slots of a new sandbox `name` and puts it in the owner's table, `Starting`.
    pub(crate) fn add_slot<'a>(
        &'a self,
        reg: &mut Registry,
        table: &mut OwnerTable,
        owner: &'a OwnerState,
        name: &str,
    ) -> Result<(Arc<Slot>, InFlight<'a>), Error> {
        take_slot(reg, table, &self.config)?;
        let slot = Slot::new(&owner.key, name, &self.config.log_prefix);
        table.live.insert(name.to_string(), slot.clone());
        table.ended.remove(name);
        let inflight = self.in_flight(owner, &slot);
        Ok((slot, inflight))
    }

    /// Counts the start of `slot` until the returned guard drops. It is made last under the locks
    /// its drop takes, and it is never dropped while they are held.
    fn in_flight<'a>(&'a self, owner: &'a OwnerState, slot: &Arc<Slot>) -> InFlight<'a> {
        *lock(&self.starts) += 1;
        InFlight {
            inner: self,
            start: Some((owner, slot.clone())),
        }
    }

    /// Restores the suspended `slot` from its saved file, taking its slots; None when it is no
    /// longer suspended (another call woke it) or an op (a close) holds it: look it up again.
    fn wake(&self, owner: &OwnerState, slot: &Arc<Slot>) -> Result<Option<Opened>, Error> {
        let inflight = {
            let mut reg = lock(&self.registry);
            let mut table = lock(&owner.table);
            if reg.shut || table.closed {
                return Err(Error::OwnerClosed);
            }
            let mut state = slot.lock();
            let suspended = matches!(state.phase, Phase::Suspended);
            if !suspended || state.op.is_some() || !table.holds(slot) {
                return Ok(None);
            }
            take_slot(&mut reg, &mut table, &self.config)?;
            state.phase = Phase::Starting;
            self.in_flight(owner, slot)
        };
        self.start(owner, slot, true, inflight).map(Some)
    }

    /// Starts `slot` (in its owner's table, its slots taken) from its saved state, else from the
    /// base unless `restore`.
    fn start(
        &self,
        owner: &OwnerState,
        slot: &Arc<Slot>,
        restore: bool,
        inflight: InFlight<'_>,
    ) -> Result<Opened, Error> {
        let started = self.start_machine(owner, slot, restore);
        self.finish_start(owner, slot, started, inflight)
    }

    /// Makes `slot` `Running` with its started machine, unless the owner closed meanwhile; a
    /// failed start frees the name and gives its slots back. The start has ended then.
    pub(crate) fn finish_start(
        &self,
        owner: &OwnerState,
        slot: &Arc<Slot>,
        started: Result<(Machine, Opened), Error>,
        mut inflight: InFlight<'_>,
    ) -> Result<Opened, Error> {
        let finished = self.keep_start(owner, slot, started);
        // Kept or failed: its drop only lowers the count.
        inflight.start = None;
        drop(inflight);
        finished
    }

    fn keep_start(
        &self,
        owner: &OwnerState,
        slot: &Arc<Slot>,
        started: Result<(Machine, Opened), Error>,
    ) -> Result<Opened, Error> {
        match started {
            Ok((machine, opened)) => {
                {
                    let table = lock(&owner.table);
                    if !table.closed && table.holds(slot) {
                        slot.lock().phase = Phase::Running(machine);
                        slot.touch();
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
                self.fail_start(owner, slot);
                Err(Error::OwnerClosed)
            }
            Err(e) => {
                self.fail_start(owner, slot);
                Err(e)
            }
        }
    }

    /// Fails a start: out of the owner's table, `Closed`, its slots back. Once only: a slot no
    /// longer `Starting` was kept or failed already.
    fn fail_start(&self, owner: &OwnerState, slot: &Arc<Slot>) {
        {
            let mut table = lock(&owner.table);
            let mut state = slot.lock();
            if !matches!(state.phase, Phase::Starting) {
                return;
            }
            state.phase = Phase::Closed;
            drop(state);
            if table.holds(slot) {
                table.live.remove(slot.name());
            }
        }
        slot.notify();
        self.release(owner);
        // After the slots: a removal can log, and the subscriber is embedder code.
        self.drop_disk(slot);
    }

    /// Removes the live data disk `slot` recorded, after its machine has ended; none is fine.
    fn drop_disk(&self, slot: &Slot) {
        if let Some(file) = slot.take_disk() {
            disk::remove(&file);
        }
    }

    /// The machine of `slot`: from its saved state if it has one, else from the base unless
    /// `restore` (a suspended sandbox's file must be there).
    fn start_machine(
        &self,
        owner: &OwnerState,
        slot: &Slot,
        restore: bool,
    ) -> Result<(Machine, Opened), Error> {
        let saved = self
            .paths
            .as_ref()
            .map(|p| p.snapshot(&owner.okey, slot.name()))
            .filter(|file| file.is_file());
        let source = match saved {
            Some(file) => {
                if let Some(parent) = store::forked_from(&file) {
                    slot.set_forked_from(&parent);
                }
                Source::Saved(file)
            }
            None if restore => {
                return Err(Error::RestoreFailed("the saved state is missing".into()));
            }
            None => Source::Base(self.base(true)?),
        };
        let _permit = self.permits.acquire();
        // The disk it copies: the base's, or the saved disk the saved state records for its
        // snapshot (a save records it before the snapshot's rename).
        let (snap, opened, from) = match source {
            Source::Saved(file) => {
                let snap = store::read_saved(&file)?;
                let from = match self.disk_paths() {
                    Some(paths) => Some(store::saved_disk(paths, &owner.okey, slot.name(), &snap)?),
                    None => None,
                };
                (Arc::new(snap), Opened::Restored, from)
            }
            Source::Base(base) => {
                let key = base::base_key(&self.config, &self.set);
                let from = (self.base_paths.as_ref())
                    .filter(|_| self.disk_paths().is_some())
                    .map(|paths| paths.base_disk(&key));
                (base, Opened::Fresh, from)
            }
        };
        let restored = opened == Opened::Restored;
        let data = match (self.disk_paths(), &from) {
            (Some(paths), Some(from)) => Some(self.new_disk(paths, owner, slot, from, restored)?),
            _ => None,
        };
        #[cfg(test)]
        crate::testing::BEFORE_BOOT.pass();
        #[cfg(test)]
        if crate::testing::PANIC_BEFORE_BOOT.swap(false, Ordering::SeqCst) {
            panic!("a start that panics");
        }
        let machine = self.boot(owner, slot, snap, data).map_err(|e| {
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

    /// The data disk of a start: a copy of `from`, the base's disk for a new sandbox or the
    /// saved disk for a `restored` one (the saved disk is never written), at a path no other start
    /// has had.
    fn new_disk(
        &self,
        paths: &Paths,
        owner: &OwnerState,
        slot: &Slot,
        from: &Path,
        restored: bool,
    ) -> Result<DataArg, Error> {
        let fail = |e: std::io::Error| match restored {
            true => Error::RestoreFailed(format!("the saved disk was not copied: {e}")),
            false => Error::Other(format!("the data disk was not made: {e}")),
        };
        // A slot that starts again (a wake) has no machine on its earlier disk.
        self.drop_disk(slot);
        let file = paths
            .new_live_disk(&owner.okey, slot.name())
            .and_then(|file| disk::clone(from, &file).map(|()| file))
            .map_err(fail)?;
        slot.set_disk(&file);
        Ok(DataArg {
            file,
            template: None,
        })
    }

    /// The save folder's paths when sandboxes have a data disk, which needs a `save_dir`.
    pub(crate) fn disk_paths(&self) -> Option<&Paths> {
        self.paths
            .as_ref()
            .filter(|_| self.config.data_disk_mib.is_some())
    }

    /// A machine for `slot` that starts from `snap`; the caller holds a start permit.
    pub(crate) fn boot(
        &self,
        owner: &OwnerState,
        slot: &Slot,
        snap: Arc<Snapshot>,
        data: Option<DataArg>,
    ) -> Result<Machine, MachineExit> {
        let net = egress::net(&self.config, &owner.key, slot.name());
        let (out, log) = slot.writers();
        let opts = options(&self.config, &self.set, net, Some(snap), data);
        Machine::start(opts, Control::new(), out, log).map_err(|e| e.exit)
    }

    pub(crate) fn find(&self, owner: &OwnerState, name: &str) -> Result<Arc<Slot>, Error> {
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

    /// The sandbox and its machine, once no start and no op holds it; a suspended one is
    /// restored first. The call is a use.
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
            if matches!(state.phase, Phase::Suspended) {
                drop(state);
                self.wake(owner, &slot)?;
                continue;
            }
            match &state.phase {
                Phase::Running(machine) => {
                    // Under the slot's lock, so the idle sweep sees this use before it claims.
                    slot.touch();
                    let machine = machine.clone();
                    drop(state);
                    return Ok((slot, machine));
                }
                Phase::Ended(reason) => return Err(Error::SandboxEnded(reason.clone())),
                // Closed while this call waited: look the name up again.
                Phase::Closed | Phase::Starting | Phase::Suspended => continue,
            }
        }
    }

    /// A new command in `slot`'s table; while an op holds it, once the op ends, in the sandbox its
    /// name then finds (a suspended one restored).
    pub(crate) fn admit(
        &self,
        owner: &OwnerState,
        slot: &Arc<Slot>,
        max: usize,
    ) -> Result<Arc<Job>, Error> {
        let mut slot = slot.clone();
        loop {
            if let Some(job) = slot.admit(max)? {
                return Ok(job);
            }
            slot = self.running(owner, slot.name())?.0;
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

    /// Moves `slot` to `Ended` if its machine has ended, after an op that saw the end.
    pub(crate) fn settle(&self, owner: &OwnerState, slot: &Arc<Slot>) {
        let ended = end_if_ended(&mut slot.lock());
        if let Some((reason, machine)) = ended {
            self.record_end(owner, slot, &reason, machine);
        }
    }

    /// After `end_if_ended`, with no slot lock held: the name to the ended table, the slots back.
    pub(crate) fn record_end(
        &self,
        owner: &OwnerState,
        slot: &Arc<Slot>,
        reason: &str,
        machine: Machine,
    ) {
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
        drop(machine);
        self.live.fetch_sub(1, Ordering::SeqCst);
        self.release(owner);
        // After the slots, as the line below: a removal can log.
        self.drop_disk(slot);
        // Last: the subscriber is embedder code, and a panic in it must not keep the slots.
        tracing::info!(
            owner = %owner.key,
            sandbox = slot.name(),
            "{}: {} ended: {reason}; the console's end: {}",
            self.config.log_prefix,
            slot.name(),
            slot.console_end()
        );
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
                Phase::Suspended => Ok(State::Suspended),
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

    /// The owner's sandboxes by name: running, suspended and ended ones, and saved states; it
    /// waits for no op.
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
                    Phase::Suspended => Some(StateView::Suspended),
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

    /// Removes the saved state of `name`; a suspended sandbox is closed first, as it has no
    /// other state.
    pub(crate) fn delete_saved(&self, owner: &OwnerState, name: &str) -> Result<(), Error> {
        check_name(name)?;
        let live = {
            let table = lock(&owner.table);
            if table.closed {
                return Err(Error::OwnerClosed);
            }
            table.live.get(name).cloned()
        };
        let paths = self.save_paths()?;
        if let Some(slot) = live {
            let _ = self.close_slot(
                owner,
                &slot,
                "its saved state was deleted",
                Closing::Suspended,
            );
        }
        store::delete_saved(paths, &owner.okey, name)
    }

    pub(crate) fn save_paths(&self) -> Result<&Paths, Error> {
        self.paths
            .as_ref()
            .ok_or_else(|| Error::NotSupported("save-dir is not set".into()))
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
        self.close_slot(owner, &slot, "closed", Closing::Any)
    }

    /// Op `Close`: waits for a start (unless `NotStarting`) or an op, frees the name, then stops
    /// the machine.
    fn close_slot(
        &self,
        owner: &OwnerState,
        slot: &Arc<Slot>,
        why: &str,
        how: Closing,
    ) -> Result<(), Error> {
        {
            let mut state = match how {
                Closing::NotStarting => slot.after_op(),
                Closing::Any | Closing::Suspended => slot.ready(),
            };
            match (how, &state.phase) {
                (Closing::Suspended, Phase::Suspended) => {}
                (Closing::Suspended, _) => return Ok(()),
                // Its start finds the owner closed and stops what it started.
                (Closing::NotStarting, Phase::Starting) => return Ok(()),
                _ => {}
            }
            match state.phase {
                Phase::Closed => return Err(Error::NoSuchSandbox),
                Phase::Ended(_) => {
                    drop(state);
                    lock(&owner.table).ended.remove(slot.name());
                    return Ok(());
                }
                Phase::Starting | Phase::Running(_) | Phase::Suspended => {}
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
        // Its machine has ended (a suspended sandbox has none).
        self.drop_disk(slot);
        Ok(())
    }

    /// Marks the owner closed and takes its live sandboxes out of its table.
    fn drain(owner: &OwnerState) -> Vec<Arc<Slot>> {
        let mut table = lock(&owner.table);
        table.closed = true;
        table.ended = EndedTable::default();
        table.live.drain().map(|(_, slot)| slot).collect()
    }

    /// Closes the owner's sandboxes without saving; later calls answer `OwnerClosed`. A sandbox
    /// still starting (a base build) is not waited for: its start stops it.
    pub(crate) fn close_owner(&self, owner: &Arc<OwnerState>) {
        let slots = Self::drain(owner);
        #[cfg(test)]
        crate::testing::DRAINED.pass();
        lock(&self.registry).owners.remove(&owner.id);
        let all = slots.into_iter().map(|s| (owner.clone(), s)).collect();
        self.close_all(all, "the owner is closed", Closing::NotStarting);
    }

    /// Closes every owner's sandboxes without saving, stops a base build and the keeper; returns
    /// once the machines have ended, a dropped owner's too, and every start has ended.
    pub(crate) fn shutdown(&self) {
        let (owners, building) = {
            let mut reg = lock(&self.registry);
            reg.shut = true;
            let owners: Vec<Arc<OwnerState>> = reg.owners.drain().map(|(_, o)| o).collect();
            (owners, lock(&self.building).clone())
        };
        // The build fails at once, and so does every start that waits for it.
        if let Some(control) = building {
            control.stop(MachineExit {
                code: 0,
                reason: "shut down".into(),
            });
        }
        let all = owners
            .iter()
            .flat_map(|o| Self::drain(o).into_iter().map(|s| (o.clone(), s)))
            .collect();
        self.close_all(all, "shut down", Closing::Any);
        self.keeper.stop();
        let closing = std::mem::take(&mut *lock(&self.closing));
        for handle in closing {
            if handle.thread().id() != thread::current().id() {
                let _ = handle.join();
            }
        }
        let mut starts = lock(&self.starts);
        while *starts > 0 {
            starts = self
                .start_ended
                .wait(starts)
                .unwrap_or_else(PoisonError::into_inner);
        }
        drop(starts);
        self.base.wait_built();
    }

    /// Closes the sandboxes in parallel, each on a scoped thread, and waits for them all.
    fn close_all(&self, slots: Vec<(Arc<OwnerState>, Arc<Slot>)>, why: &str, how: Closing) {
        thread::scope(|scope| {
            for (owner, slot) in &slots {
                let close = || {
                    let _ = self.close_slot(owner, slot, why, how);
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

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::atomic::Ordering;
    use std::sync::{Arc, mpsc};
    use std::thread;
    use std::time::{Duration, Instant};

    use super::{InFlight, Inner, OwnerState};
    use crate::maps;
    use crate::slot::{Op, Phase, Slot, lock};
    use crate::testing::{self, BEFORE_BOOT, DRAINED};
    use crate::{Error, Idle, IdleAction, Opened, OwnerSpec, Sandboxes, StateView};

    fn spec(key: &str) -> OwnerSpec {
        OwnerSpec {
            save_key: key.into(),
            labels: Vec::new(),
        }
    }

    /// The host's slots, the owner's, and the map budget the process has reserved.
    fn taken(inner: &Inner, owner: &OwnerState) -> (usize, usize, u64) {
        let slots = lock(&inner.registry).slots;
        (slots, lock(&owner.table).slots, maps::reserved())
    }

    /// A new sandbox `name` of `owner`, `Starting` with its slots taken.
    fn claim<'a>(inner: &'a Inner, owner: &'a OwnerState, name: &str) -> (Arc<Slot>, InFlight<'a>) {
        let mut reg = lock(&inner.registry);
        let mut table = lock(&owner.table);
        inner.add_slot(&mut reg, &mut table, owner, name).unwrap()
    }

    /// `Owner::close` leaves a start to end by itself; `shutdown` still waits for it.
    #[test]
    fn shutdown_waits_for_a_start_its_closed_owner_left() {
        let Some(cfg) = testing::config() else { return };
        let _serial = testing::serial();
        let sbs = Sandboxes::new(cfg).unwrap();
        sbs.prepare().unwrap();
        let x = sbs.owner(spec("x")).unwrap();
        thread::scope(|s| {
            let boot = BEFORE_BOOT.arm();
            let opening = s.spawn(|| x.open("a").map(drop));
            assert!(boot.reached(Duration::from_secs(60)), "no start");
            x.close();
            let shutting = s.spawn(|| sbs.shutdown());
            thread::sleep(Duration::from_millis(200));
            let early = shutting.is_finished();
            boot.release();
            shutting.join().unwrap();
            assert_eq!(opening.join().unwrap(), Err(Error::OwnerClosed));
            assert!(!early, "shutdown returned while a start ran");
        });
        assert_eq!(sbs.stats().live, 0);
    }

    /// A start that panics between its raise and finish_start still lets shutdown end.
    #[test]
    fn shutdown_ends_after_a_start_that_panicked() {
        let Some(cfg) = testing::config() else { return };
        let _serial = testing::serial();
        let sbs = Sandboxes::new(cfg).unwrap();
        sbs.prepare().unwrap();
        let x = sbs.owner(spec("x")).unwrap();
        testing::PANIC_BEFORE_BOOT.store(true, Ordering::SeqCst);
        let opened = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| x.open("a")));
        testing::PANIC_BEFORE_BOOT.store(false, Ordering::SeqCst);
        assert!(opened.is_err(), "the start did not panic");
        // Its unwind failed the start and lowered the count: nothing holds shutdown.
        x.close();
        let (tx, rx) = std::sync::mpsc::channel();
        thread::spawn(move || {
            sbs.shutdown();
            let _ = tx.send(());
        });
        assert!(
            rx.recv_timeout(Duration::from_secs(10)).is_ok(),
            "shutdown did not return within 10 s"
        );
    }

    /// A start that panics fails as it unwinds: its name opens again, its slots come back, and
    /// `shutdown` ends while its owner is still open.
    #[test]
    fn a_start_that_panicked_frees_its_name_and_slots() {
        let Some(cfg) = testing::config() else { return };
        let _serial = testing::serial();
        let sbs = Sandboxes::new(cfg).unwrap();
        sbs.prepare().unwrap();
        let x = sbs.owner(spec("x")).unwrap();
        let before = taken(&sbs.inner, &x.state);
        testing::PANIC_BEFORE_BOOT.store(true, Ordering::SeqCst);
        let opened = catch_unwind(AssertUnwindSafe(|| x.open("a")));
        testing::PANIC_BEFORE_BOOT.store(false, Ordering::SeqCst);
        assert!(opened.is_err(), "the start did not panic");
        let after_panic = taken(&sbs.inner, &x.state);

        let (tx, rx) = mpsc::channel();
        let opening = x.clone();
        thread::spawn(move || {
            let _ = tx.send(opening.open("a").map(|a| a.opened()));
        });
        assert_eq!(
            rx.recv_timeout(Duration::from_secs(10)),
            Ok(Ok(Some(Opened::Fresh))),
            "the name did not open again within 10 s"
        );
        assert_eq!(sbs.stats().live, 1);
        assert_eq!(after_panic, before, "the panicked start kept its slots");
        let one = maps::budget_of(&sbs.inner.config);
        assert_eq!(
            taken(&sbs.inner, &x.state),
            (before.0 + 1, before.1 + 1, before.2 + one),
            "the open now holds more than its own slots"
        );

        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            sbs.shutdown();
            let _ = tx.send(());
        });
        assert!(
            rx.recv_timeout(Duration::from_secs(10)).is_ok(),
            "shutdown did not return within 10 s with the owner open"
        );
        drop(x);
    }

    /// A wake that panics in its restore frees the name and the slots; the saved state stays, so
    /// the next open restores it, and `shutdown` ends while the owner is still open.
    #[test]
    fn a_wake_that_panicked_frees_its_name_and_slots() {
        let Some(mut cfg) = testing::config() else {
            return;
        };
        let _serial = testing::serial();
        let dir = std::env::temp_dir().join(format!("wks-wake-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        cfg.save_dir = Some(dir.clone());
        cfg.idle = Idle {
            timeout: Some(Duration::from_secs(2)),
            action: IdleAction::Suspend,
        };
        let sbs = Sandboxes::new(cfg).unwrap();
        let x = sbs.owner(spec("x")).unwrap();
        let before = taken(&sbs.inner, &x.state);
        x.open("a").unwrap();
        let listed = || {
            let infos = x.list().unwrap();
            infos.into_iter().find(|i| i.name == "a").map(|i| i.state)
        };
        // Suspended, and the suspend has given its slots back.
        let suspended =
            || listed() == Some(StateView::Suspended) && taken(&sbs.inner, &x.state) == before;
        let end = Instant::now() + Duration::from_secs(60);
        while !suspended() && Instant::now() < end {
            thread::sleep(Duration::from_millis(20));
        }
        assert!(suspended(), "a not suspended within 60 s");

        testing::PANIC_BEFORE_BOOT.store(true, Ordering::SeqCst);
        let woken = catch_unwind(AssertUnwindSafe(|| x.open("a")));
        testing::PANIC_BEFORE_BOOT.store(false, Ordering::SeqCst);
        assert!(woken.is_err(), "the wake did not panic");
        assert_eq!(
            taken(&sbs.inner, &x.state),
            before,
            "the panicked wake kept its slots"
        );
        assert_eq!(listed(), Some(StateView::SavedOnly));

        let (tx, rx) = mpsc::channel();
        let opening = x.clone();
        thread::spawn(move || {
            let _ = tx.send(opening.open("a").map(|a| a.opened()));
        });
        assert_eq!(
            rx.recv_timeout(Duration::from_secs(10)),
            Ok(Ok(Some(Opened::Restored))),
            "the name did not open again within 10 s"
        );
        let (tx, rx) = mpsc::channel();
        thread::spawn(move || {
            sbs.shutdown();
            let _ = tx.send(());
        });
        assert!(
            rx.recv_timeout(Duration::from_secs(10)).is_ok(),
            "shutdown did not return within 10 s with the owner open"
        );
        drop(x);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A start that `keep_start` failed and that then unwinds gives its slots back once.
    #[test]
    fn a_failed_start_that_unwinds_gives_its_slots_back_once() {
        let _serial = testing::serial();
        let dir = std::env::temp_dir().join(format!("wks-once-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let inner = testing::stand_in(&dir, |_| {});
        let owner = inner.add_owner(spec("z")).unwrap();
        let before = taken(&inner, &owner);
        // A second start holds its slots, so a second give-back shows below them.
        let (b, b_start) = claim(&inner, &owner, "b");
        let held = taken(&inner, &owner);
        let (a, a_start) = claim(&inner, &owner, "a");
        let failed = inner.keep_start(&owner, &a, Err(Error::Other("failed".into())));
        assert_eq!(failed, Err(Error::Other("failed".into())));
        let unwound = catch_unwind(AssertUnwindSafe(move || {
            let _start = a_start;
            panic!("a start that panics after its cleanup");
        }));
        assert!(unwound.is_err(), "no panic");
        assert_eq!(taken(&inner, &owner), held, "the slots came back twice");
        let failed = inner.finish_start(&owner, &b, Err(Error::Other("b".into())), b_start);
        assert!(failed.is_err());
        assert_eq!(taken(&inner, &owner), before);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A start that panics after `shutdown` took its owner's sandboxes out still fails: `shutdown`
    /// ends, and the slots come back.
    #[test]
    fn shutdown_ends_when_a_start_it_waits_for_panics() {
        let _serial = testing::serial();
        let dir = std::env::temp_dir().join(format!("wks-unwound-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let inner = Arc::new(testing::stand_in(&dir, |_| {}));
        let owner = inner.add_owner(spec("z")).unwrap();
        let before = taken(&inner, &owner);
        let (_a, a_start) = claim(&inner, &owner, "a");
        let (tx, rx) = mpsc::channel();
        let shutting = inner.clone();
        thread::spawn(move || {
            shutting.shutdown();
            let _ = tx.send(());
        });
        let end = Instant::now() + Duration::from_secs(10);
        while !lock(&owner.table).closed && Instant::now() < end {
            thread::sleep(Duration::from_millis(10));
        }
        assert!(lock(&owner.table).closed, "shutdown did not take the owner");
        let unwound = catch_unwind(AssertUnwindSafe(move || {
            let _start = a_start;
            panic!("a start that panics while shutdown waits for it");
        }));
        assert!(unwound.is_err(), "no panic");
        assert!(
            rx.recv_timeout(Duration::from_secs(10)).is_ok(),
            "shutdown did not return within 10 s"
        );
        assert_eq!(taken(&inner, &owner), before, "the start kept its slots");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A wake yields to a close that holds the suspended sandbox: it starts nothing and takes no
    /// slots, so the close's overwrite of the phase cannot strand a start's slots.
    #[test]
    fn a_wake_yields_to_a_close_in_progress() {
        let _serial = testing::serial();
        let dir = std::env::temp_dir().join(format!("wks-yield-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let inner = testing::stand_in(&dir, |_| {});
        let owner = inner.add_owner(spec("z")).unwrap();
        let before = taken(&inner, &owner);
        // Suspended, as a suspend leaves it: in the table, its slots given back.
        let (a, a_start) = claim(&inner, &owner, "a");
        a.lock().phase = Phase::Suspended;
        drop(a_start);
        inner.release(&owner);
        assert_eq!(taken(&inner, &owner), before);
        // A close has claimed it and not yet taken it out of the table.
        a.lock().op = Some(Op::Close);
        assert_eq!(inner.wake(&owner, &a), Ok(None));
        assert_eq!(taken(&inner, &owner), before, "the wake took the slots");
        assert!(matches!(a.lock().phase, Phase::Suspended));
        assert!(lock(&owner.table).holds(&a));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The keeper closes a dropped owner on a thread of its own; `shutdown` waits for that close.
    #[test]
    fn shutdown_waits_for_a_dropped_owners_close() {
        let _serial = testing::serial();
        let dir = std::env::temp_dir().join(format!("wks-drained-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let inner = Arc::new(testing::stand_in(&dir, |_| {}));
        let keeper = inner.keeper.start(Arc::downgrade(&inner), None, "t".into());
        keeper.unwrap();
        let sbs = Sandboxes { inner };
        let drained = DRAINED.arm();
        drop(sbs.owner(spec("y")).unwrap());
        assert!(drained.reached(Duration::from_secs(5)), "no close");
        thread::scope(|s| {
            let shutting = s.spawn(|| sbs.shutdown());
            thread::sleep(Duration::from_millis(200));
            let early = shutting.is_finished();
            drained.release();
            shutting.join().unwrap();
            assert!(
                !early,
                "shutdown returned while a dropped owner's close ran"
            );
        });
        let _ = std::fs::remove_dir_all(&dir);
    }
}
