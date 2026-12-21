// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The ops that write a running sandbox's state to disk: `Save`, and the idle `Suspend` the
//! keeper claims (§6.6, §6.10). Each holds the slot's op while it runs. `begin_op`,
//! `snapshot_now` and `snapshot_copying` serve the fork too.

use std::collections::HashSet;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel::{
    DataArg, DiskState, Exit as MachineExit, HoldDecision, Machine, Snapshot, SnapshotError,
    SnapshotOptions,
};

use crate::command::{MACHINE_END_WAIT, end_reason};
use crate::config::IdleAction;
use crate::disk;
use crate::error::{Error, Limit};
use crate::registry::{Inner, OwnerState, end_if_ended};
use crate::slot::{Op, Phase, Slot, lock};
use crate::store::{self, NewDisk, Paths};

/// What `begin_op` found.
pub(crate) enum Held {
    /// Running, with the op taken.
    Running(Arc<Slot>, Machine),
    /// Suspended: its saved file is its state; no op is taken.
    Suspended,
}

/// How an idle suspend ended.
enum Idled {
    Suspended,
    /// The machine stopped, or had ended by itself: the reason.
    Ended(String),
    /// It runs on; with a machine started again from the snapshot after a failed write.
    Runs(Option<Machine>),
}

/// A name in its owner's `saving` set until this drops.
struct Saving<'a> {
    owner: &'a OwnerState,
    name: String,
}

impl Drop for Saving<'_> {
    fn drop(&mut self) {
        let mut table = lock(&self.owner.table);
        table.saving.remove(&self.name);
        table.saves_ended = table.saves_ended.wrapping_add(1);
    }
}

/// Clears the slot's op when the call ends, also by a panic.
pub(crate) struct OpGuard<'a>(pub(crate) &'a Slot);

impl Drop for OpGuard<'_> {
    fn drop(&mut self) {
        self.0.lock().op = None;
        self.0.notify();
    }
}

/// How long a snapshot refused as `Busy` (work in flight) is tried again, and the first and the
/// longest wait between tries: a loaded channel thread can hold packets for more than 150 ms.
const SNAPSHOT_BUSY_FOR: Duration = Duration::from_secs(2);
const SNAPSHOT_RETRY_FIRST: Duration = Duration::from_millis(10);
const SNAPSHOT_RETRY_MAX: Duration = Duration::from_millis(200);

/// The reason an idle stop gives, and the next call's `SandboxEnded`.
const IDLE: &str = "idle";

/// A snapshot of the running machine; `stop` ends it there, `drop_caches` syncs and drops the
/// guest's caches first. `what` names the op in an error. Blocks.
pub(crate) fn snapshot_now(
    machine: &Machine,
    stop: bool,
    drop_caches: bool,
    what: &str,
) -> Result<Arc<Snapshot>, Error> {
    let opts = || SnapshotOptions {
        stop,
        drop_caches: Some(drop_caches),
        ..SnapshotOptions::default()
    };
    take(machine, opts, what)
}

/// A snapshot after which the machine runs on, with the data disk `from` copied to `to` at its
/// point: in the hold, on the commit thread, while CPU 0 waits after the disks were sealed. Only
/// there does the copy match the snapshot. The hold takes no lock and cannot panic (a panic there
/// stops the machine); its result is read once the snapshot returns. A failed copy fails the
/// call and leaves nothing at `to`. Also how long CPU 0 waited for the copy. Blocks.
pub(crate) fn snapshot_copying(
    machine: &Machine,
    drop_caches: bool,
    from: &Path,
    to: &Path,
    what: &str,
) -> Result<(Arc<Snapshot>, Duration), Error> {
    let (told, heard) = mpsc::channel::<(io::Result<()>, Duration)>();
    let opts = || {
        let (from, to, told) = (from.to_path_buf(), to.to_path_buf(), told.clone());
        SnapshotOptions {
            stop: false,
            drop_caches: Some(drop_caches),
            // A hold needs a commit; this one stores nothing.
            commit: Some(Box::new(|_, _| Ok(()))),
            hold: Some(Box::new(move |_, _| {
                let began = Instant::now();
                let copied = disk::clone(&from, &to);
                let _ = told.send((copied, began.elapsed()));
                HoldDecision::Continue
            })),
            ..SnapshotOptions::default()
        }
    };
    let taken = take(machine, opts, what);
    let why = match (taken, heard.try_recv()) {
        (Ok(snap), Ok((Ok(()), took))) => return Ok((snap, took)),
        (Ok(_), Ok((Err(e), _))) => e.to_string(),
        // Asked to stop at the point, the machine ran no hold.
        (Ok(_), Err(_)) => match machine.wait_timeout(MACHINE_END_WAIT) {
            Some(exit) => {
                disk::remove(to);
                return Err(Error::SandboxEnded(end_reason(&exit)));
            }
            None => "the hold did not run".into(),
        },
        (Err(e), _) => {
            disk::remove(to);
            return Err(e);
        }
    };
    disk::remove(to);
    Err(Error::Other(format!(
        "the {what} failed: the data disk was not copied: {why}"
    )))
}

/// The snapshot with the options `opts` makes for each try; `what` names the op in an error.
fn take(
    machine: &Machine,
    mut opts: impl FnMut() -> SnapshotOptions,
    what: &str,
) -> Result<Arc<Snapshot>, Error> {
    let e = match while_busy(|| machine.snapshot(opts())) {
        Ok(snap) => return Ok(snap),
        Err(e) => e,
    };
    // An ended kernel's exit is told once its CPUs have ended.
    let wait = match e {
        SnapshotError::Ended(_) => MACHINE_END_WAIT,
        _ => Duration::ZERO,
    };
    if let Some(exit) = machine.wait_timeout(wait) {
        return Err(Error::SandboxEnded(end_reason(&exit)));
    }
    Err(Error::Other(format!("the {what} failed: {e}")))
}

/// `take` again while it answers `Busy` (work in flight), for up to `SNAPSHOT_BUSY_FOR`.
fn while_busy<T>(mut take: impl FnMut() -> Result<T, SnapshotError>) -> Result<T, SnapshotError> {
    let until = Instant::now() + SNAPSHOT_BUSY_FOR;
    let mut wait = SNAPSHOT_RETRY_FIRST;
    loop {
        match take() {
            Err(SnapshotError::Busy(_)) if Instant::now() + wait <= until => {
                thread::sleep(wait);
                wait = (wait * 2).min(SNAPSHOT_RETRY_MAX);
            }
            done => return done,
        }
    }
}

impl Inner {
    /// Takes `op` on the running sandbox `name` once no start and no op holds it; `Busy` while a
    /// command runs (a saved state never holds a half-run command). A suspended one takes no op.
    pub(crate) fn begin_op(&self, owner: &OwnerState, name: &str, op: Op) -> Result<Held, Error> {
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
                    slot.touch();
                    state.op = Some(op);
                    drop(state);
                    return Ok(Held::Running(slot, machine));
                }
                Phase::Suspended => return Ok(Held::Suspended),
                Phase::Ended(reason) => return Err(Error::SandboxEnded(reason.clone())),
                Phase::Closed | Phase::Starting => continue,
            }
        }
    }

    /// Saves the sandbox `name` now (op `Save`); the machine runs on; the size on disk.
    pub(crate) fn save(&self, owner: &OwnerState, name: &str) -> Result<u64, Error> {
        let paths = self.save_paths()?;
        let (slot, machine) = match self.begin_op(owner, name, Op::Save)? {
            Held::Running(slot, machine) => (slot, machine),
            // Its saved file is its state.
            Held::Suspended => {
                return store::saved_bytes(paths, &owner.okey, name)
                    .ok_or_else(|| Error::Other("the suspended state is missing".into()));
            }
        };
        let done = {
            let _op = OpGuard(&slot);
            self.write_state(paths, owner, &slot, &machine)
        };
        if let Err(Error::SandboxEnded(_)) = &done {
            self.settle(owner, &slot);
        }
        done
    }

    /// The limit check, then the snapshot and the files, under a start permit. A data disk is
    /// copied at the snapshot's point to a new saved disk, which the files then commit; a failure
    /// before the commit removes that copy, so the previous saved state stays whole.
    fn write_state(
        &self,
        paths: &Paths,
        owner: &OwnerState,
        slot: &Slot,
        machine: &Machine,
    ) -> Result<u64, Error> {
        let _saving = self.reserve_saved(paths, owner, slot.name())?;
        let _permit = self.permits.acquire();
        let Some(live) = self.live_disk(slot)? else {
            let snap = snapshot_now(machine, false, true, "save")?;
            return self.write_saved(paths, owner, slot, &snap, None);
        };
        let saved = paths.new_saved_disk(&owner.okey, slot.name());
        std::fs::create_dir_all(paths.owner_dir(&owner.okey))
            .map_err(|e| Error::Other(format!("the save failed: {e}")))?;
        let (snap, _) = snapshot_copying(machine, true, &live, &saved, "save")?;
        let undo = || disk::remove(&saved);
        let state = recorded_state(&snap, &live).inspect_err(|_| undo())?;
        let new = NewDisk {
            file: &saved,
            state,
            undo: &undo,
        };
        self.write_saved(paths, owner, slot, &snap, Some(new))
    }

    /// The snapshot file of the sandbox and its sidecar, with the new saved disk; the size on disk.
    /// The store undoes the new disk only when nothing was committed.
    fn write_saved(
        &self,
        paths: &Paths,
        owner: &OwnerState,
        slot: &Slot,
        snap: &Snapshot,
        disk: Option<NewDisk<'_>>,
    ) -> Result<u64, Error> {
        store::write_saved(
            paths,
            &owner.spec,
            slot.name(),
            &self.config,
            &self.set,
            snap,
            slot.forked_from(),
            disk,
        )
        .map_err(|e| Error::Other(format!("the save failed: {e}")))
    }

    /// The live data disk of `slot`; None when sandboxes have no data disk.
    pub(crate) fn live_disk(&self, slot: &Slot) -> Result<Option<PathBuf>, Error> {
        if self.disk_paths().is_none() {
            return Ok(None);
        }
        match slot.disk() {
            Some(file) => Ok(Some(file)),
            None => Err(Error::Other(format!("{} has no data disk", slot.name()))),
        }
    }

    /// Moves the stopped sandbox's live disk to a new saved disk (a move keeps the time a restore
    /// checks) and commits it with `snap`. Only when nothing was committed does a failure move it
    /// back, where the restart after the failure needs it.
    fn move_and_commit(
        &self,
        paths: &Paths,
        owner: &OwnerState,
        slot: &Slot,
        snap: &Snapshot,
    ) -> Result<u64, Error> {
        let live = self
            .live_disk(slot)?
            .ok_or_else(|| Error::Other("the save failed: no data disk".into()))?;
        let state = recorded_state(snap, &live)?;
        let saved = paths.new_saved_disk(&owner.okey, slot.name());
        let fail = |e: io::Error| {
            Error::Other(format!("the save failed: the data disk was not moved: {e}"))
        };
        std::fs::create_dir_all(paths.owner_dir(&owner.okey)).map_err(fail)?;
        disk::rename(&live, &saved).map_err(fail)?;
        let undo = || {
            if let Err(e) = disk::rename(&saved, &live) {
                tracing::warn!(
                    owner = %owner.key,
                    sandbox = slot.name(),
                    "{}: {} idle: its data disk did not move back: {e}",
                    self.config.log_prefix,
                    slot.name()
                );
                disk::remove(&saved);
            }
        };
        let new = NewDisk {
            file: &saved,
            state,
            undo: &undo,
        };
        self.write_saved(paths, owner, slot, snap, Some(new))
    }

    /// Counts `name` against `max_saved_per_owner` (the files there and the saves under way)
    /// until the returned guard drops; a name that is saved already is replaced, not counted twice.
    /// The folder is listed outside the owner's table lock, which the keeper takes too.
    fn reserve_saved<'a>(
        &self,
        paths: &Paths,
        owner: &'a OwnerState,
        name: &str,
    ) -> Result<Saving<'a>, Error> {
        loop {
            let ended = lock(&owner.table).saves_ended;
            let listed = store::saved_names(paths, &owner.okey);
            #[cfg(test)]
            crate::testing::LISTED.pass();
            let mut table = lock(&owner.table);
            // A save that ended meanwhile may have written a file the list missed.
            if table.saves_ended != ended {
                continue;
            }
            let mut names: HashSet<String> = listed.into_iter().collect();
            names.extend(table.saving.iter().cloned());
            if names.len() >= self.config.limits.max_saved_per_owner && !names.contains(name) {
                return Err(Error::LimitReached(Limit::SavedPerOwner));
            }
            table.saving.insert(name.to_string());
            return Ok(Saving {
                owner,
                name: name.to_string(),
            });
        }
    }

    /// Claims each running sandbox unused for `idle` with no command, with op `Suspend`; it
    /// blocks on nothing (the keeper's idle sweep, SB3).
    pub(crate) fn claim_idle(
        &self,
        now: Instant,
        idle: Duration,
    ) -> Vec<(Arc<OwnerState>, Arc<Slot>, Machine)> {
        let owners: Vec<Arc<OwnerState>> = lock(&self.registry).owners.values().cloned().collect();
        let mut claimed = Vec::new();
        for owner in owners {
            let table = lock(&owner.table);
            if table.closed {
                continue;
            }
            for slot in table.live.values() {
                let mut state = slot.lock();
                let Phase::Running(machine) = &state.phase else {
                    continue;
                };
                if state.op.is_some() || !slot.idle_at(now, idle) {
                    continue;
                }
                let machine = machine.clone();
                state.op = Some(Op::Suspend);
                claimed.push((owner.clone(), slot.clone(), machine));
            }
        }
        claimed
    }

    /// Gives back a claim whose suspend never started.
    pub(crate) fn unclaim(&self, slot: &Slot) {
        drop(OpGuard(slot));
    }

    /// Op `Suspend`, claimed by the keeper, on a job thread. With `Suspend` and a save_dir the
    /// sandbox is saved over its file and stopped, its slots freed; else it stops and ends `idle`.
    pub(crate) fn suspend(&self, owner: &OwnerState, slot: &Arc<Slot>, machine: Machine) {
        let _op = OpGuard(slot);
        let idled = match (&self.paths, self.config.idle.action) {
            (Some(paths), IdleAction::Suspend) => self.save_and_stop(paths, owner, slot, &machine),
            _ => {
                machine.stop(MachineExit {
                    code: 0,
                    reason: IDLE.into(),
                });
                Idled::Ended(IDLE.into())
            }
        };
        match idled {
            Idled::Suspended => {
                slot.lock().phase = Phase::Suspended;
                drop(machine);
                self.live.fetch_sub(1, Ordering::SeqCst);
                self.release(owner);
                tracing::info!(
                    owner = %owner.key,
                    sandbox = slot.name(),
                    "{}: {} suspended: idle",
                    self.config.log_prefix,
                    slot.name()
                );
            }
            Idled::Ended(reason) => {
                slot.lock().phase = Phase::Ended(reason.clone());
                self.record_end(owner, slot, &reason, machine);
            }
            Idled::Runs(Some(again)) => slot.lock().phase = Phase::Running(again),
            Idled::Runs(None) => {}
        }
    }

    /// Saves the idle sandbox over its file with a snapshot that stops it. Past
    /// `max_saved_per_owner`, or when the snapshot is refused, it runs on (part 1's rule).
    fn save_and_stop(
        &self,
        paths: &Paths,
        owner: &OwnerState,
        slot: &Slot,
        machine: &Machine,
    ) -> Idled {
        let (name, prefix) = (slot.name(), &self.config.log_prefix);
        let runs_on = |why: &str| {
            tracing::warn!(
                owner = %owner.key,
                sandbox = name,
                "{prefix}: {name} idle: {why}; it keeps running"
            );
            slot.touch();
        };
        let Ok(_saving) = self.reserve_saved(paths, owner, name) else {
            runs_on("max_saved_per_owner reached");
            return Idled::Runs(None);
        };
        let _permit = self.permits.acquire();
        let snap = match snapshot_now(machine, true, true, "save") {
            Ok(snap) => snap,
            Err(Error::SandboxEnded(reason)) => return Idled::Ended(reason),
            Err(e) => {
                runs_on(&format!("the suspend failed: {e}"));
                return Idled::Runs(None);
            }
        };
        // It stopped at the snapshot; `stop` waits for its end. Its data disk moves once nothing
        // can write it.
        let stop = || {
            machine.stop(MachineExit {
                code: 0,
                reason: IDLE.into(),
            });
        };
        let written = match self.disk_paths() {
            None => {
                let written = self.write_saved(paths, owner, slot, &snap, None);
                stop();
                written
            }
            Some(_) => {
                stop();
                self.move_and_commit(paths, owner, slot, &snap)
            }
        };
        let Err(e) = written else {
            // Its live disk, if any, is the saved disk now: the slot keeps none to remove.
            slot.take_disk();
            return Idled::Suspended;
        };
        // The state is still in memory: the sandbox runs on from it, on the disk it recorded. A
        // disk that did not come back stays with a save that may have been committed.
        let data = slot.disk().map(|file| DataArg {
            file,
            template: None,
        });
        if let Some(data) = &data
            && !disk::exists(&data.file)
        {
            return Idled::Ended(format!(
                "idle: the suspend failed: {e}; its data disk stays with the saved state"
            ));
        }
        match self.boot(owner, slot, snap, data) {
            Ok(again) => {
                runs_on(&format!("the suspend failed: {e}"));
                Idled::Runs(Some(again))
            }
            Err(exit) => Idled::Ended(format!(
                "idle: the suspend failed: {e}; the restart failed: {}",
                end_reason(&exit)
            )),
        }
    }
}

/// The state `snap` recorded for the live disk `live`.
fn recorded_state<'a>(snap: &'a Snapshot, live: &Path) -> Result<&'a DiskState, Error> {
    store::disk_state(snap, live).ok_or_else(|| {
        Error::Other(format!(
            "the save failed: the snapshot has no record of {}",
            live.display()
        ))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{self, LISTED};

    #[test]
    fn a_save_lists_its_folder_outside_the_owners_table_lock() {
        let _serial = testing::serial();
        let dir = std::env::temp_dir().join(format!("wks-listed-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let inner = testing::stand_in(&dir, |_| {});
        let owner = inner.default_owner.clone();
        let paths = inner.save_paths().unwrap();
        let listed = LISTED.arm();
        thread::scope(|s| {
            let saving = s.spawn(|| inner.reserve_saved(paths, &owner, "a").map(drop));
            assert!(listed.reached(Duration::from_secs(5)), "no listing");
            let free = owner.table.try_lock().is_ok();
            listed.release();
            assert!(
                free,
                "the owner's table is locked while its folder is listed"
            );
            saving.join().unwrap().unwrap();
        });
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A save that ends while another lists the folder counts: the listing is taken again.
    #[test]
    fn a_save_that_ends_during_a_listing_counts_against_the_cap() {
        let _serial = testing::serial();
        let dir = std::env::temp_dir().join(format!("wks-relist-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let inner = testing::stand_in(&dir, |c| c.limits.max_saved_per_owner = 1);
        let owner = inner.default_owner.clone();
        let paths = inner.save_paths().unwrap();
        thread::scope(|s| {
            let listed = LISTED.arm();
            let saving = s.spawn(|| inner.reserve_saved(paths, &owner, "a").map(drop));
            assert!(listed.reached(Duration::from_secs(5)), "no listing");
            let b = inner.reserve_saved(paths, &owner, "b").unwrap();
            let file = paths.snapshot(&owner.okey, "b");
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(&file, b"b").unwrap();
            drop(b);
            listed.release();
            let got = saving.join().unwrap();
            assert_eq!(got, Err(Error::LimitReached(Limit::SavedPerOwner)));
        });
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_snapshot_busy_for_half_a_second_is_taken_and_one_busy_for_good_is_not() {
        let began = Instant::now();
        let taken = while_busy(|| match began.elapsed() < Duration::from_millis(500) {
            true => Err(SnapshotError::Busy("block requests in flight".into())),
            false => Ok(()),
        });
        assert!(taken.is_ok(), "{taken:?} after {:?}", began.elapsed());
        let began = Instant::now();
        let refused = while_busy(|| Err::<(), _>(SnapshotError::Busy("in flight".into())));
        assert!(
            matches!(refused, Err(SnapshotError::Busy(_))),
            "{refused:?}"
        );
        let took = began.elapsed();
        assert!(
            took < SNAPSHOT_BUSY_FOR + Duration::from_secs(1),
            "{took:?}"
        );
    }
}
