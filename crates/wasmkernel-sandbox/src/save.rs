// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The ops that write a running sandbox's state to disk: `Save`, and the idle `Suspend` the
//! keeper claims (§6.6, §6.10). Each holds the slot's op while it runs.

use std::collections::HashSet;
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel::{Exit as MachineExit, Machine, Snapshot, SnapshotError, SnapshotOptions};

use crate::command::end_reason;
use crate::config::IdleAction;
use crate::error::{Error, Limit};
use crate::registry::{Inner, OwnerState, end_if_ended};
use crate::slot::{Op, Phase, Slot, lock};
use crate::store::{self, Paths};

/// What `begin_op` found.
enum Held {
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

/// The reason an idle stop gives, and the next call's `SandboxEnded`.
const IDLE: &str = "idle";

/// A snapshot of the running machine with the caches dropped; `stop` ends it there. Blocks.
fn snapshot_now(machine: &Machine, stop: bool) -> Result<Arc<Snapshot>, Error> {
    let mut tries = 0;
    loop {
        let opts = SnapshotOptions {
            stop,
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

impl Inner {
    /// Takes `op` on the running sandbox `name` once no start and no op holds it; `Busy` while a
    /// command runs (a saved state never holds a half-run command). A suspended one takes no op.
    fn begin_op(&self, owner: &OwnerState, name: &str, op: Op) -> Result<Held, Error> {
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
        let snap = snapshot_now(machine, false)?;
        self.write_saved(paths, owner, name, &snap)
    }

    /// The snapshot file of `name` and its sidecar; the size on disk.
    fn write_saved(
        &self,
        paths: &Paths,
        owner: &OwnerState,
        name: &str,
        snap: &Snapshot,
    ) -> Result<u64, Error> {
        store::write_saved(
            paths,
            &owner.spec,
            name,
            &self.config,
            &self.set,
            snap,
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
        let snap = match snapshot_now(machine, true) {
            Ok(snap) => snap,
            Err(Error::SandboxEnded(reason)) => return Idled::Ended(reason),
            Err(e) => {
                runs_on(&format!("the suspend failed: {e}"));
                return Idled::Runs(None);
            }
        };
        let written = self.write_saved(paths, owner, name, &snap);
        // It stopped at the snapshot; this waits for its end.
        machine.stop(MachineExit {
            code: 0,
            reason: IDLE.into(),
        });
        let Err(e) = written else {
            return Idled::Suspended;
        };
        // The state is still in memory: the sandbox runs on from it.
        match self.boot(owner, slot, snap) {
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
