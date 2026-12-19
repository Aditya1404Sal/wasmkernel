// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Fork, snapshot and open_from (§6.8): the parent's state now, from a live snapshot with no
//! cache drop or from a suspended parent's file, and a new sandbox started from it. With data
//! disks the child starts on a copy of the parent's: the live disk copied at the snapshot's
//! point, or a suspended parent's saved disk.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use wasmkernel::{DataArg, Snapshot};

use crate::Opened;
use crate::command::end_reason;
use crate::disk;
use crate::error::Error;
use crate::names::check_name;
use crate::registry::{InFlight, Inner, OwnerState};
use crate::save::{Held, OpGuard, snapshot_copying, snapshot_now};
use crate::slot::{Op, Slot, lock};
use crate::store;

impl Inner {
    /// Forks the sandbox `parent` into the new sandbox `child` of the same owner; both run on.
    pub(crate) fn fork(
        &self,
        owner: &OwnerState,
        parent: &str,
        child: &str,
    ) -> Result<Opened, Error> {
        let (slot, inflight) = self.claim_new(owner, child)?;
        slot.set_forked_from(parent);
        let disk = match self.child_disk(owner, &slot) {
            Ok(disk) => disk,
            Err(e) => return self.finish_start(owner, &slot, Err(e), inflight),
        };
        let held = match self.begin_op(owner, parent, Op::Fork) {
            Ok(held) => held,
            Err(e) => return self.finish_start(owner, &slot, Err(e), inflight),
        };
        #[cfg(test)]
        crate::testing::FORK_HELD.pass();
        let permit = self.permits.acquire();
        let began = Instant::now();
        let (snap, copied) = match self.state_now(owner, parent, held, "fork", disk.as_deref()) {
            Ok(taken) => taken,
            Err(e) => {
                drop(permit);
                return self.finish_start(owner, &slot, Err(e), inflight);
            }
        };
        let paused = began.elapsed();
        let began = Instant::now();
        let data = disk.map(|file| DataArg {
            file,
            template: None,
        });
        // The snapshot moves into the child's options: the fork keeps no handle of it (step 6).
        let booted = self.boot(owner, &slot, snap, data);
        let started = began.elapsed();
        drop(permit);
        let booted = booted
            .map(|machine| (machine, Opened::Forked))
            .map_err(|e| {
                Error::Other(format!(
                    "the fork failed: {}; the console's end: {}",
                    end_reason(&e),
                    slot.console_end()
                ))
            });
        let opened = self.finish_start(owner, &slot, booted, inflight)?;
        let copy = copied.map_or_else(String::new, |took| {
            format!(", disk copy {:.3} ms", took.as_secs_f64() * 1000.0)
        });
        tracing::info!(
            owner = %owner.key,
            sandbox = child,
            "{}: fork {parent} -> {child}: snapshot {} ms, start {} ms{copy}",
            self.config.log_prefix,
            paused.as_millis(),
            started.as_millis()
        );
        Ok(opened)
    }

    /// The live disk of a fork's new sandbox, recorded in its slot before anything is copied
    /// there, so a failed fork removes what it made; None without data disks.
    fn child_disk(&self, owner: &OwnerState, slot: &Slot) -> Result<Option<PathBuf>, Error> {
        let Some(paths) = self.disk_paths() else {
            return Ok(None);
        };
        let file = paths.new_live_disk(&owner.okey, slot.name()).map_err(|e| {
            Error::Other(format!("the fork failed: the data disk was not made: {e}"))
        })?;
        slot.set_disk(&file);
        Ok(Some(file))
    }

    /// A snapshot a caller keeps has no data disk, so with one configured there are no such
    /// snapshots.
    fn no_free_snapshot(&self) -> Result<(), Error> {
        match self.config.data_disk_mib {
            Some(_) => Err(Error::NotSupported(
                "a free-standing snapshot has no data disk".into(),
            )),
            None => Ok(()),
        }
    }

    /// A live copy of the sandbox `name`'s state, by fork's rule; the machine runs on.
    pub(crate) fn snapshot(&self, owner: &OwnerState, name: &str) -> Result<Arc<Snapshot>, Error> {
        self.no_free_snapshot()?;
        let held = self.begin_op(owner, name, Op::Snapshot)?;
        let _permit = self.permits.acquire();
        self.state_now(owner, name, held, "snapshot", None)
            .map(|(snap, _)| snap)
    }

    /// A new sandbox `name` started from `snap`; a start that fails is `RestoreFailed`.
    pub(crate) fn open_from(
        &self,
        owner: &OwnerState,
        name: &str,
        snap: Arc<Snapshot>,
    ) -> Result<Opened, Error> {
        self.no_free_snapshot()?;
        let (slot, inflight) = self.claim_new(owner, name)?;
        let booted = {
            let _permit = self.permits.acquire();
            self.boot(owner, &slot, snap, None)
        };
        let booted = booted
            .map(|machine| (machine, Opened::Forked))
            .map_err(|e| Error::RestoreFailed(end_reason(&e)));
        self.finish_start(owner, &slot, booted, inflight)
    }

    /// The new sandbox `name` of a fork or an open_from, `Starting` with its slots taken; a name
    /// in use or with a saved state is `Busy`.
    fn claim_new<'a>(
        &'a self,
        owner: &'a OwnerState,
        name: &str,
    ) -> Result<(Arc<Slot>, InFlight<'a>), Error> {
        check_name(name)?;
        let saved = self
            .paths
            .as_ref()
            .is_some_and(|p| p.snapshot(&owner.okey, name).is_file());
        let mut reg = lock(&self.registry);
        let mut table = lock(&owner.table);
        if reg.shut || table.closed {
            return Err(Error::OwnerClosed);
        }
        if table.live.contains_key(name) {
            return Err(Error::Busy(format!("{name} is open")));
        }
        if saved {
            return Err(Error::Busy(format!("{name} has a saved state")));
        }
        self.add_slot(&mut reg, &mut table, owner, name)
    }

    /// The state of `name` now: a snapshot with no cache drop under its op (cleared on return),
    /// or a suspended one's saved file. With `disk_to`, its data disk is copied there: the live
    /// disk at the snapshot's point (with how long that held the machine), or the saved disk. The
    /// caller holds a start permit.
    fn state_now(
        &self,
        owner: &OwnerState,
        name: &str,
        held: Held,
        what: &str,
        disk_to: Option<&Path>,
    ) -> Result<(Arc<Snapshot>, Option<Duration>), Error> {
        let (slot, machine) = match held {
            Held::Running(slot, machine) => (slot, machine),
            Held::Suspended => {
                return self
                    .saved_state(owner, name, what, disk_to)
                    .map(|snap| (snap, None));
            }
        };
        let taken = {
            let _op = OpGuard(&slot);
            match disk_to {
                None => snapshot_now(&machine, false, false, what).map(|snap| (snap, None)),
                Some(to) => self.live_disk(&slot).and_then(|from| {
                    let from =
                        from.ok_or_else(|| Error::Other(format!("{name} has no data disk")))?;
                    let (snap, took) = snapshot_copying(&machine, false, &from, to, what)?;
                    Ok((snap, Some(took)))
                }),
            }
        };
        if let Err(Error::SandboxEnded(_)) = &taken {
            self.settle(owner, &slot);
        }
        taken
    }

    /// A suspended sandbox's saved state; with `disk_to`, the saved disk it restores with is
    /// copied there. No machine runs, so the copy may come at any time.
    fn saved_state(
        &self,
        owner: &OwnerState,
        name: &str,
        what: &str,
        disk_to: Option<&Path>,
    ) -> Result<Arc<Snapshot>, Error> {
        let failed = |e: Error| match e {
            Error::RestoreFailed(text) => Error::Other(format!("the {what} failed: {text}")),
            e => e,
        };
        let paths = self.save_paths()?;
        let snap = store::read_saved(&paths.snapshot(&owner.okey, name)).map_err(failed)?;
        if let Some(to) = disk_to {
            let from = store::saved_disk(paths, &owner.okey, name, &snap).map_err(failed)?;
            disk::clone(&from, to).map_err(|e| {
                Error::Other(format!(
                    "the {what} failed: the saved disk was not copied: {e}"
                ))
            })?;
        }
        Ok(Arc::new(snap))
    }
}

#[cfg(test)]
mod tests {
    use std::io::Read;
    use std::thread;
    use std::time::{Duration, Instant};

    use crate::testing::{self, BEFORE_ADMIT, FORK_HELD};
    use crate::{Exit, Limits, Sandboxes};

    /// A command whose lookup came before a fork took its op, admitted while the fork holds it.
    #[test]
    fn a_fork_never_copies_a_command_admitted_at_once() {
        let Some(cfg) = testing::config() else { return };
        let _serial = testing::serial();
        let sbs = Sandboxes::new(cfg).unwrap();
        let a = sbs.open("a").unwrap();
        let admit = BEFORE_ADMIT.arm();
        let script = "echo half > /tmp/admitted; echo started; sleep 30";
        let spawning = thread::spawn({
            let a = a.clone();
            move || a.spawn(script, Limits::default())
        });
        assert!(admit.reached(Duration::from_secs(60)), "no admission");
        let op = FORK_HELD.arm();
        let forking = thread::spawn({
            let a = a.clone();
            move || a.fork("c")
        });
        assert!(op.reached(Duration::from_secs(60)), "no fork op");
        admit.release();
        // An admission that ignores the op runs the command now, inside the fork's window.
        let end = Instant::now() + Duration::from_secs(2);
        while !spawning.is_finished() && Instant::now() < end {
            thread::sleep(Duration::from_millis(10));
        }
        let mut spawning = Some(spawning);
        let mut early = None;
        if spawning
            .as_ref()
            .is_some_and(thread::JoinHandle::is_finished)
        {
            let mut r = spawning.take().unwrap().join().unwrap().unwrap();
            let mut got = [0; 8];
            let n = r.take_stdout().unwrap().read(&mut got).unwrap();
            let got = String::from_utf8_lossy(&got[..n]).into_owned();
            eprintln!("admitted inside the fork's op, it said {got:?}");
            early = Some(r);
        }
        op.release();
        let c = forking.join().unwrap().unwrap();
        let running = match (early, spawning) {
            (Some(r), _) => r,
            (None, Some(h)) => h.join().unwrap().unwrap(),
            (None, None) => unreachable!(),
        };
        let seen = c.run("test -e /tmp/admitted", Limits::default()).unwrap();
        assert_eq!(
            seen.exit,
            Exit::Status(1),
            "the fork copied the half-run command"
        );
        running.kill();
        drop(running);
        sbs.shutdown();
    }
}
