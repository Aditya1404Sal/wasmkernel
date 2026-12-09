// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Named sandboxes on the wasmkernel machine: each starts from one prepared base, runs commands,
//! takes files in and out as bytes, and closes; owners keep their sandboxes apart.

#![forbid(unsafe_code)]

mod base;
mod command;
mod config;
mod egress;
mod error;
mod names;
mod options;
mod registry;
mod shell;
mod slot;

use std::fmt;
use std::sync::Arc;

pub use command::{Cmd, Exit, Limits, Output, Stream, Who};
pub use config::{Config, HostLimits, Idle, IdleAction, Kernels, MapShare, Stats};
pub use egress::{Egress, EgressRequest};
pub use error::{Error, Limit};
pub use wasmkernel::{Download, KernelSet, PinnedSet, SET_P, Snapshot};

use registry::{Inner, OwnerState};

/// Every sandbox of one config: the base and the limits. Clones share them.
#[derive(Clone)]
pub struct Sandboxes {
    inner: Arc<Inner>,
}

impl fmt::Debug for Sandboxes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sandboxes")
            .field("stats", &self.stats())
            .finish()
    }
}

impl Sandboxes {
    /// Checks the config and verifies (or fetches) the kernel set.
    pub fn new(config: Config) -> Result<Sandboxes, Error> {
        config.check()?;
        let set = config::resolve(&config)?;
        Ok(Sandboxes {
            inner: Arc::new(Inner::new(config, set)),
        })
    }

    /// Builds the base (boot, `prepare`, save) unless it is there; `open` calls it when needed.
    pub fn prepare(&self) -> Result<(), Error> {
        self.inner.base().map(drop)
    }

    /// Opens `name` of the default owner, `"default"`, for single-tenant use.
    pub fn open(&self, name: &str) -> Result<Sandbox, Error> {
        self.default_owner().open(name)
    }

    pub fn list(&self) -> Result<Vec<Info>, Error> {
        self.default_owner().list()
    }

    pub fn delete_saved(&self, name: &str) -> Result<(), Error> {
        self.default_owner().delete_saved(name)
    }

    /// A new live space; its saved states are kept under `spec.save_key`.
    pub fn owner(&self, spec: OwnerSpec) -> Result<Owner, Error> {
        let state = self.inner.add_owner(spec)?;
        Ok(Owner {
            inner: self.inner.clone(),
            state,
        })
    }

    pub fn stats(&self) -> Stats {
        self.inner.stats()
    }

    /// Closes every sandbox without saving; returns once the machines have ended. Later calls
    /// answer `OwnerClosed`.
    pub fn shutdown(&self) {
        self.inner.shutdown();
    }

    fn default_owner(&self) -> Owner {
        Owner {
            inner: self.inner.clone(),
            state: self.inner.default_owner.clone(),
        }
    }
}

/// An owner to make with `Sandboxes::owner`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OwnerSpec {
    /// Saved states are keyed by this; the same key in a later process finds them again.
    pub save_key: String,
    /// Written to the owner's marker file and to every sidecar, for operators.
    pub labels: Vec<(String, String)>,
}

/// One owner's live sandboxes: another owner cannot reach them, also with the same names.
#[derive(Clone)]
pub struct Owner {
    inner: Arc<Inner>,
    state: Arc<OwnerState>,
}

impl fmt::Debug for Owner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Owner").field("key", &self.key()).finish()
    }
}

impl Owner {
    pub fn key(&self) -> &str {
        &self.state.key
    }

    /// A live sandbox as it is, else a fresh one from the base.
    pub fn open(&self, name: &str) -> Result<Sandbox, Error> {
        let opened = self.inner.open(&self.state, name)?;
        Ok(Sandbox {
            owner: self.clone(),
            name: name.to_string(),
            opened,
        })
    }

    pub fn list(&self) -> Result<Vec<Info>, Error> {
        self.inner.list(&self.state)
    }

    pub fn delete_saved(&self, name: &str) -> Result<(), Error> {
        self.inner.delete_saved(&self.state, name)
    }

    /// Closes this owner's sandboxes without saving; later calls answer `OwnerClosed`. Idempotent.
    pub fn close(&self) {
        self.inner.close_owner(&self.state);
    }
}

/// A name in an owner, not a machine: each call finds the sandbox by its name.
#[derive(Clone)]
pub struct Sandbox {
    owner: Owner,
    name: String,
    opened: Opened,
}

impl fmt::Debug for Sandbox {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sandbox")
            .field("owner", &self.owner.key())
            .field("name", &self.name)
            .field("opened", &self.opened)
            .finish()
    }
}

impl Sandbox {
    pub fn name(&self) -> &str {
        &self.name
    }

    /// How the `open` that made this handle found the sandbox.
    pub fn opened(&self) -> Opened {
        self.opened
    }

    /// Runs to the end on this thread; keeps each stream up to the output cap.
    pub fn run(&self, cmd: impl Into<Cmd>, limits: Limits) -> Result<Output, Error> {
        let cmd = cmd.into();
        self.call(|slot, machine, cfg| command::run(slot, machine, cfg, cmd, limits))
    }

    /// Writes `data` to `path` (relative: from the user's home) as `who`.
    pub fn write_file(&self, path: &str, data: &[u8], who: Who) -> Result<(), Error> {
        self.call(|slot, machine, cfg| command::write_file(slot, machine, cfg, path, data, who))
    }

    /// Reads `path` (relative: from the user's home) as `who`, up to `max_file_bytes`.
    pub fn read_file(&self, path: &str, who: Who) -> Result<Vec<u8>, Error> {
        self.call(|slot, machine, cfg| command::read_file(slot, machine, cfg, path, who))
    }

    pub fn state(&self) -> Result<State, Error> {
        self.owner.inner.state(&self.owner.state, &self.name)
    }

    /// Stops the machine; its saved state stays.
    pub fn close(&self) -> Result<(), Error> {
        self.owner.inner.close(&self.owner.state, &self.name)
    }

    fn call<T>(
        &self,
        f: impl FnOnce(&Arc<slot::Slot>, wasmkernel::Machine, &Config) -> Result<T, Error>,
    ) -> Result<T, Error> {
        self.owner.inner.call(&self.owner.state, &self.name, f)
    }
}

/// How `open` found the sandbox.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Opened {
    Running,
    Restored,
    Fresh,
    Forked,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum State {
    Running,
    Suspended,
    Ended(String),
}

/// A sandbox's state as `list` shows it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StateView {
    Running,
    Suspended,
    Ended,
    SavedOnly,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Info {
    pub name: String,
    pub state: StateView,
    pub saved_bytes: Option<u64>,
}
