// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Named sandboxes on the wasmkernel machine. Each sandbox is a Linux machine with 1 to 16 CPUs.
//! It starts from one prepared base, runs commands, takes files in and out as bytes, saves, and
//! comes back after a restart. A fork branches a running sandbox into a new one, and both run on.
//! Owners keep their sandboxes apart. There is no async runtime: calls block, and one keeper
//! thread per `Sandboxes` holds the time limits and suspends idle sandboxes, which the next call
//! restores.
//!
//! # Open, fork, save
//!
//! ```no_run
//! use std::time::Duration;
//! use wasmkernel_sandbox::{Config, Egress, KernelSet, Kernels, Limits, Sandboxes};
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! let sandboxes = Sandboxes::new(Config {
//!     kernels: Kernels::Set(KernelSet::from_dir("kernels/d972500-d7.1")?),
//!     cpus: 4,
//!     prepare: "/etc/kw-apk-enable && apk add python3 git".into(),
//!     egress: Egress::allow_hosts(["dl-cdn.alpinelinux.org"]),
//!     save_dir: Some("saves".into()),
//!     ..Default::default()
//! })?;
//! let sb = sandboxes.open("task-42")?;            // about 25 ms from the base in memory
//! let out = sb.run("python3 -c 'print(1)'", Limits::time(Duration::from_secs(5)))?;
//! let try_b = sb.fork("task-42-b")?;              // about 35 ms; the parent pauses about 10 ms
//! sb.save()?;                                     // survives a restart
//! # let _ = (out, try_b);
//! # Ok(())
//! # }
//! ```
//!
//! # What it costs
//!
//! Measured on an Apple M5 Pro Mac with kernel set Q (`d972500+d7.1`), at 1, 2 and 4
//! CPUs, on 2026-12-17. Each figure is a median, and a range covers the three CPU counts. To
//! measure your own machine, run `cargo test --release -p wasmkernel-sandbox --test probes numbers
//! -- --exact --ignored --nocapture` with `WASMKERNEL_TEST_SET` set to a kernel set folder and
//! `WASMKERNEL_TEST_CPUS` to the CPU count.
//!
//! | Once | Median |
//! |---|---|
//! | Compile the kernel (the first start on a machine) | about 0.5 s; 24 MB in the cache folder |
//! | Build the base, empty `prepare` | 0.23 to 0.37 s; 3.4 to 3.8 MB on disk |
//! | Build the base with `apk add python3 git curl jq` | 4.2 to 4.5 s, mostly the download; about 30 MB on disk |
//! | Load the base in a later process | about 45 ms |
//!
//! | Every time | Median |
//! |---|---|
//! | `Sandboxes::new` with a kernel set you have | 27 to 28 ms |
//! | `open` from the base in memory | 24 to 25 ms |
//! | `fork`, call to return | 34 to 36 ms |
//! | The parent's pause during `fork` (the live snapshot) | 9 to 10 ms |
//! | The first command in a new fork | 15 ms at 1 CPU, 6 ms at 2 and 4 CPUs |
//! | A command in a warm sandbox (`true`) | 3.0 to 4.6 ms |
//! | `save`, empty `prepare` | 46 to 63 ms; 3.6 to 4.7 MB on disk (zstd), 29 to 48 MB raw |
//! | `save`, with Python, git, curl and jq | 0.22 to 0.26 s; 30 to 32 MB on disk |
//! | A restore in a new `Sandboxes`, empty `prepare` | 36 to 51 ms |
//! | A restore in a new `Sandboxes`, with Python, git, curl and jq | about 0.1 s |
//! | One idle sandbox adds | 3, 5 and 7 threads at 1, 2 and 4 CPUs; 48 to 100 MiB of RSS |
//!
//! The first `fork` right after a command takes a little longer: 38 to 58 ms.
//!
//! # CPUs
//!
//! `Config::cpus` is 1 to 16 (the default is 2). Each CPU is a thread of the host. An idle
//! sandbox adds 3, 5 and 7 threads at 1, 2 and 4 CPUs.
//!
//! # Kernel set
//!
//! `Kernels::Set` takes a folder you already have. `Kernels::Download` fetches the pinned set
//! ([`SET_R`]) once, checks its SHA-256 and keeps it in the cache folder. With
//! `Download::offline(true)` it never opens a connection.
//!
//! # Prepare, egress and state folders
//!
//! - `Config::prepare` runs once as root in the base, exactly as given. The library adds nothing
//!   before it, so a `prepare` that installs from Alpine's `community` packages starts with
//!   `/etc/kw-apk-enable &&`.
//! - `prepare` needs `Config::egress` to reach the package mirror. The default is `Egress::None`:
//!   no connection and no DNS. Each DNS lookup is asked too: `Egress::AllowHosts` answers NXDOMAIN
//!   for a name it does not list, and an `Egress::Policy` closure gets scheme "dns".
//! - `Config::guest_state_dir` is where the shell state lives in the guest. The default is
//!   `/run/wasmkernel-sandbox`. `Config::log_prefix` is the first word of the library's log lines.
//!   The default is `wasmkernel-sandbox`. An embedder can set its own of each.
//! - `Config::save_dir` is where `save` writes. Without it, nothing is saved, an idle sandbox is
//!   stopped, and each process builds its base again.
//!
//! # Compared with unkernel-rs
//!
//! unkernel-rs is another Rust host for the same kernel on wasmtime. Its README describes its own
//! snapshot files (`.ukram`, `.uksnap`). Here a snapshot is the whole running machine, taken at the
//! kernel's consistent point, in Node's KWSNAP1 format in both directions. `fork` branches a
//! running sandbox. At 1 to 16 CPUs the results were measured equal to Node's host.

#![forbid(unsafe_code)]

mod base;
mod command;
mod config;
mod disk;
mod egress;
mod error;
mod fork;
mod keeper;
pub mod maps;
mod names;
mod options;
mod registry;
mod running;
mod save;
mod shell;
mod slot;
mod store;
mod stream;
#[cfg(test)]
mod testing;
/// The unit tests have their own `testing` above.
#[cfg(not(test))]
#[doc(hidden)]
#[path = "testing_hooks.rs"]
pub mod testing;

use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

pub use command::{Cmd, Exit, Limits, Output, Stream, Who};
pub use config::{Config, HostLimits, Idle, IdleAction, Kernels, MapShare, Stats};
pub use egress::{Egress, EgressRequest};
pub use error::{Error, Limit};
pub use names::check_name;
pub use running::{Guard, OutputStream, Running};
pub use stream::SandboxStream;
pub use wasmkernel::{CpuEngine, Download, KernelSet, PinnedSet, SET_Q, SET_R, Snapshot};

use command::Place;
use keeper::OwnerAlive;
use registry::{Inner, OwnerState};

/// Copies the file `from` to `to` as the library copies a disk: a clone where the file system
/// can (APFS, Btrfs, XFS), else a copy that keeps the holes of `from`.
pub fn copy_file(from: &Path, to: &Path) -> std::io::Result<()> {
    disk::copy_file(from, to).map(drop)
}

/// The quick start in the top README compiles as written.
#[cfg(doctest)]
#[doc = include_str!("../../../README.md")]
struct WorkspaceReadme;

/// The recipes in the usage guide compile as written.
#[cfg(doctest)]
#[doc = include_str!("../../../docs/usage.md")]
struct UsageGuide;

/// The example in this crate's README compiles as written.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct CrateReadme;

/// Every sandbox of one config: the base, the limits and the keeper thread. Clones share them.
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
    /// Checks the config, lowers `max_sandboxes` to what `vm.max_map_count` holds (Linux),
    /// verifies (or fetches) the kernel set, and starts the keeper.
    pub fn new(mut config: Config) -> Result<Sandboxes, Error> {
        config.check()?;
        let share = maps::cap_max_sandboxes(&mut config)?;
        let set = config::resolve(&config)?;
        if let Some(share) = share {
            maps::register(share);
        }
        let inner = Arc::new(Inner::new(config, set));
        let (idle, prefix) = (inner.config.idle.timeout, inner.config.log_prefix.clone());
        inner
            .keeper
            .start(Arc::downgrade(&inner), idle, prefix)
            .map_err(|e| Error::Other(format!("no keeper thread: {e}")))?;
        Ok(Sandboxes { inner })
    }

    /// Builds the base (boot, `prepare`, save) unless it is there; `open` calls it when needed.
    /// Without `Config::build_base`, `NoBase` when its folder has none. After `shutdown`,
    /// `OwnerClosed`.
    pub fn prepare(&self) -> Result<(), Error> {
        self.inner.base(false).map(drop)
    }

    /// Compiles the kernel of `config` into its cache folder as its machines load it, unless it
    /// is there (`wasmkernel::precompile`: a file of mode 0644 in folders of 0755, for other uids
    /// to read); the cache file. Checks the config and the kernel set; runs no guest code.
    pub fn precompile(config: Config) -> Result<PathBuf, Error> {
        config.check()?;
        let set = config::resolve(&config)?;
        let net = egress::net(&config, "", "");
        let opts = options::options(&config, &set, net, None, None);
        wasmkernel::precompile(&opts).map_err(Error::Other)
    }

    /// The name of the base of `config`: its files in a base folder are `v1/base/<name>.*`.
    /// Checks the config; takes a kernel set's hashes as it lists them, without hashing its
    /// files.
    pub fn base_name(config: &Config) -> Result<String, Error> {
        config.check()?;
        let set = match &config.kernels {
            Kernels::Set(set) => set.clone(),
            _ => config::resolve(config)?,
        };
        Ok(base::base_key(config, &set))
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

    /// A new live space; its saved states are kept under `spec.save_key`. Dropping every handle
    /// of it without `close` closes it in the background.
    pub fn owner(&self, spec: OwnerSpec) -> Result<Owner, Error> {
        let state = self.inner.add_owner(spec)?;
        let alive = self.inner.keeper.alive(state.clone());
        Ok(Owner {
            inner: self.inner.clone(),
            state,
            _alive: Some(alive),
        })
    }

    pub fn stats(&self) -> Stats {
        self.inner.stats()
    }

    /// Closes every sandbox without saving, stops a base build and the keeper; returns once the
    /// machines have ended and every start has ended, also one a closed owner left. Later calls
    /// answer `OwnerClosed`.
    pub fn shutdown(&self) {
        self.inner.shutdown();
    }

    fn default_owner(&self) -> Owner {
        Owner {
            inner: self.inner.clone(),
            state: self.inner.default_owner.clone(),
            _alive: None,
        }
    }
}

/// An owner to make with `Sandboxes::owner`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OwnerSpec {
    /// Saved states are keyed by this; the same key in a later process finds them again.
    pub save_key: String,
    /// Written to the owner's marker file and to every sidecar, for operators. In a sidecar a
    /// fixed key (`sandbox`, `forked_from`, ...) wins over a label of its name.
    pub labels: Vec<(String, String)>,
}

/// One owner's live sandboxes: another owner cannot reach them, also with the same names.
#[derive(Clone)]
pub struct Owner {
    inner: Arc<Inner>,
    state: Arc<OwnerState>,
    /// Shared by an owner's handles (not the default owner's): the last drop closes it.
    _alive: Option<Arc<OwnerAlive>>,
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

    /// Unique to this owner in the process, the same for each of its handles.
    pub fn id(&self) -> u64 {
        self.state.id
    }

    /// A live sandbox as it is (a suspended one restored), else its saved state, else a fresh
    /// one from the base.
    pub fn open(&self, name: &str) -> Result<Sandbox, Error> {
        let opened = self.inner.open(&self.state, name)?;
        Ok(Sandbox {
            owner: self.clone(),
            name: name.to_string(),
            opened: Some(opened),
        })
    }

    /// A new sandbox `name` started from `snapshot` (the second half of a fork), `Forked`; a
    /// snapshot that does not fit this config is `RestoreFailed`.
    pub fn open_from(&self, name: &str, snapshot: Arc<Snapshot>) -> Result<Sandbox, Error> {
        let opened = self.inner.open_from(&self.state, name, snapshot)?;
        Ok(Sandbox {
            owner: self.clone(),
            name: name.to_string(),
            opened: Some(opened),
        })
    }

    /// A handle without a call: names are handles.
    ///
    /// Each call finds `name` as it is then: a name that is not live answers `NoSuchSandbox`,
    /// and a suspended sandbox is restored first. Unlike `open`, it starts nothing.
    pub fn named(&self, name: &str) -> Sandbox {
        Sandbox {
            owner: self.clone(),
            name: name.to_string(),
            opened: None,
        }
    }

    pub fn list(&self) -> Result<Vec<Info>, Error> {
        self.inner.list(&self.state)
    }

    /// Removes the saved state of `name`; a suspended sandbox goes with it.
    pub fn delete_saved(&self, name: &str) -> Result<(), Error> {
        self.inner.delete_saved(&self.state, name)
    }

    /// Closes this owner's sandboxes without saving; later calls answer `OwnerClosed`. Idempotent.
    /// A starting sandbox is not waited for: it stops, and frees its slot, when its start ends.
    pub fn close(&self) {
        self.inner.close_owner(&self.state);
    }
}

/// A name in an owner, not a machine: each call finds the sandbox by its name.
#[derive(Clone)]
pub struct Sandbox {
    owner: Owner,
    name: String,
    opened: Option<Opened>,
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

    /// How the `open`, `open_from` or `fork` that made this handle found the sandbox; None for
    /// a handle from `Owner::named`.
    pub fn opened(&self) -> Option<Opened> {
        self.opened
    }

    /// Runs to the end, the time limit or an interrupt on this thread; keeps each stream up to
    /// the output cap.
    pub fn run(&self, cmd: impl Into<Cmd>, limits: Limits) -> Result<Output, Error> {
        let cmd = cmd.into();
        self.call(|at| command::run(&at, cmd, limits))
    }

    /// The same, handing each chunk to `on_output` on this thread as it comes.
    pub fn run_with(
        &self,
        cmd: impl Into<Cmd>,
        limits: Limits,
        mut on_output: impl FnMut(Stream, &[u8]),
    ) -> Result<Exit, Error> {
        let cmd = cmd.into();
        self.call(|at| command::run_with(&at, cmd, limits, &mut on_output))
    }

    /// Starts the command and returns at once; its time limit holds whether or not it is driven.
    /// Until its end, also once every handle is dropped, it holds a running place.
    pub fn spawn(&self, cmd: impl Into<Cmd>, limits: Limits) -> Result<Running, Error> {
        let cmd = cmd.into();
        self.call(|at| command::spawn(&at, cmd, limits))
    }

    /// Ends every command running in the sandbox (its whole process group), from any thread;
    /// how many. Each answers `Interrupted`; the kills run on job threads.
    pub fn interrupt(&self) -> Result<u32, Error> {
        self.call(|at| Ok(command::interrupt(at.slot)))
    }

    /// Writes `data` to `path` (relative: from the user's home) as `who`, under the default
    /// time limit.
    pub fn write_file(&self, path: &str, data: &[u8], who: Who) -> Result<(), Error> {
        self.call(|at| command::write_file(&at, path, data, who))
    }

    /// Reads `path` (relative: from the user's home) as `who`, up to `max_file_bytes`, under the
    /// default time limit.
    pub fn read_file(&self, path: &str, who: Who) -> Result<Vec<u8>, Error> {
        self.call(|at| command::read_file(&at, path, who))
    }

    /// A stream to TCP `port` on the guest's 127.0.0.1; no host port is opened. `ConnectRefused`
    /// when nothing listens there, `ConnectTimedOut` when the connect does not finish in `timeout`
    /// (kwtty caps a guest connect at about 10 s, so a longer `timeout` still fails at about 10 s).
    pub fn connect(&self, port: u16, timeout: Duration) -> Result<SandboxStream, Error> {
        self.call(|at| stream::connect(&at, port, timeout))
    }

    /// Saves now (zstd, caches dropped; the machine runs on): the size on disk. `Busy` while a
    /// command runs, a dropped one too. A suspended one stays so: its saved file's size.
    pub fn save(&self) -> Result<u64, Error> {
        self.owner.inner.save(&self.owner.state, &self.name)
    }

    /// A new sandbox `new_name` of the same owner, branched from this one's state now. Both run
    /// on; a suspended one stays suspended. `Busy` while a command runs, a dropped one too.
    pub fn fork(&self, new_name: &str) -> Result<Sandbox, Error> {
        let owner = &self.owner;
        let opened = owner.inner.fork(&owner.state, &self.name, new_name)?;
        Ok(Sandbox {
            owner: owner.clone(),
            name: new_name.to_string(),
            opened: Some(opened),
        })
    }

    /// A live copy of the state, for an embedder that keeps snapshots itself. The machine runs on
    /// (no caches dropped); a suspended one stays suspended.
    pub fn snapshot(&self) -> Result<Arc<Snapshot>, Error> {
        self.owner.inner.snapshot(&self.owner.state, &self.name)
    }

    pub fn state(&self) -> Result<State, Error> {
        self.owner.inner.state(&self.owner.state, &self.name)
    }

    /// Stops the machine (a suspended sandbox has none); its saved state stays. A sandbox still
    /// starting is waited for, which can take a whole base build.
    pub fn close(&self) -> Result<(), Error> {
        self.owner.inner.close(&self.owner.state, &self.name)
    }

    /// The machine's live guest tasks now, for the headroom and map probes (Ruling 19).
    #[doc(hidden)]
    pub fn live_tasks(&self) -> Result<u32, Error> {
        self.call(|at| Ok(at.machine.live_tasks()))
    }

    fn call<T>(&self, f: impl FnOnce(Place<'_>) -> Result<T, Error>) -> Result<T, Error> {
        let owner = &self.owner;
        owner.inner.call(&owner.state, &self.name, |slot, machine| {
            f(Place {
                owner,
                slot,
                machine,
            })
        })
    }
}

/// How `open` found the sandbox; `Forked` for one that `fork` or `open_from` made.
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
