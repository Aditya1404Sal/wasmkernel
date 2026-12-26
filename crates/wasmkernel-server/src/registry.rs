// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The registry: for each (account, environment, name), the profile its sandbox runs in, whether
//! it is kept, and its times. It is the only map from a name to a profile. `registry.json` holds
//! it across restarts; every change to it is written through a temporary file, a sync and a
//! rename.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use crate::caller::{self, DEFAULT_ENVIRONMENT};
use crate::clock::{Clock, SystemClock};
use crate::profiles::ProfileKey;
use crate::service::ServiceError;

/// The file's format. Version 1 (0.1.x) has no environment and no host; it is read, and written
/// as this version on its next change.
const VERSION: u32 = 2;
const OLDEST_VERSION: u32 = 1;
/// The host of every sandbox while one process runs them all.
pub const LOCAL_HOST: &str = "local";
/// What a create or fork answers while its environment is being deleted, and after.
const ENVIRONMENT_DELETING: &str = "the environment is being deleted";
const ENVIRONMENT_DELETED: &str = "the environment was deleted";
/// How long a deleted environment takes no sandbox: past the life of every token issued before
/// its delete (300 s and 60 s of skew).
pub const CLOSED_FOR: Duration = Duration::from_secs(600);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Entry {
    pub account: String,
    #[serde(default = "default_environment")]
    pub environment: String,
    /// Where the sandbox runs.
    #[serde(default = "local_host")]
    pub host: String,
    /// The plan id of the caller that made it, for the checks no caller is in; empty in older
    /// files: the plan of its account in the config.
    #[serde(default)]
    pub plan: String,
    pub name: String,
    pub profile: ProfileKey,
    pub kept: bool,
    #[serde(rename = "created_at_ms", with = "unix_ms")]
    pub created_at: SystemTime,
    /// Kept in memory on each use; the file has it as of its last write.
    #[serde(rename = "last_used_ms", with = "unix_ms")]
    pub last_used: SystemTime,
    /// How long a temporary sandbox may stay unused.
    #[serde(rename = "idle_secs", with = "secs")]
    pub idle: Duration,
}

impl Entry {
    /// The save key of the sandbox's owner.
    pub fn owner_key(&self) -> String {
        caller::owner_key(&self.account, &self.environment)
    }
}

fn default_environment() -> String {
    DEFAULT_ENVIRONMENT.to_string()
}

fn local_host() -> String {
    LOCAL_HOST.to_string()
}

#[derive(Serialize, Deserialize)]
struct FileForm {
    version: u32,
    sandboxes: Vec<Entry>,
}

/// (account, environment, name).
type Key = (String, String, String);

struct Item {
    /// Unique in the process: an op that looked an entry up can tell it from a later one of the
    /// same name.
    id: u64,
    /// None while a create or fork holds the name.
    entry: Option<Entry>,
    /// A delete runs: lookups answer none, and the file still has it.
    deleting: bool,
    /// Calls on the sandbox now (`acquire`): an expiry leaves it.
    in_use: u32,
}

struct State {
    items: BTreeMap<Key, Item>,
    next_id: u64,
    /// Counts the changes the file must show.
    changes: u64,
    /// The environments marked by a delete: no name in them is reserved or committed.
    closing: Vec<Closed>,
}

/// An environment's delete mark.
struct Closed {
    account: String,
    environment: String,
    stage: Stage,
}

#[derive(Clone, Copy)]
enum Stage {
    /// A delete call runs.
    Running,
    /// The last call left sandboxes; a later one takes the mark again.
    Unfinished,
    /// The delete finished then; the mark goes `CLOSED_FOR` later.
    Finished(SystemTime),
}

impl Closed {
    fn of(&self, account: &str, environment: &str) -> bool {
        self.account == account && self.environment == environment
    }

    fn over(&self, now: SystemTime) -> bool {
        let done = |at: SystemTime| now.duration_since(at).is_ok_and(|d| d >= CLOSED_FOR);
        matches!(self.stage, Stage::Finished(at) if done(at))
    }
}

impl State {
    fn changed(&mut self) {
        self.changes += 1;
    }

    /// The environment's mark at `now`; the marks that are over go.
    fn mark(&mut self, account: &str, environment: &str, now: SystemTime) -> Option<&mut Closed> {
        self.closing.retain(|c| !c.over(now));
        self.closing.iter_mut().find(|c| c.of(account, environment))
    }

    /// `Busy` while the environment is marked.
    fn open(
        &mut self,
        account: &str,
        environment: &str,
        now: SystemTime,
    ) -> Result<(), ServiceError> {
        let why = match self.mark(account, environment, now).map(|c| c.stage) {
            None => return Ok(()),
            Some(Stage::Finished(_)) => ENVIRONMENT_DELETED,
            Some(Stage::Running | Stage::Unfinished) => ENVIRONMENT_DELETING,
        };
        Err(ServiceError::Busy(why.into()))
    }

    /// The items of the account's environment by name, also those reserved or being deleted.
    fn in_environment<'s>(
        &'s self,
        account: &'s str,
        environment: &'s str,
    ) -> impl Iterator<Item = (&'s str, &'s Item)> + 's {
        self.items
            .range(key(account, environment, "")..)
            .take_while(move |((a, e, _), _)| a == account && e == environment)
            .map(|((_, _, name), item)| (name.as_str(), item))
    }

    fn ready(&self, account: &str, environment: &str, name: &str) -> Option<&Item> {
        self.items
            .get(&key(account, environment, name))
            .filter(|i| i.entry.is_some() && !i.deleting)
    }
}

pub struct Registry {
    path: PathBuf,
    state: Mutex<State>,
    /// The `changes` the file holds. Taken before `state`, and held while the file is written, so
    /// writes are in order and a lookup never waits for the disk.
    written: Mutex<u64>,
    /// False when the file was there but unusable: it is never written over, and no name is
    /// reserved.
    writable: bool,
    /// Told when a delete ends (its entry goes, or the delete is cancelled).
    deleted: Condvar,
    /// The time of the environments' marks.
    clock: Arc<dyn Clock>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn key(account: &str, environment: &str, name: &str) -> Key {
    (
        account.to_string(),
        environment.to_string(),
        name.to_string(),
    )
}

/// A call's hold on an entry; while one is held, `begin_expire` leaves the entry.
pub struct InUse<'a> {
    registry: &'a Registry,
    key: Key,
    id: u64,
}

impl Drop for InUse<'_> {
    fn drop(&mut self) {
        let mut state = lock(&self.registry.state);
        if let Some(item) = state.items.get_mut(&self.key)
            && item.id == self.id
        {
            item.in_use = item.in_use.saturating_sub(1);
        }
    }
}

/// A delete call's hold on its environment's mark (`mark_environment`). Dropped unfinished, the
/// mark stays until a later call finishes.
pub struct EnvironmentMark<'a> {
    registry: &'a Registry,
    account: String,
    environment: String,
    finished: bool,
}

impl EnvironmentMark<'_> {
    /// The delete finished: the environment takes no sandbox for `CLOSED_FOR` from now.
    pub fn finish(mut self) {
        self.finished = true;
    }
}

impl Drop for EnvironmentMark<'_> {
    fn drop(&mut self) {
        let stage = match self.finished {
            true => Stage::Finished(self.registry.clock.now()),
            false => Stage::Unfinished,
        };
        let mut state = lock(&self.registry.state);
        let (account, environment) = (&self.account, &self.environment);
        if let Some(c) = state
            .closing
            .iter_mut()
            .find(|c| c.of(account, environment))
        {
            c.stage = stage;
        }
    }
}

/// A name held for a create or fork until `commit`; its drop frees an uncommitted name.
pub struct Reservation<'a> {
    registry: &'a Registry,
    account: String,
    environment: String,
    name: String,
    id: u64,
    done: bool,
}

impl Reservation<'_> {
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Makes the reserved name `entry` and writes the file. A failed write, or `Busy` while the
    /// environment is being deleted, leaves it reserved, so the caller can clean up before the
    /// name is free again.
    pub fn commit(&mut self, entry: Entry) -> Result<u64, ServiceError> {
        debug_assert_eq!(
            (&entry.account, &entry.environment, &entry.name),
            (&self.account, &self.environment, &self.name)
        );
        let k = key(&self.account, &self.environment, &self.name);
        {
            let now = self.registry.clock.now();
            let mut state = lock(&self.registry.state);
            state.open(&self.account, &self.environment, now)?;
            let Some(item) = state.items.get_mut(&k).filter(|i| i.id == self.id) else {
                return Err(ServiceError::Internal("a reservation was lost".into()));
            };
            item.entry = Some(entry);
            state.changed();
        }
        if let Err(e) = self.registry.persist() {
            let mut state = lock(&self.registry.state);
            if let Some(item) = state.items.get_mut(&k).filter(|i| i.id == self.id) {
                item.entry = None;
            }
            state.changed();
            return Err(e);
        }
        self.done = true;
        Ok(self.id)
    }
}

impl Drop for Reservation<'_> {
    fn drop(&mut self) {
        if self.done {
            return;
        }
        let mut state = lock(&self.registry.state);
        let k = key(&self.account, &self.environment, &self.name);
        if state
            .items
            .get(&k)
            .is_some_and(|i| i.id == self.id && i.entry.is_none())
        {
            state.items.remove(&k);
        }
    }
}

impl Registry {
    /// The registry in `path`; none there is an empty one. A file that cannot be read or parsed
    /// fails closed: it stays as it is, a copy goes to `<path>.bad-<unix seconds>`, no sandbox is
    /// found and none can be made until an operator fixes it.
    pub fn load(path: impl Into<PathBuf>) -> Registry {
        Registry::load_with_clock(path, Arc::new(SystemClock))
    }

    /// `load`, the environments' marks timed by `clock`.
    pub fn load_with_clock(path: impl Into<PathBuf>, clock: Arc<dyn Clock>) -> Registry {
        let path = path.into();
        let (entries, writable) = match read(&path) {
            Ok(entries) => (entries, true),
            Err(why) => {
                let stamp = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map_or(0, |d| d.as_secs());
                eprintln!(
                    "wasmkernel-server: the registry {} is unusable ({why}); {}; no sandbox is \
                     served or made until it is fixed",
                    path.display(),
                    match set_aside(&path, stamp) {
                        Ok(copy) => format!("a copy is in {}", copy.display()),
                        Err(e) => format!("no copy was made ({e})"),
                    }
                );
                (Vec::new(), false)
            }
        };
        let mut items = BTreeMap::new();
        let mut next_id = 0;
        for entry in entries {
            next_id += 1;
            let item = Item {
                id: next_id,
                entry: Some(entry.clone()),
                deleting: false,
                in_use: 0,
            };
            items.insert((entry.account, entry.environment, entry.name), item);
        }
        Registry {
            path,
            state: Mutex::new(State {
                items,
                next_id,
                changes: 0,
                closing: Vec::new(),
            }),
            written: Mutex::new(0),
            writable,
            deleted: Condvar::new(),
            clock,
        }
    }

    /// Whether the environment is marked: being deleted, left unfinished, or deleted less than
    /// `CLOSED_FOR` ago.
    pub fn closed(&self, account: &str, environment: &str) -> bool {
        let now = self.clock.now();
        lock(&self.state).mark(account, environment, now).is_some()
    }

    /// Holds `name` in the account's environment, or `NameTaken` when any entry, reservation or
    /// delete has it, `Busy` while the environment is marked (`closed`). An unusable file refuses
    /// at once, before anything starts.
    pub fn reserve(
        &self,
        account: &str,
        environment: &str,
        name: &str,
    ) -> Result<Reservation<'_>, ServiceError> {
        if !self.writable {
            return Err(self.unusable());
        }
        let now = self.clock.now();
        let mut state = lock(&self.state);
        state.open(account, environment, now)?;
        if state.items.contains_key(&key(account, environment, name)) {
            return Err(ServiceError::NameTaken(format!("the name {name} is taken")));
        }
        Ok(self.hold(&mut state, account, environment, name))
    }

    /// Holds a free name; while a delete has it, waits up to `wait` for the delete to end. None
    /// when another call holds the name, or the delete outlasts `wait`.
    pub fn reserve_after_delete(
        &self,
        account: &str,
        environment: &str,
        name: &str,
        wait: Duration,
    ) -> Option<Reservation<'_>> {
        let deadline = Instant::now() + wait;
        let k = key(account, environment, name);
        let mut state = lock(&self.state);
        loop {
            match state.items.get(&k) {
                None => return Some(self.hold(&mut state, account, environment, name)),
                Some(item) if item.deleting => {
                    let left = deadline.saturating_duration_since(Instant::now());
                    if left.is_zero() {
                        return None;
                    }
                    state = self
                        .deleted
                        .wait_timeout(state, left)
                        .map_or_else(|e| e.into_inner().0, |(s, _)| s);
                }
                Some(_) => return None,
            }
        }
    }

    fn hold(
        &self,
        state: &mut State,
        account: &str,
        environment: &str,
        name: &str,
    ) -> Reservation<'_> {
        state.next_id += 1;
        let id = state.next_id;
        state.items.insert(
            key(account, environment, name),
            Item {
                id,
                entry: None,
                deleting: false,
                in_use: 0,
            },
        );
        Reservation {
            registry: self,
            account: account.to_string(),
            environment: environment.to_string(),
            name: name.to_string(),
            id,
            done: false,
        }
    }

    /// Marks the environment as being deleted, so its reserves and commits answer `Busy`; also
    /// one marked by an earlier call. `Busy` while another delete call of it runs. An unusable
    /// file refuses, as its entries were never read.
    pub fn mark_environment(
        &self,
        account: &str,
        environment: &str,
    ) -> Result<EnvironmentMark<'_>, ServiceError> {
        if !self.writable {
            return Err(self.unusable());
        }
        let now = self.clock.now();
        let mut state = lock(&self.state);
        match state.mark(account, environment, now) {
            Some(c) if matches!(c.stage, Stage::Running) => {
                return Err(ServiceError::Busy(ENVIRONMENT_DELETING.into()));
            }
            Some(c) => c.stage = Stage::Running,
            None => state.closing.push(Closed {
                account: account.to_string(),
                environment: environment.to_string(),
                stage: Stage::Running,
            }),
        }
        Ok(EnvironmentMark {
            registry: self,
            account: account.to_string(),
            environment: environment.to_string(),
            finished: false,
        })
    }

    /// The names of the environment's entries, also those being deleted, once none is being
    /// deleted or `wait` has passed.
    pub fn left_in(&self, account: &str, environment: &str, wait: Duration) -> Vec<String> {
        let deadline = Instant::now() + wait;
        let mut state = lock(&self.state);
        loop {
            let entries: Vec<(&str, bool)> = state
                .in_environment(account, environment)
                .filter(|(_, i)| i.entry.is_some())
                .map(|(name, i)| (name, i.deleting))
                .collect();
            let left = deadline.saturating_duration_since(Instant::now());
            if left.is_zero() || !entries.iter().any(|(_, deleting)| *deleting) {
                return entries.into_iter().map(|(n, _)| n.to_string()).collect();
            }
            state = self
                .deleted
                .wait_timeout(state, left)
                .map_or_else(|e| e.into_inner().0, |(s, _)| s);
        }
    }

    /// The entry and its id; none while it is reserved or being deleted.
    pub fn get(&self, account: &str, environment: &str, name: &str) -> Option<(u64, Entry)> {
        let state = lock(&self.state);
        let item = state.ready(account, environment, name)?;
        Some((item.id, item.entry.clone()?))
    }

    /// The entry, its id and a hold on it for a call; none while it is reserved or being deleted.
    pub fn acquire(
        &self,
        account: &str,
        environment: &str,
        name: &str,
    ) -> Option<(u64, Entry, InUse<'_>)> {
        let mut state = lock(&self.state);
        let k = key(account, environment, name);
        let item = state
            .items
            .get_mut(&k)
            .filter(|i| i.entry.is_some() && !i.deleting)?;
        let (id, entry) = (item.id, item.entry.clone()?);
        item.in_use += 1;
        let hold = InUse {
            registry: self,
            key: k,
            id,
        };
        Some((id, entry, hold))
    }

    /// Whether the entry `id` is still there and not being deleted.
    pub fn current(&self, account: &str, environment: &str, name: &str, id: u64) -> bool {
        lock(&self.state)
            .ready(account, environment, name)
            .is_some_and(|i| i.id == id)
    }

    /// The account's entries in every environment, by environment and name: what its caps count.
    pub fn of(&self, account: &str) -> Vec<Entry> {
        let state = lock(&self.state);
        let from = key(account, "", "");
        state
            .items
            .range(from..)
            .take_while(|((a, _, _), _)| a == account)
            .filter(|(_, i)| !i.deleting)
            .filter_map(|(_, i)| i.entry.clone())
            .collect()
    }

    /// The entries of the account's environment by name.
    pub fn of_environment(&self, account: &str, environment: &str) -> Vec<Entry> {
        lock(&self.state)
            .in_environment(account, environment)
            .filter(|(_, i)| !i.deleting)
            .filter_map(|(_, i)| i.entry.clone())
            .collect()
    }

    /// Every entry with its id, but those reserved or being deleted.
    pub fn ready(&self) -> Vec<(u64, Entry)> {
        lock(&self.state)
            .items
            .values()
            .filter(|i| !i.deleting)
            .filter_map(|i| Some((i.id, i.entry.clone()?)))
            .collect()
    }

    /// Every entry, also those being deleted.
    pub fn entries(&self) -> Vec<Entry> {
        lock(&self.state)
            .items
            .values()
            .filter_map(|i| i.entry.clone())
            .collect()
    }

    /// Notes a use in memory only.
    pub fn touch(&self, account: &str, environment: &str, name: &str, id: u64, at: SystemTime) {
        let mut state = lock(&self.state);
        if let Some(item) = state.items.get_mut(&key(account, environment, name))
            && item.id == id
            && let Some(entry) = &mut item.entry
        {
            entry.last_used = entry.last_used.max(at);
        }
    }

    /// Sets the kept flag of entry `id` and writes the file; a failed write sets it back.
    pub fn set_kept(
        &self,
        account: &str,
        environment: &str,
        name: &str,
        id: u64,
        kept: bool,
    ) -> Result<(), ServiceError> {
        let k = key(account, environment, name);
        let before = {
            let mut state = lock(&self.state);
            let entry = state
                .items
                .get_mut(&k)
                .filter(|i| i.id == id && !i.deleting)
                .and_then(|i| i.entry.as_mut())
                .ok_or_else(|| ServiceError::NotFound(format!("no sandbox {name}")))?;
            let before = entry.kept;
            entry.kept = kept;
            state.changed();
            before
        };
        self.persist().inspect_err(|_| {
            let mut state = lock(&self.state);
            if let Some(entry) = state
                .items
                .get_mut(&k)
                .filter(|i| i.id == id)
                .and_then(|i| i.entry.as_mut())
            {
                entry.kept = before;
            }
            state.changed();
        })
    }

    /// Marks the entry as being deleted, so lookups no longer find it; with `id`, only that one.
    /// None when there is no such entry or a delete has it.
    pub fn begin_delete(
        &self,
        account: &str,
        environment: &str,
        name: &str,
        id: Option<u64>,
    ) -> Option<(u64, Entry)> {
        let mut state = lock(&self.state);
        let item = state.items.get_mut(&key(account, environment, name))?;
        if item.deleting || id.is_some_and(|id| id != item.id) {
            return None;
        }
        let entry = item.entry.clone()?;
        item.deleting = true;
        Some((item.id, entry))
    }

    /// Marks the entry `id` as being deleted when no call holds it and `expired` says so of it as
    /// it is now.
    pub fn begin_expire(
        &self,
        account: &str,
        environment: &str,
        name: &str,
        id: u64,
        expired: impl FnOnce(&Entry) -> bool,
    ) -> Option<Entry> {
        let mut state = lock(&self.state);
        let item = state.items.get_mut(&key(account, environment, name))?;
        if item.id != id || item.deleting || item.in_use > 0 {
            return None;
        }
        let entry = item.entry.clone().filter(|e| expired(e))?;
        item.deleting = true;
        Some(entry)
    }

    /// Ends a delete that failed: the entry is found again.
    pub fn cancel_delete(&self, account: &str, environment: &str, name: &str, id: u64) {
        let mut state = lock(&self.state);
        if let Some(item) = state.items.get_mut(&key(account, environment, name))
            && item.id == id
        {
            item.deleting = false;
        }
        drop(state);
        self.deleted.notify_all();
    }

    /// Removes the entry `id` and writes the file.
    pub fn remove(
        &self,
        account: &str,
        environment: &str,
        name: &str,
        id: u64,
    ) -> Result<(), ServiceError> {
        {
            let mut state = lock(&self.state);
            let k = key(account, environment, name);
            if !state.items.get(&k).is_some_and(|i| i.id == id) {
                return Ok(());
            }
            state.items.remove(&k);
            state.changed();
        }
        self.deleted.notify_all();
        self.persist()
    }

    fn unusable(&self) -> ServiceError {
        ServiceError::Internal(format!(
            "the registry {} was unusable at start and is not written",
            self.path.display()
        ))
    }

    /// Writes the entries, unless a later write has them already.
    fn persist(&self) -> Result<(), ServiceError> {
        if !self.writable {
            return Err(self.unusable());
        }
        let mut written = lock(&self.written);
        let (changes, bytes) = {
            let state = lock(&self.state);
            let file = FileForm {
                version: VERSION,
                sandboxes: state
                    .items
                    .values()
                    .filter_map(|i| i.entry.clone())
                    .collect(),
            };
            let bytes = serde_json::to_vec_pretty(&file)
                .map_err(|e| ServiceError::Internal(format!("the registry: {e}")))?;
            (state.changes, bytes)
        };
        if *written >= changes {
            return Ok(());
        }
        write_atomic(&self.path, &bytes).map_err(|e| {
            ServiceError::Internal(format!("cannot write {}: {e}", self.path.display()))
        })?;
        *written = changes;
        Ok(())
    }
}

/// Copies the file to `<path>.bad-<stamp>`, or to `<path>.bad-<stamp>-<n>` when an earlier copy
/// has that name: none is written over.
fn set_aside(path: &Path, stamp: u64) -> io::Result<PathBuf> {
    let bytes = fs::read(path)?;
    let mut n = 0u32;
    loop {
        let aside = match n {
            0 => format!("{}.bad-{stamp}", path.display()),
            n => format!("{}.bad-{stamp}-{n}", path.display()),
        };
        match OpenOptions::new().write(true).create_new(true).open(&aside) {
            Ok(mut file) => {
                file.write_all(&bytes)?;
                file.sync_all()?;
                return Ok(PathBuf::from(aside));
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => n += 1,
            Err(e) => return Err(e),
        }
    }
}

/// The file's entries; a missing file has none.
fn read(path: &Path) -> Result<Vec<Entry>, String> {
    let bytes = match fs::read(path) {
        Ok(b) => b,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(e.to_string()),
    };
    let file: FileForm = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    if !(OLDEST_VERSION..=VERSION).contains(&file.version) {
        return Err(format!(
            "version {} is not {OLDEST_VERSION} to {VERSION}",
            file.version
        ));
    }
    Ok(file.sandboxes)
}

/// The bytes reach the disk under a temporary name, then a rename puts them in place and a sync
/// of the folder keeps the rename.
pub(crate) fn write_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let dir = path
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(dir)?;
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let tmp = path.with_file_name(format!(".{name}.tmp"));
    let written = (|| {
        let mut file = File::create(&tmp)?;
        file.write_all(bytes)?;
        file.sync_all()?;
        drop(file);
        fs::rename(&tmp, path)?;
        File::open(dir)?.sync_all()
    })();
    if written.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    written
}

/// A time as whole milliseconds since 1970.
mod unix_ms {
    use serde::{Deserialize, Deserializer, Serializer};
    use std::time::{Duration, SystemTime, UNIX_EPOCH};

    pub fn serialize<S: Serializer>(t: &SystemTime, s: S) -> Result<S::Ok, S::Error> {
        let ms = t
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| u64::try_from(d.as_millis()).unwrap_or(u64::MAX));
        s.serialize_u64(ms)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<SystemTime, D::Error> {
        Ok(UNIX_EPOCH + Duration::from_millis(u64::deserialize(d)?))
    }
}

/// A duration as whole seconds.
mod secs {
    use serde::{Deserialize, Deserializer, Serializer};
    use std::time::Duration;

    pub fn serialize<S: Serializer>(d: &Duration, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_u64(d.as_secs())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Duration, D::Error> {
        Ok(Duration::from_secs(u64::deserialize(d)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::caller::DEFAULT_ENVIRONMENT;
    use crate::clock::ManualClock;
    use crate::profiles::CpuEngine;

    const D: &str = DEFAULT_ENVIRONMENT;

    struct Tmp(PathBuf);

    impl Tmp {
        fn new(tag: &str) -> Tmp {
            let d = std::env::temp_dir().join(format!("wks-registry-{}-{tag}", std::process::id()));
            let _ = fs::remove_dir_all(&d);
            fs::create_dir_all(&d).unwrap();
            Tmp(d)
        }
    }

    impl Drop for Tmp {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn entry(account: &str, name: &str) -> Entry {
        entry_in(account, DEFAULT_ENVIRONMENT, name)
    }

    fn entry_in(account: &str, environment: &str, name: &str) -> Entry {
        let at = UNIX_EPOCH + Duration::from_millis(1_766_000_000_123);
        Entry {
            account: account.into(),
            environment: environment.into(),
            host: LOCAL_HOST.into(),
            plan: String::new(),
            name: name.into(),
            profile: ProfileKey {
                template: "minimal".into(),
                cpus: 2,
                memory_mib: 512,
                disk_mib: 1024,
                kernel_set: "q".into(),
                cpu_engine: CpuEngine::Default,
            },
            kept: false,
            created_at: at,
            last_used: at,
            idle: Duration::from_secs(1800),
        }
    }

    #[test]
    fn a_name_is_reserved_once_and_freed_when_not_committed() {
        let t = Tmp::new("reserve");
        let reg = Registry::load(t.0.join("registry.json"));
        let r = reg.reserve("a", D, "x").unwrap();
        assert!(matches!(
            reg.reserve("a", D, "x"),
            Err(ServiceError::NameTaken(_))
        ));
        // Another account's name is its own; a reservation is not found by lookups.
        drop(reg.reserve("b", D, "x").unwrap());
        assert!(reg.get("a", D, "x").is_none());
        assert!(reg.of("a").is_empty());
        drop(r);
        let mut r = reg.reserve("a", D, "x").unwrap();
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        assert_eq!(reg.get("a", D, "x").unwrap(), (id, entry("a", "x")));
        assert!(reg.get("b", D, "x").is_none());
        assert!(matches!(
            reg.reserve("a", D, "x"),
            Err(ServiceError::NameTaken(_))
        ));
    }

    #[test]
    fn every_change_is_in_the_file_and_load_reads_it_back() {
        let t = Tmp::new("file");
        let path = t.0.join("registry.json");
        let reg = Registry::load(&path);
        assert!(!path.exists());
        let mut ids = Vec::new();
        for name in ["b", "a"] {
            let mut r = reg.reserve("acct", D, name).unwrap();
            ids.push(r.commit(entry("acct", name)).unwrap());
        }
        reg.set_kept("acct", D, "b", ids[0], true).unwrap();
        let mut r = reg.reserve("other", D, "c").unwrap();
        let c = r.commit(entry("other", "c")).unwrap();
        drop(r);
        reg.remove("other", D, "c", c).unwrap();
        // Only the file and no temporary beside it.
        let files: Vec<_> = fs::read_dir(&t.0)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        assert_eq!(files, ["registry.json"]);

        let again = Registry::load(&path);
        let mut kept = entry("acct", "b");
        kept.kept = true;
        assert_eq!(again.of("acct"), [entry("acct", "a"), kept]);
        assert!(again.of("other").is_empty());
        let text = fs::read_to_string(&path).unwrap();
        assert!(text.contains("\"created_at_ms\": 1766000000123"), "{text}");
        assert!(text.contains("\"idle_secs\": 1800"), "{text}");
        assert!(text.contains("\"cpu_engine\": \"default\""), "{text}");
    }

    #[test]
    fn a_deleting_entry_is_not_found_and_a_cancel_brings_it_back() {
        let t = Tmp::new("delete");
        let reg = Registry::load(t.0.join("registry.json"));
        let mut r = reg.reserve("a", D, "x").unwrap();
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        assert!(reg.begin_delete("a", D, "x", Some(id + 1)).is_none());
        assert_eq!(reg.begin_delete("a", D, "x", None).unwrap().0, id);
        assert!(reg.begin_delete("a", D, "x", None).is_none());
        assert!(reg.get("a", D, "x").is_none() && !reg.current("a", D, "x", id));
        assert!(reg.of("a").is_empty());
        // The name stays taken until the entry goes.
        assert!(matches!(
            reg.reserve("a", D, "x"),
            Err(ServiceError::NameTaken(_))
        ));
        reg.cancel_delete("a", D, "x", id);
        assert!(reg.current("a", D, "x", id));
        reg.begin_delete("a", D, "x", Some(id)).unwrap();
        reg.remove("a", D, "x", id).unwrap();
        assert!(reg.reserve("a", D, "x").is_ok());
    }

    #[test]
    fn a_name_being_deleted_is_held_once_the_delete_ends() {
        let t = Tmp::new("after-delete");
        let reg = Registry::load(t.0.join("registry.json"));
        let wait = Duration::from_secs(5);
        // Free: held at once. Held by an entry or a reservation: none.
        assert!(reg.reserve_after_delete("a", D, "free", wait).is_some());
        let mut r = reg.reserve("a", D, "x").unwrap();
        assert!(reg.reserve_after_delete("a", D, "x", wait).is_none());
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        assert!(reg.reserve_after_delete("a", D, "x", wait).is_none());
        // Being deleted: it waits for the delete's end.
        reg.begin_delete("a", D, "x", Some(id)).unwrap();
        let short = Duration::from_millis(50);
        assert!(reg.reserve_after_delete("a", D, "x", short).is_none());
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(100));
                reg.remove("a", D, "x", id).unwrap();
            });
            let hold = reg.reserve_after_delete("a", D, "x", wait);
            assert!(hold.is_some());
            assert!(matches!(
                reg.reserve("a", D, "x"),
                Err(ServiceError::NameTaken(_))
            ));
        });
        // A cancelled delete gives the name back to its entry.
        let mut r = reg.reserve("a", D, "y").unwrap();
        let y = r.commit(entry("a", "y")).unwrap();
        drop(r);
        reg.begin_delete("a", D, "y", Some(y)).unwrap();
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(100));
                reg.cancel_delete("a", D, "y", y);
            });
            assert!(reg.reserve_after_delete("a", D, "y", wait).is_none());
        });
        assert!(reg.current("a", D, "y", y));
    }

    #[test]
    fn an_entry_in_use_is_not_expired() {
        let t = Tmp::new("expire");
        let reg = Registry::load(t.0.join("registry.json"));
        let mut r = reg.reserve("a", D, "x").unwrap();
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        let (got, _, hold) = reg.acquire("a", D, "x").unwrap();
        assert_eq!(got, id);
        assert!(reg.begin_expire("a", D, "x", id, |_| true).is_none());
        drop(hold);
        assert!(reg.begin_expire("a", D, "x", id, |_| false).is_none());
        assert!(reg.begin_expire("a", D, "x", id + 1, |_| true).is_none());
        let gone = reg.begin_expire("a", D, "x", id, |_| true);
        assert_eq!(gone, Some(entry("a", "x")));
        assert!(reg.acquire("a", D, "x").is_none() && reg.ready().is_empty());
        // Still in the file until its removal.
        assert_eq!(reg.entries().len(), 1);
    }

    #[test]
    fn an_unusable_file_fails_closed_and_is_copied_aside() {
        let t = Tmp::new("bad");
        let path = t.0.join("registry.json");
        fs::write(&path, b"{ not json").unwrap();
        let reg = Registry::load(&path);
        assert!(reg.entries().is_empty());
        // Nothing is made, and the file stays as it is for the operator.
        assert!(matches!(
            reg.reserve("a", D, "x"),
            Err(ServiceError::Internal(_))
        ));
        // Nor is an environment deleted, which would look done with its entries unread.
        let marked = reg.mark_environment("a", "x").err();
        assert!(
            matches!(marked, Some(ServiceError::Internal(_))),
            "{marked:?}"
        );
        assert!(!reg.closed("a", "x"));
        assert_eq!(fs::read(&path).unwrap(), b"{ not json");
        let again = Registry::load(&path);
        assert!(again.reserve("a", D, "x").is_err());
        let aside: Vec<_> = fs::read_dir(&t.0)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .filter(|n| n.starts_with("registry.json.bad-"))
            .collect();
        assert_eq!(aside.len(), 2, "{aside:?}");
        for a in &aside {
            assert_eq!(fs::read(t.0.join(a)).unwrap(), b"{ not json");
        }
    }

    #[test]
    fn a_copy_aside_in_the_same_second_takes_a_new_name() {
        let t = Tmp::new("aside");
        let path = t.0.join("registry.json");
        fs::write(&path, b"one").unwrap();
        let first = set_aside(&path, 42).unwrap();
        fs::write(&path, b"two").unwrap();
        let second = set_aside(&path, 42).unwrap();
        assert_eq!(first, t.0.join("registry.json.bad-42"));
        assert_eq!(second, t.0.join("registry.json.bad-42-1"));
        assert_eq!(fs::read(&first).unwrap(), b"one");
        assert_eq!(fs::read(&second).unwrap(), b"two");
    }

    #[test]
    fn a_failed_write_keeps_the_name_reserved_and_the_old_flag() {
        let t = Tmp::new("fail");
        // A folder where the file must go: every write fails.
        let path = t.0.join("registry.json");
        let reg = Registry::load(&path);
        let mut r = reg.reserve("a", D, "x").unwrap();
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        fs::remove_file(&path).unwrap();
        fs::create_dir(&path).unwrap();
        assert!(matches!(
            reg.set_kept("a", D, "x", id, true),
            Err(ServiceError::Internal(_))
        ));
        assert!(!reg.get("a", D, "x").unwrap().1.kept);
        let mut r = reg.reserve("a", D, "y").unwrap();
        assert!(matches!(
            r.commit(entry("a", "y")),
            Err(ServiceError::Internal(_))
        ));
        assert!(reg.get("a", D, "y").is_none());
        assert!(matches!(
            reg.reserve("a", D, "y"),
            Err(ServiceError::NameTaken(_))
        ));
        drop(r);
        assert!(reg.reserve("a", D, "y").is_ok());
    }

    #[test]
    fn a_name_is_its_own_in_each_environment() {
        let t = Tmp::new("environments");
        let reg = Registry::load(t.0.join("registry.json"));
        let mut ids = Vec::new();
        for env in ["x", "y"] {
            let mut r = reg.reserve("a", env, "same").unwrap();
            ids.push(r.commit(entry_in("a", env, "same")).unwrap());
        }
        assert_ne!(ids[0], ids[1]);
        assert!(matches!(
            reg.reserve("a", "x", "same"),
            Err(ServiceError::NameTaken(_))
        ));
        let x = entry_in("a", "x", "same");
        assert_eq!(reg.get("a", "x", "same").unwrap(), (ids[0], x.clone()));
        assert_eq!(reg.get("a", "y", "same").unwrap().0, ids[1]);
        assert!(reg.get("a", D, "same").is_none());
        // Caps see the whole account; a list sees one environment.
        let y = entry_in("a", "y", "same");
        assert_eq!(reg.of("a"), [x, y.clone()]);
        assert_eq!(reg.of_environment("a", "y"), [y]);
        assert!(reg.of_environment("a", D).is_empty());
        assert!(reg.of("b").is_empty());
        // A delete in one environment leaves the other.
        reg.begin_delete("a", "x", "same", None).unwrap();
        reg.remove("a", "x", "same", ids[0]).unwrap();
        assert!(reg.get("a", "x", "same").is_none());
        assert_eq!(reg.get("a", "y", "same").unwrap().0, ids[1]);
    }

    #[test]
    fn an_environment_being_deleted_takes_no_new_name() {
        let t = Tmp::new("env-mark");
        let reg = Registry::load(t.0.join("registry.json"));
        let busy = Some(ServiceError::Busy(
            "the environment is being deleted".into(),
        ));
        // A create that reserved before the mark cannot commit under it.
        let mut early = reg.reserve("a", "x", "early").unwrap();
        let mark = reg.mark_environment("a", "x").unwrap();
        assert_eq!(reg.reserve("a", "x", "late").err(), busy);
        assert_eq!(early.commit(entry_in("a", "x", "early")).err(), busy);
        assert_eq!(reg.mark_environment("a", "x").err(), busy);
        drop(early);
        assert!(reg.of_environment("a", "x").is_empty());
        // Another environment, and another account's x, take names.
        drop(reg.reserve("a", "y", "n").unwrap());
        drop(reg.reserve("b", "x", "n").unwrap());
        // An unfinished delete keeps the mark; a later delete call takes it again.
        drop(mark);
        assert_eq!(reg.reserve("a", "x", "late").err(), busy);
        assert!(reg.closed("a", "x"));
        reg.mark_environment("a", "x").unwrap().finish();
        assert!(reg.reserve("a", "x", "late").is_err());
    }

    #[test]
    fn a_deleted_environment_stays_closed_for_ten_minutes() {
        let t = Tmp::new("env-closed");
        let clock = Arc::new(ManualClock::default());
        let reg = Registry::load_with_clock(t.0.join("registry.json"), clock.clone());
        let deleted = Some(ServiceError::Busy("the environment was deleted".into()));
        let deleting = Some(ServiceError::Busy(
            "the environment is being deleted".into(),
        ));
        assert_eq!(CLOSED_FOR, Duration::from_secs(600));
        let mut early = reg.reserve("a", "x", "early").unwrap();
        reg.mark_environment("a", "x").unwrap().finish();
        // A create that reserved before the delete cannot commit after it either.
        assert_eq!(early.commit(entry_in("a", "x", "early")).err(), deleted);
        drop(early);
        assert_eq!(reg.reserve("a", "x", "n").err(), deleted);
        assert!(reg.closed("a", "x") && !reg.closed("a", "y"));
        // A second delete within the window marks it again and starts the window anew.
        clock.advance(CLOSED_FOR / 2);
        let again = reg.mark_environment("a", "x").unwrap();
        assert_eq!(reg.reserve("a", "x", "n").err(), deleting);
        again.finish();
        clock.advance(CLOSED_FOR - Duration::from_secs(1));
        assert_eq!(reg.reserve("a", "x", "n").err(), deleted);
        clock.advance(Duration::from_secs(1));
        assert!(!reg.closed("a", "x"));
        let mut r = reg.reserve("a", "x", "n").unwrap();
        r.commit(entry_in("a", "x", "n")).unwrap();
    }

    #[test]
    fn left_in_waits_for_the_deletes_in_the_environment() {
        let t = Tmp::new("left-in");
        let reg = Registry::load(t.0.join("registry.json"));
        let mut ids = Vec::new();
        for (env, name) in [("x", "p"), ("x", "q"), ("y", "r")] {
            let mut r = reg.reserve("a", env, name).unwrap();
            ids.push(r.commit(entry_in("a", env, name)).unwrap());
        }
        // A reservation is no entry.
        let _held = reg.reserve("a", "x", "held").unwrap();
        reg.begin_delete("a", "x", "q", Some(ids[1])).unwrap();
        let short = Duration::from_millis(50);
        assert_eq!(reg.left_in("a", "x", short), ["p", "q"]);
        let wait = Duration::from_secs(5);
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(100));
                reg.remove("a", "x", "q", ids[1]).unwrap();
            });
            assert_eq!(reg.left_in("a", "x", wait), ["p"]);
        });
        // A cancelled delete leaves its entry.
        reg.begin_delete("a", "x", "p", Some(ids[0])).unwrap();
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(100));
                reg.cancel_delete("a", "x", "p", ids[0]);
            });
            assert_eq!(reg.left_in("a", "x", wait), ["p"]);
        });
        assert_eq!(reg.left_in("a", "z", short), Vec::<String>::new());
    }

    #[test]
    fn a_version_1_file_loads_into_default_and_is_written_as_version_2() {
        let t = Tmp::new("v1");
        let path = t.0.join("registry.json");
        // The form 0.1.x wrote: no environment, no host.
        let v1 = r#"{"version": 1, "sandboxes": [{"account": "acct", "name": "k",
            "profile": {"template": "minimal", "cpus": 2, "memory_mib": 512, "disk_mib": 1024,
            "kernel_set": "q", "cpu_engine": "default"}, "kept": true,
            "created_at_ms": 1766000000123, "last_used_ms": 1766000000123, "idle_secs": 1800}]}"#;
        fs::write(&path, v1).unwrap();
        let reg = Registry::load(&path);
        let mut kept = entry("acct", "k");
        kept.kept = true;
        let (id, got) = reg.get("acct", D, "k").unwrap();
        assert_eq!(got, kept);
        assert_eq!(
            (
                got.environment.as_str(),
                got.host.as_str(),
                got.plan.as_str()
            ),
            ("default", "local", "")
        );
        // A load writes nothing; the next change writes version 2.
        assert_eq!(fs::read_to_string(&path).unwrap(), v1);
        reg.set_kept("acct", D, "k", id, true).unwrap();
        let file: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        assert_eq!(file["version"], 2);
        let e = &file["sandboxes"][0];
        assert_eq!(
            (&e["environment"], &e["host"]),
            (&"default".into(), &"local".into())
        );
        assert_eq!(Registry::load(&path).of("acct"), [kept]);
    }

    #[test]
    fn a_file_of_a_later_version_fails_closed() {
        let t = Tmp::new("v3");
        let path = t.0.join("registry.json");
        fs::write(&path, br#"{"version": 3, "sandboxes": []}"#).unwrap();
        let reg = Registry::load(&path);
        assert!(matches!(
            reg.reserve("a", D, "x"),
            Err(ServiceError::Internal(_))
        ));
        assert_eq!(
            fs::read(&path).unwrap(),
            br#"{"version": 3, "sandboxes": []}"#
        );
    }
}
