// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The registry: for each (account, name), the profile its sandbox runs in, whether it is kept,
//! and its times. It is the only map from a name to a profile. `registry.json` holds it across
//! restarts; every change to it is written through a temporary file, a sync and a rename.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use crate::profiles::ProfileKey;
use crate::service::ServiceError;

/// The file's format.
const VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Entry {
    pub account: String,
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

#[derive(Serialize, Deserialize)]
struct FileForm {
    version: u32,
    sandboxes: Vec<Entry>,
}

type Key = (String, String);

struct Item {
    /// Unique in the process: an op that looked an entry up can tell it from a later one of the
    /// same name.
    id: u64,
    /// None while a create or fork holds the name.
    entry: Option<Entry>,
    /// A delete runs: lookups answer none, and the file still has it.
    deleting: bool,
}

struct State {
    items: BTreeMap<Key, Item>,
    next_id: u64,
    /// Counts the changes the file must show.
    changes: u64,
}

impl State {
    fn changed(&mut self) {
        self.changes += 1;
    }

    fn ready(&self, account: &str, name: &str) -> Option<&Item> {
        self.items
            .get(&(account.to_string(), name.to_string()))
            .filter(|i| i.entry.is_some() && !i.deleting)
    }
}

pub struct Registry {
    path: PathBuf,
    state: Mutex<State>,
    /// The `changes` the file holds. Taken before `state`, and held while the file is written, so
    /// writes are in order and a lookup never waits for the disk.
    written: Mutex<u64>,
    /// False when an unreadable file could not be set aside: it is never written over.
    writable: bool,
    /// Told when a delete ends (its entry goes, or the delete is cancelled).
    deleted: Condvar,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn key(account: &str, name: &str) -> Key {
    (account.to_string(), name.to_string())
}

/// A name held for a create or fork until `commit`; its drop frees an uncommitted name.
pub struct Reservation<'a> {
    registry: &'a Registry,
    account: String,
    name: String,
    id: u64,
    done: bool,
}

impl Reservation<'_> {
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Makes the reserved name `entry` and writes the file. A failed write leaves it reserved,
    /// so the caller can clean up before the name is free again.
    pub fn commit(&mut self, entry: Entry) -> Result<u64, ServiceError> {
        debug_assert_eq!((&entry.account, &entry.name), (&self.account, &self.name));
        let k = key(&self.account, &self.name);
        {
            let mut state = lock(&self.registry.state);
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
        let k = key(&self.account, &self.name);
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
    /// is renamed to `<path>.bad-<unix seconds>` and the registry starts empty.
    pub fn load(path: impl Into<PathBuf>) -> Registry {
        let path = path.into();
        let (entries, writable) = match read(&path) {
            Ok(entries) => (entries, true),
            Err(why) => {
                let stamp = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map_or(0, |d| d.as_secs());
                let aside = PathBuf::from(format!("{}.bad-{stamp}", path.display()));
                let moved = fs::rename(&path, &aside);
                eprintln!(
                    "wasmkernel-server: the registry {} is unusable ({why}); {}",
                    path.display(),
                    match &moved {
                        Ok(()) => format!("kept as {}, starting empty", aside.display()),
                        Err(e) => format!("it could not be set aside ({e}): no change is written"),
                    }
                );
                (Vec::new(), moved.is_ok())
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
            };
            items.insert((entry.account, entry.name), item);
        }
        Registry {
            path,
            state: Mutex::new(State {
                items,
                next_id,
                changes: 0,
            }),
            written: Mutex::new(0),
            writable,
            deleted: Condvar::new(),
        }
    }

    /// Holds `name` for the account, or `NameTaken` when any entry, reservation or delete has it.
    pub fn reserve(&self, account: &str, name: &str) -> Result<Reservation<'_>, ServiceError> {
        let mut state = lock(&self.state);
        if state.items.contains_key(&key(account, name)) {
            return Err(ServiceError::NameTaken(format!("the name {name} is taken")));
        }
        Ok(self.hold(&mut state, account, name))
    }

    /// Holds a free name; while a delete has it, waits up to `wait` for the delete to end. None
    /// when another call holds the name, or the delete outlasts `wait`.
    pub fn reserve_after_delete(
        &self,
        account: &str,
        name: &str,
        wait: Duration,
    ) -> Option<Reservation<'_>> {
        let deadline = Instant::now() + wait;
        let k = key(account, name);
        let mut state = lock(&self.state);
        loop {
            match state.items.get(&k) {
                None => return Some(self.hold(&mut state, account, name)),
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

    fn hold(&self, state: &mut State, account: &str, name: &str) -> Reservation<'_> {
        state.next_id += 1;
        let id = state.next_id;
        state.items.insert(
            key(account, name),
            Item {
                id,
                entry: None,
                deleting: false,
            },
        );
        Reservation {
            registry: self,
            account: account.to_string(),
            name: name.to_string(),
            id,
            done: false,
        }
    }

    /// The entry and its id; none while it is reserved or being deleted.
    pub fn get(&self, account: &str, name: &str) -> Option<(u64, Entry)> {
        let state = lock(&self.state);
        let item = state.ready(account, name)?;
        Some((item.id, item.entry.clone()?))
    }

    /// Whether the entry `id` is still there and not being deleted.
    pub fn current(&self, account: &str, name: &str, id: u64) -> bool {
        lock(&self.state)
            .ready(account, name)
            .is_some_and(|i| i.id == id)
    }

    /// The account's entries by name.
    pub fn of(&self, account: &str) -> Vec<Entry> {
        let state = lock(&self.state);
        let from = (account.to_string(), String::new());
        state
            .items
            .range(from..)
            .take_while(|((a, _), _)| a == account)
            .filter(|(_, i)| !i.deleting)
            .filter_map(|(_, i)| i.entry.clone())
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
    pub fn touch(&self, account: &str, name: &str, id: u64, at: SystemTime) {
        let mut state = lock(&self.state);
        if let Some(item) = state.items.get_mut(&key(account, name))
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
        name: &str,
        id: u64,
        kept: bool,
    ) -> Result<(), ServiceError> {
        let k = key(account, name);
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
    pub fn begin_delete(&self, account: &str, name: &str, id: Option<u64>) -> Option<(u64, Entry)> {
        let mut state = lock(&self.state);
        let item = state.items.get_mut(&key(account, name))?;
        if item.deleting || id.is_some_and(|id| id != item.id) {
            return None;
        }
        let entry = item.entry.clone()?;
        item.deleting = true;
        Some((item.id, entry))
    }

    /// Ends a delete that failed: the entry is found again.
    pub fn cancel_delete(&self, account: &str, name: &str, id: u64) {
        let mut state = lock(&self.state);
        if let Some(item) = state.items.get_mut(&key(account, name))
            && item.id == id
        {
            item.deleting = false;
        }
        drop(state);
        self.deleted.notify_all();
    }

    /// Removes the entry `id` and writes the file.
    pub fn remove(&self, account: &str, name: &str, id: u64) -> Result<(), ServiceError> {
        {
            let mut state = lock(&self.state);
            let k = key(account, name);
            if !state.items.get(&k).is_some_and(|i| i.id == id) {
                return Ok(());
            }
            state.items.remove(&k);
            state.changed();
        }
        self.deleted.notify_all();
        self.persist()
    }

    /// Writes the entries, unless a later write has them already.
    fn persist(&self) -> Result<(), ServiceError> {
        if !self.writable {
            return Err(ServiceError::Internal(format!(
                "the registry {} was unusable and is not written",
                self.path.display()
            )));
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

/// The file's entries; a missing file has none.
fn read(path: &Path) -> Result<Vec<Entry>, String> {
    let bytes = match fs::read(path) {
        Ok(b) => b,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(e.to_string()),
    };
    let file: FileForm = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    if file.version != VERSION {
        return Err(format!("version {} is not {VERSION}", file.version));
    }
    Ok(file.sandboxes)
}

/// The bytes reach the disk under a temporary name, then a rename puts them in place and a sync
/// of the folder keeps the rename.
fn write_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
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
    use crate::profiles::CpuEngine;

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
        let at = UNIX_EPOCH + Duration::from_millis(1_766_000_000_123);
        Entry {
            account: account.into(),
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
        let r = reg.reserve("a", "x").unwrap();
        assert!(matches!(
            reg.reserve("a", "x"),
            Err(ServiceError::NameTaken(_))
        ));
        // Another account's name is its own; a reservation is not found by lookups.
        drop(reg.reserve("b", "x").unwrap());
        assert!(reg.get("a", "x").is_none());
        assert!(reg.of("a").is_empty());
        drop(r);
        let mut r = reg.reserve("a", "x").unwrap();
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        assert_eq!(reg.get("a", "x").unwrap(), (id, entry("a", "x")));
        assert!(reg.get("b", "x").is_none());
        assert!(matches!(
            reg.reserve("a", "x"),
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
            let mut r = reg.reserve("acct", name).unwrap();
            ids.push(r.commit(entry("acct", name)).unwrap());
        }
        reg.set_kept("acct", "b", ids[0], true).unwrap();
        let mut r = reg.reserve("other", "c").unwrap();
        let c = r.commit(entry("other", "c")).unwrap();
        drop(r);
        reg.remove("other", "c", c).unwrap();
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
        let mut r = reg.reserve("a", "x").unwrap();
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        assert!(reg.begin_delete("a", "x", Some(id + 1)).is_none());
        assert_eq!(reg.begin_delete("a", "x", None).unwrap().0, id);
        assert!(reg.begin_delete("a", "x", None).is_none());
        assert!(reg.get("a", "x").is_none() && !reg.current("a", "x", id));
        assert!(reg.of("a").is_empty());
        // The name stays taken until the entry goes.
        assert!(matches!(
            reg.reserve("a", "x"),
            Err(ServiceError::NameTaken(_))
        ));
        reg.cancel_delete("a", "x", id);
        assert!(reg.current("a", "x", id));
        reg.begin_delete("a", "x", Some(id)).unwrap();
        reg.remove("a", "x", id).unwrap();
        assert!(reg.reserve("a", "x").is_ok());
    }

    #[test]
    fn a_name_being_deleted_is_held_once_the_delete_ends() {
        let t = Tmp::new("after-delete");
        let reg = Registry::load(t.0.join("registry.json"));
        let wait = Duration::from_secs(5);
        // Free: held at once. Held by an entry or a reservation: none.
        assert!(reg.reserve_after_delete("a", "free", wait).is_some());
        let mut r = reg.reserve("a", "x").unwrap();
        assert!(reg.reserve_after_delete("a", "x", wait).is_none());
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        assert!(reg.reserve_after_delete("a", "x", wait).is_none());
        // Being deleted: it waits for the delete's end.
        reg.begin_delete("a", "x", Some(id)).unwrap();
        let short = Duration::from_millis(50);
        assert!(reg.reserve_after_delete("a", "x", short).is_none());
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(100));
                reg.remove("a", "x", id).unwrap();
            });
            let hold = reg.reserve_after_delete("a", "x", wait);
            assert!(hold.is_some());
            assert!(matches!(
                reg.reserve("a", "x"),
                Err(ServiceError::NameTaken(_))
            ));
        });
        // A cancelled delete gives the name back to its entry.
        let mut r = reg.reserve("a", "y").unwrap();
        let y = r.commit(entry("a", "y")).unwrap();
        drop(r);
        reg.begin_delete("a", "y", Some(y)).unwrap();
        std::thread::scope(|s| {
            s.spawn(|| {
                std::thread::sleep(Duration::from_millis(100));
                reg.cancel_delete("a", "y", y);
            });
            assert!(reg.reserve_after_delete("a", "y", wait).is_none());
        });
        assert!(reg.current("a", "y", y));
    }

    #[test]
    fn an_unusable_file_is_set_aside_and_the_registry_starts_empty() {
        let t = Tmp::new("bad");
        let path = t.0.join("registry.json");
        fs::write(&path, b"{ not json").unwrap();
        let reg = Registry::load(&path);
        assert!(reg.entries().is_empty());
        let aside: Vec<_> = fs::read_dir(&t.0)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .filter(|n| n.starts_with("registry.json.bad-"))
            .collect();
        assert_eq!(aside.len(), 1);
        assert_eq!(fs::read(t.0.join(&aside[0])).unwrap(), b"{ not json");
        let mut r = reg.reserve("a", "x").unwrap();
        r.commit(entry("a", "x")).unwrap();
        assert_eq!(Registry::load(&path).entries().len(), 1);
    }

    #[test]
    fn a_failed_write_keeps_the_name_reserved_and_the_old_flag() {
        let t = Tmp::new("fail");
        // A folder where the file must go: every write fails.
        let path = t.0.join("registry.json");
        let reg = Registry::load(&path);
        let mut r = reg.reserve("a", "x").unwrap();
        let id = r.commit(entry("a", "x")).unwrap();
        drop(r);
        fs::remove_file(&path).unwrap();
        fs::create_dir(&path).unwrap();
        assert!(matches!(
            reg.set_kept("a", "x", id, true),
            Err(ServiceError::Internal(_))
        ));
        assert!(!reg.get("a", "x").unwrap().1.kept);
        let mut r = reg.reserve("a", "y").unwrap();
        assert!(matches!(
            r.commit(entry("a", "y")),
            Err(ServiceError::Internal(_))
        ));
        assert!(reg.get("a", "y").is_none());
        assert!(matches!(
            reg.reserve("a", "y"),
            Err(ServiceError::NameTaken(_))
        ));
        drop(r);
        assert!(reg.reserve("a", "y").is_ok());
    }
}
