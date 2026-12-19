// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Saved states on disk: the layout under `save_dir`, the keys and the files (§6.10).
//!
//! `v1/base/<key>.kwsnap.zst` and `.json`; `v1/w/<okey>/_workload.json`;
//! `v1/w/<okey>/<sandbox>.kwsnap.zst` and `.json`. The layout is part 1's, byte for byte.
//! With data disks, each with its sidecar `<disk>.kwsnap`: the base's `v1/base/<key>.kwdisk`,
//! a running sandbox's `v1/live/<okey>/<sandbox>.<n>.kwdisk`, and a saved one's
//! `v1/w/<okey>/<sandbox>.<n>.kwdisk`, which its `.json` records under `data_disks`.

use std::fs::File;
use std::io::{self, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use wasmkernel::{DiskState, KernelSet, Snapshot};

use crate::OwnerSpec;
use crate::config::Config;
use crate::disk::{self, FailHook};
use crate::error::Error;

/// The file format number of every sidecar.
pub(crate) const FORMAT: u32 = 1;
/// The zstd level of every saved file.
pub(crate) const ZSTD_LEVEL: i32 = 3;

/// The owner's labels, for operators; a sandbox name never starts with `_`, so no sidecar is it.
const MARKER: &str = "_workload.json";
const SNAPSHOT_SUFFIX: &str = ".kwsnap.zst";
const DISK_SUFFIX: &str = ".kwdisk";
/// The sidecar key of a saved state's data disks, newest first.
const DATA_DISKS: &str = "data_disks";

/// Makes the next snapshot write of a save with a data disk into a folder fail before its
/// rename (`testing::FAIL_BEFORE_COMMIT`).
pub static FAIL_BEFORE_COMMIT: FailHook = FailHook::new();
/// Makes the next snapshot write of a save with a data disk into a folder answer an error after
/// its rename, the commit (`testing::FAIL_AFTER_COMMIT`).
pub static FAIL_AFTER_COMMIT: FailHook = FailHook::new();

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The first 32 hex digits of SHA-256 of the save key.
pub(crate) fn okey(save_key: &str) -> String {
    let digest = Sha256::digest(save_key.as_bytes());
    hex(digest.as_slice()).chars().take(32).collect()
}

/// Where files go, under `save_dir`.
#[derive(Debug, Clone)]
pub(crate) struct Paths {
    root: PathBuf,
}

impl Paths {
    pub(crate) fn new(root: &Path) -> Paths {
        Paths {
            root: root.to_path_buf(),
        }
    }

    pub(crate) fn base(&self, key: &str) -> PathBuf {
        self.root
            .join("v1")
            .join("base")
            .join(format!("{key}{SNAPSHOT_SUFFIX}"))
    }

    /// The base's data disk; its sidecar is `<file>.kwsnap`.
    pub(crate) fn base_disk(&self, key: &str) -> PathBuf {
        self.root
            .join("v1")
            .join("base")
            .join(format!("{key}{DISK_SUFFIX}"))
    }

    /// A running sandbox's data disk; `n` is unique to the start, so two machines never share a
    /// path, also when a name is reopened while the old machine still stops.
    pub(crate) fn live_disk(&self, okey: &str, name: &str, n: u64) -> PathBuf {
        self.root
            .join("v1")
            .join("live")
            .join(okey)
            .join(format!("{name}.{n}{DISK_SUFFIX}"))
    }

    /// A new live disk's path for a start of `name`, its folder made: no other start of this
    /// process has had it.
    pub(crate) fn new_live_disk(&self, okey: &str, name: &str) -> io::Result<PathBuf> {
        static STARTS: AtomicU64 = AtomicU64::new(0);
        let n = STARTS.fetch_add(1, Ordering::Relaxed);
        let file = self.live_disk(okey, name, n);
        if let Some(dir) = file.parent() {
            std::fs::create_dir_all(dir)?;
        }
        disk::remove(&file);
        Ok(file)
    }

    /// The saved disk `file` in the owner's folder.
    pub(crate) fn saved_disk(&self, okey: &str, file: &str) -> PathBuf {
        self.owner_dir(okey).join(file)
    }

    /// A path for a new saved disk of `name` that no file has, `<name>.<n>.kwdisk`. The saves of
    /// one name run one at a time (its op), so none takes it between the look and the write.
    pub(crate) fn new_saved_disk(&self, okey: &str, name: &str) -> PathBuf {
        let now = SystemTime::now().duration_since(UNIX_EPOCH);
        let mut n = now.map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
        loop {
            let file = self.saved_disk(okey, &format!("{name}.{n}{DISK_SUFFIX}"));
            if !disk::taken(&file) {
                return file;
            }
            n = n.wrapping_add(1);
        }
    }

    /// Removes every live disk a process left: no live sandbox outlives its process. Only the
    /// live folder; the base and the saved states stay.
    pub(crate) fn clear_live(&self) {
        let live = self.root.join("v1").join("live");
        if let Err(e) = std::fs::remove_dir_all(&live)
            && e.kind() != io::ErrorKind::NotFound
        {
            tracing::warn!("the live disks in {} were not removed: {e}", live.display());
        }
    }

    pub(crate) fn owner_dir(&self, okey: &str) -> PathBuf {
        self.root.join("v1").join("w").join(okey)
    }

    pub(crate) fn snapshot(&self, okey: &str, name: &str) -> PathBuf {
        self.owner_dir(okey)
            .join(format!("{name}{SNAPSHOT_SUFFIX}"))
    }
}

/// `<file>.kwsnap.zst` -> `<file>.json`.
pub(crate) fn sidecar(snapshot: &Path) -> PathBuf {
    let text = snapshot.to_string_lossy();
    PathBuf::from(format!(
        "{}.json",
        text.strip_suffix(SNAPSHOT_SUFFIX).unwrap_or(&text)
    ))
}

/// Writes through a temporary file and a rename, so a failure keeps the old file. Each write has
/// its own temporary name: two sandboxes of one owner write the marker at once.
fn write_json(path: &Path, value: &Value) -> io::Result<()> {
    write_json_as(path, value, false)
}

/// `write_json`; `synced`: the file reaches the host's storage before its rename, and the rename
/// before the return (a folder sync), so a later rename cannot be kept without it.
fn write_json_as(path: &Path, value: &Value, synced: bool) -> io::Result<()> {
    static N: AtomicU64 = AtomicU64::new(0);
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let n = N.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_file_name(format!(".{name}.{}.{n}.tmp", std::process::id()));
    let text = serde_json::to_vec_pretty(value).map_err(io::Error::other)?;
    let written = (|| {
        let mut file = File::create(&tmp)?;
        file.write_all(&text)?;
        if synced {
            file.sync_all()?;
        }
        drop(file);
        std::fs::rename(&tmp, path)?;
        match path.parent().filter(|_| synced) {
            Some(dir) if !dir.as_os_str().is_empty() => File::open(dir)?.sync_all(),
            _ => Ok(()),
        }
    })();
    if written.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    written
}

/// A sidecar's object; None when it is missing or not a JSON object.
fn read_meta(path: &Path) -> Option<Map<String, Value>> {
    let text = std::fs::read(path).ok()?;
    match serde_json::from_slice(&text).ok()? {
        Value::Object(meta) => Some(meta),
        _ => None,
    }
}

/// True for `<name>.<n>.kwdisk`, a saved disk of the sandbox `name`. A name may hold dots, so `n`
/// is all digits: no other sandbox's disk reads as one of `name`'s.
fn is_saved_disk(name: &str, file: &str) -> bool {
    file.strip_prefix(name)
        .and_then(|rest| rest.strip_prefix('.'))
        .and_then(|rest| rest.strip_suffix(DISK_SUFFIX))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// A saved disk as its saved state's sidecar records it: the file in the owner's folder, and the
/// state the snapshot recorded for the disk it is a copy of.
#[derive(Debug, Clone, PartialEq)]
struct SavedDisk {
    file: String,
    identity: String,
    generation: u64,
    stamp: Option<String>,
}

impl SavedDisk {
    /// The disk at `path`, a copy of the one the snapshot recorded as `state`.
    fn new(path: &Path, state: &DiskState) -> SavedDisk {
        SavedDisk {
            file: path
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned(),
            identity: state.identity.clone(),
            generation: state.generation,
            stamp: state.stamp.clone(),
        }
    }

    fn to_json(&self) -> Value {
        json!({
            "file": self.file,
            "identity": self.identity,
            "generation": self.generation,
            "stamp": self.stamp,
        })
    }

    /// An entry of `name`'s record; None for anything else, so a sidecar names no other file.
    fn from_json(name: &str, v: &Value) -> Option<SavedDisk> {
        let file = v.get("file")?.as_str()?;
        if !is_saved_disk(name, file) {
            return None;
        }
        let stamp = match v.get("stamp")? {
            Value::Null => None,
            Value::String(s) => Some(s.clone()),
            _ => return None,
        };
        Some(SavedDisk {
            file: file.to_string(),
            identity: v.get("identity")?.as_str()?.to_string(),
            generation: v.get("generation")?.as_u64()?,
            stamp,
        })
    }

    /// True when the snapshot recorded this disk's state among its `disks`.
    fn pairs_with(&self, disks: &[DiskState]) -> bool {
        disks.iter().any(|d| {
            d.identity == self.identity && d.generation == self.generation && d.stamp == self.stamp
        })
    }
}

/// The saved disks a sidecar records for `name`, newest first.
fn recorded(meta: &Map<String, Value>, name: &str) -> Vec<SavedDisk> {
    let Some(list) = meta.get(DATA_DISKS).and_then(Value::as_array) else {
        return Vec::new();
    };
    list.iter()
        .filter_map(|v| SavedDisk::from_json(name, v))
        .collect()
}

/// The first of `recorded` that the snapshot recorded among its `disks` and that is `there`.
fn paired<'a>(
    recorded: &'a [SavedDisk],
    disks: &[DiskState],
    there: impl Fn(&SavedDisk) -> bool,
) -> Option<&'a SavedDisk> {
    recorded.iter().find(|d| d.pairs_with(disks) && there(d))
}

/// The state `snap` recorded for the disk at `file`, found by its file name (unique to its start).
pub(crate) fn disk_state<'a>(snap: &'a Snapshot, file: &Path) -> Option<&'a DiskState> {
    let want = file.file_name()?;
    snap.disks()
        .iter()
        .find(|d| Path::new(&d.name).file_name() == Some(want))
}

/// The saved disk that the saved state of `name` restores with: the one its sidecar records for
/// a disk state `snap` recorded. A save writes that record before its snapshot's rename, so it
/// names the disk of whichever snapshot is in place.
pub(crate) fn saved_disk(
    paths: &Paths,
    okey: &str,
    name: &str,
    snap: &Snapshot,
) -> Result<PathBuf, Error> {
    let meta = read_meta(&sidecar(&paths.snapshot(okey, name)));
    let recorded = meta.map(|m| recorded(&m, name)).unwrap_or_default();
    paired(&recorded, snap.disks(), |d| {
        disk::exists(&paths.saved_disk(okey, &d.file))
    })
    .map(|d| paths.saved_disk(okey, &d.file))
    .ok_or_else(|| Error::RestoreFailed(format!("the saved disk of {name} is missing")))
}

/// Removes the saved disks of `name` in `dir` but `keep`: the ones earlier saves left, also those
/// a crash left before their record.
fn remove_other_disks(dir: &Path, name: &str, keep: &str) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let Ok(file) = entry.file_name().into_string() else {
            continue;
        };
        let image = file.strip_suffix(".kwsnap").unwrap_or(&file);
        if image != keep && is_saved_disk(name, image) {
            disk::remove(&dir.join(image));
        }
    }
}

/// `t` as `YYYY-MM-DDTHH:MM:SSZ`, in UTC; a time before 1970 is the epoch.
pub(crate) fn rfc3339_utc(t: SystemTime) -> String {
    let secs = t.duration_since(UNIX_EPOCH).unwrap_or_default().as_secs();
    let (days, rest) = (secs / 86_400, secs % 86_400);
    // Days since 1970-01-01 to a civil date (Hinnant's algorithm, March-based years).
    let z = days + 719_468;
    let era = z / 146_097;
    let doe = z % 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + u64::from(month <= 2);
    let (h, m, s) = (rest / 3_600, rest % 3_600 / 60, rest % 60);
    format!("{year:04}-{month:02}-{day:02}T{h:02}:{m:02}:{s:02}Z")
}

/// The snapshot (zstd, atomic) and then its sidecar; the size on disk.
fn write_pair(path: &Path, snap: &Snapshot, meta: impl FnOnce(u64) -> Value) -> io::Result<u64> {
    let stored = snap.write_file_zstd(path, ZSTD_LEVEL)?;
    write_json(&sidecar(path), &meta(stored))?;
    Ok(stored)
}

/// The new saved disk of a save: in place at `file`, a copy of the disk the snapshot recorded as
/// `state`. `undo` takes it away again; the save calls it only when nothing was committed.
pub(crate) struct NewDisk<'a> {
    pub(crate) file: &'a Path,
    pub(crate) state: &'a DiskState,
    pub(crate) undo: &'a dyn Fn(),
}

/// Saves a sandbox's state; the size on disk. A failure keeps the previous file. `disk`: the new
/// saved disk. With one, once the snapshot's rename has committed the save nothing takes the new
/// disk or the sidecar away: a later failure is a warning, and the save is Ok.
#[allow(clippy::too_many_arguments)]
pub(crate) fn write_saved(
    paths: &Paths,
    owner: &OwnerSpec,
    name: &str,
    cfg: &Config,
    set: &KernelSet,
    snap: &Snapshot,
    forked_from: Option<&str>,
    disk: Option<NewDisk<'_>>,
) -> io::Result<u64> {
    let key = okey(&owner.save_key);
    let dir = paths.owner_dir(&key);
    let labels: Map<String, Value> = owner
        .labels
        .iter()
        .map(|(k, v)| (k.clone(), Value::String(v.clone())))
        .collect();
    let marker = dir.join(MARKER);
    let prepared = std::fs::create_dir_all(&dir).and_then(|()| match marker.exists() {
        true => Ok(()),
        false => write_json(&marker, &Value::Object(labels.clone())),
    });
    if let Err(e) = prepared {
        if let Some(disk) = &disk {
            (disk.undo)();
        }
        return Err(e);
    }
    let raw = snap.encoded_len();
    let meta = |stored, disks: &[SavedDisk]| {
        let mut meta = saved_meta(labels, name, cfg, set, raw, stored, forked_from);
        if let Value::Object(fields) = &mut meta
            && !disks.is_empty()
        {
            let list = disks.iter().map(SavedDisk::to_json).collect();
            fields.insert(DATA_DISKS.into(), Value::Array(list));
        }
        meta
    };
    let path = paths.snapshot(&key, name);
    match disk {
        None => write_pair(&path, snap, |stored| meta(stored, &[])),
        Some(disk) => commit_with_disk(&path, name, snap, &disk, &cfg.log_prefix, meta),
    }
}

/// A file's device, inode and length; None when there is none.
fn file_id(path: &Path) -> io::Result<Option<(u64, u64, u64)>> {
    match std::fs::symlink_metadata(path) {
        Ok(m) => Ok(Some((m.dev(), m.ino(), m.len()))),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// Whether a snapshot write that answered an error had made its rename.
#[derive(Debug, PartialEq)]
enum Commit {
    No,
    /// Yes, and the new file's length.
    Yes(u64),
    /// Its file cannot be looked at.
    Unknown,
}

/// The commit of a write that failed, from the file at its path before the write (device and
/// inode) and now. The rename puts a new file there, never the one that was: a file that
/// changed, or one that is new, was committed.
fn commit_after_error(
    before: Option<(u64, u64)>,
    now: io::Result<Option<(u64, u64, u64)>>,
) -> Commit {
    match now {
        Err(_) => Commit::Unknown,
        Ok(None) => Commit::No,
        Ok(Some((dev, ino, _))) if before == Some((dev, ino)) => Commit::No,
        Ok(Some((_, _, len))) => Commit::Yes(len),
    }
}

/// The snapshot's write, with the test hooks before and after its rename.
fn write_snapshot(path: &Path, snap: &Snapshot) -> io::Result<u64> {
    if FAIL_BEFORE_COMMIT.fires(path) {
        return Err(io::Error::other(
            "a test hook failed the write before its rename",
        ));
    }
    let stored = snap.write_file_zstd(path, ZSTD_LEVEL)?;
    if FAIL_AFTER_COMMIT.fires(path) {
        return Err(io::Error::other(
            "a test hook failed the write after its rename",
        ));
    }
    Ok(stored)
}

/// Saves `snap` with its new disk, in place. First the sidecar, synced: the new disk ahead of
/// the ones it named, so the snapshot in place, old or new, finds its own disk there. Then the
/// snapshot's atomic rename: the commit. Then the sidecar, synced, names the new disk alone, and
/// the older disks go. Before the commit a failure undoes the new disk; after it, a failure
/// only warns. A failed write whose rename cannot be told keeps every file: each snapshot still
/// finds its own disk.
fn commit_with_disk(
    path: &Path,
    name: &str,
    snap: &Snapshot,
    disk: &NewDisk<'_>,
    prefix: &str,
    meta: impl FnOnce(u64, &[SavedDisk]) -> Value,
) -> io::Result<u64> {
    let json = sidecar(path);
    let old = read_meta(&json);
    let new = SavedDisk::new(disk.file, disk.state);
    let mut disks = vec![new.clone()];
    if let Some(old) = &old {
        disks.extend(
            recorded(old, name)
                .into_iter()
                .filter(|d| d.file != new.file),
        );
    }
    let mut pending = old.clone().unwrap_or_default();
    let list = disks.iter().map(SavedDisk::to_json).collect();
    pending.insert(DATA_DISKS.into(), Value::Array(list));
    // Not committed: the old snapshot finds its own entry; a first save had no sidecar.
    let undo = |e: io::Error| {
        (disk.undo)();
        if old.is_none() {
            let _ = std::fs::remove_file(&json);
        }
        Err(e)
    };
    let before = disk::sync(disk.file)
        .and_then(|()| write_json_as(&json, &Value::Object(pending), true))
        .and_then(|()| file_id(path));
    let before = match before {
        Ok(id) => id.map(|(dev, ino, _)| (dev, ino)),
        Err(e) => return undo(e),
    };
    let stored = match write_snapshot(path, snap) {
        Ok(stored) => stored,
        Err(e) => match commit_after_error(before, file_id(path)) {
            Commit::No => return undo(e),
            Commit::Unknown => {
                return Err(io::Error::new(
                    e.kind(),
                    format!("{e}; whether the save was committed is unknown, so its files stay"),
                ));
            }
            Commit::Yes(stored) => {
                tracing::warn!(
                    "{prefix}: the save of {name} was committed, then its write failed: {e}"
                );
                stored
            }
        },
    };
    // Committed: what follows cannot undo it. The sidecar is now the only record of the disk.
    if let Err(e) = write_json_as(&json, &meta(stored, std::slice::from_ref(&new)), true) {
        tracing::warn!(
            "{prefix}: the sidecar {} was not rewritten after the save: {e}",
            json.display()
        );
    }
    if let Some(dir) = path.parent() {
        remove_other_disks(dir, name, &new.file);
    }
    Ok(stored)
}

/// A sandbox sidecar: the owner's labels, then the fixed keys; its data disks go in after.
fn saved_meta(
    labels: Map<String, Value>,
    name: &str,
    cfg: &Config,
    set: &KernelSet,
    raw: u64,
    stored: u64,
    forked_from: Option<&str>,
) -> Value {
    // The labels come first, so a label named like a fixed key cannot replace it; `forked_from`
    // and the data disks are read back at a restore, so no label stands in for them.
    let mut meta = labels;
    meta.remove("forked_from");
    meta.remove(DATA_DISKS);
    let fixed = json!({
        "format": FORMAT,
        "sandbox": name,
        "kernel_sha256": set.kernel_sha256(),
        "image_sha256": set.image_sha256(),
        "cpus": cfg.cpus,
        "memory_mib": cfg.memory_mib,
        "saved_at": rfc3339_utc(SystemTime::now()),
        "raw_bytes": raw,
        "stored_bytes": stored,
    });
    if let Value::Object(fixed) = fixed {
        meta.extend(fixed);
    }
    if let Some(parent) = forked_from {
        meta.insert("forked_from".into(), Value::String(parent.into()));
    }
    Value::Object(meta)
}

/// Saves the base under its key.
pub(crate) fn write_base(
    paths: &Paths,
    key: &str,
    cfg: &Config,
    set: &KernelSet,
    snap: &Snapshot,
) -> io::Result<u64> {
    let path = paths.base(key);
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir)?;
    }
    write_pair(&path, snap, |stored| {
        json!({
            "format": FORMAT,
            "kernel_sha256": set.kernel_sha256(),
            "image_sha256": set.image_sha256(),
            "cpus": cfg.cpus,
            "memory_mib": cfg.memory_mib,
            "prepare": cfg.prepare,
            "saved_at": rfc3339_utc(SystemTime::now()),
            "raw_bytes": snap.encoded_len(),
            "stored_bytes": stored,
        })
    })
}

/// A saved or base file; a file that does not decode is `RestoreFailed`.
pub(crate) fn read_saved(path: &Path) -> Result<Snapshot, Error> {
    Snapshot::read_file(path).map_err(|e| Error::RestoreFailed(e.to_string()))
}

/// The `forked_from` of a saved file's sidecar; None without the key or a readable sidecar.
pub(crate) fn forked_from(snapshot: &Path) -> Option<String> {
    let text = std::fs::read(sidecar(snapshot)).ok()?;
    let meta: Value = serde_json::from_slice(&text).ok()?;
    meta.get("forked_from")?.as_str().map(String::from)
}

pub(crate) fn saved_bytes(paths: &Paths, okey: &str, name: &str) -> Option<u64> {
    std::fs::metadata(paths.snapshot(okey, name))
        .ok()
        .filter(|m| m.is_file())
        .map(|m| m.len())
}

/// The names with a saved file, sorted.
pub(crate) fn saved_names(paths: &Paths, okey: &str) -> Vec<String> {
    let Ok(entries) = std::fs::read_dir(paths.owner_dir(okey)) else {
        return Vec::new();
    };
    let mut names: Vec<String> = entries
        .filter_map(Result::ok)
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|f| !f.starts_with('.'))
        .filter_map(|f| f.strip_suffix(SNAPSHOT_SUFFIX).map(str::to_string))
        .collect();
    names.sort();
    names
}

/// Removes the saved state of `name`: its snapshot, the data disks its sidecar records, then the
/// sidecar. A snapshot already gone is `NoSavedState`, and its recorded disks still go.
pub(crate) fn delete_saved(paths: &Paths, okey: &str, name: &str) -> Result<(), Error> {
    let path = paths.snapshot(okey, name);
    let json = sidecar(&path);
    let disks = read_meta(&json)
        .map(|m| recorded(&m, name))
        .unwrap_or_default();
    let gone = match std::fs::remove_file(&path) {
        Ok(()) => false,
        Err(e) if e.kind() == io::ErrorKind::NotFound => true,
        Err(e) => return Err(Error::Other(format!("the delete failed: {e}"))),
    };
    for d in &disks {
        disk::remove(&paths.saved_disk(okey, &d.file));
    }
    // Last: a delete cut short still finds the disks through it. Without a snapshot and with no
    // disk recorded, it stays, as it did before data disks.
    if !gone || !disks.is_empty() {
        let _ = std::fs::remove_file(&json);
    }
    match gone {
        true => Err(Error::NoSavedState),
        false => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn okey_is_32_hex_of_the_save_key() {
        let full = hex(Sha256::digest(b"default\ndev").as_slice());
        let key = okey("default\ndev");
        assert_eq!(key.len(), 32);
        assert_eq!(key, full[..32]);
        assert_ne!(okey("default\ndev"), okey("defaul\nt\ndev"));
        assert_ne!(okey("a\nb"), okey("b\na"));
    }

    #[test]
    fn rfc3339_is_utc_seconds() {
        let day = Duration::from_secs(86_400);
        assert_eq!(rfc3339_utc(UNIX_EPOCH), "1970-01-01T00:00:00Z");
        assert_eq!(rfc3339_utc(UNIX_EPOCH + day), "1970-01-02T00:00:00Z");
        // 2024-02-29 12:34:56 UTC, a leap day.
        let t = UNIX_EPOCH + Duration::from_secs(1_709_210_096);
        assert_eq!(rfc3339_utc(t), "2024-02-29T12:34:56Z");
        // 2000-03-01 00:00:00 UTC, after a century leap year's February.
        let t = UNIX_EPOCH + Duration::from_secs(951_868_800);
        assert_eq!(rfc3339_utc(t), "2000-03-01T00:00:00Z");
    }

    #[test]
    fn writes_of_one_json_file_at_once_all_succeed() {
        let dir = std::env::temp_dir().join(format!("wks-json-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let marker = dir.join(MARKER);
        std::thread::scope(|s| {
            for n in 0..8 {
                let marker = &marker;
                s.spawn(move || {
                    for _ in 0..50 {
                        write_json(marker, &json!({ "n": n })).unwrap();
                    }
                });
            }
        });
        let text = std::fs::read(&marker).unwrap();
        let meta: Value = serde_json::from_slice(&text).unwrap();
        assert!(meta.get("n").is_some(), "{meta}");
        let left: Vec<_> = std::fs::read_dir(&dir).unwrap().collect();
        assert_eq!(left.len(), 1, "temporary files left: {left:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn forked_from_is_read_back_from_the_sidecar() {
        let dir = std::env::temp_dir().join(format!("wks-store-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let snap = dir.join("b.kwsnap.zst");
        assert_eq!(forked_from(&snap), None);
        let pairs = [
            (json!({"sandbox": "b", "forked_from": "a"}), Some("a")),
            (json!({"sandbox": "b"}), None),
            (json!({"forked_from": 7}), None),
        ];
        for (meta, want) in pairs {
            write_json(&sidecar(&snap), &meta).unwrap();
            assert_eq!(forked_from(&snap).as_deref(), want, "{meta}");
        }
        std::fs::write(sidecar(&snap), b"not json").unwrap();
        assert_eq!(forked_from(&snap), None);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_label_never_stands_in_for_the_fork_parent() {
        let dir = std::env::temp_dir().join(format!("wks-meta-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (k, i) = (dir.join("k.wasm"), dir.join("i.erofs"));
        std::fs::write(&k, b"k").unwrap();
        std::fs::write(&i, b"i").unwrap();
        let set = KernelSet::new(&k, &"a".repeat(64), &i, &"b".repeat(64)).unwrap();
        let labels: Map<String, Value> = [
            ("forked_from", "x"),
            ("sandbox", "y"),
            ("team", "t"),
            (DATA_DISKS, "z"),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), Value::String(v.into())))
        .collect();
        let cfg = Config::default();
        let meta = saved_meta(labels.clone(), "b", &cfg, &set, 10, 5, None);
        assert_eq!(
            (&meta["sandbox"], &meta["team"]),
            (&json!("b"), &json!("t"))
        );
        assert_eq!(meta.get(DATA_DISKS), None, "{meta}");
        let snap = dir.join("b.kwsnap.zst");
        write_json(&sidecar(&snap), &meta).unwrap();
        assert_eq!(forked_from(&snap), None, "{meta}");
        let meta = saved_meta(labels, "b", &cfg, &set, 10, 5, Some("a"));
        write_json(&sidecar(&snap), &meta).unwrap();
        assert_eq!(forked_from(&snap).as_deref(), Some("a"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    fn state(identity: &str, generation: u64, stamp: &str) -> DiskState {
        DiskState {
            name: "/s/v1/live/w/a.7.kwdisk".into(),
            identity: identity.into(),
            generation,
            stamp: Some(stamp.into()),
        }
    }

    #[test]
    fn a_write_that_failed_is_committed_when_its_file_changed() {
        let gone = || Err(io::Error::other("cannot look"));
        assert_eq!(
            commit_after_error(Some((1, 2)), Ok(Some((1, 2, 9)))),
            Commit::No
        );
        assert_eq!(commit_after_error(None, Ok(None)), Commit::No);
        assert_eq!(
            commit_after_error(Some((1, 2)), Ok(Some((1, 3, 9)))),
            Commit::Yes(9)
        );
        assert_eq!(
            commit_after_error(None, Ok(Some((1, 3, 9)))),
            Commit::Yes(9)
        );
        assert_eq!(commit_after_error(Some((1, 2)), gone()), Commit::Unknown);
        let d = std::env::temp_dir().join(format!("wks-fileid-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let (f, tmp) = (d.join("s"), d.join("t"));
        assert_eq!(file_id(&f).unwrap(), None);
        std::fs::write(&f, b"old").unwrap();
        let before = file_id(&f).unwrap().map(|(dev, ino, _)| (dev, ino));
        assert_eq!(commit_after_error(before, file_id(&f)), Commit::No);
        std::fs::write(&tmp, b"new!").unwrap();
        std::fs::rename(&tmp, &f).unwrap();
        assert_eq!(commit_after_error(before, file_id(&f)), Commit::Yes(4));
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn saved_disk_names_are_read_strictly() {
        for (name, file, want) in [
            ("a", "a.17.kwdisk", true),
            ("a", "a.kwdisk", false),
            ("a", "a..kwdisk", false),
            ("a", "a.1x.kwdisk", false),
            ("a", "a.1.7.kwdisk", false),
            ("a", "a.17.kwdisk.kwsnap", false),
            ("a", "../a.17.kwdisk", false),
            ("a.1", "a.1.7.kwdisk", true),
            ("a.1", "a.17.kwdisk", false),
            ("a", "b.17.kwdisk", false),
        ] {
            assert_eq!(is_saved_disk(name, file), want, "{name} {file}");
        }
    }

    #[test]
    fn a_snapshot_pairs_with_the_disk_it_recorded() {
        let old = state("file uid=u size=1", 2, "mtime=2");
        let new = state("file uid=u size=1", 3, "mtime=3");
        let distro = DiskState {
            name: "i.erofs".into(),
            identity: "image".into(),
            generation: 0,
            stamp: None,
        };
        // A save cut short before its commit: the record names the new disk first.
        let record = [
            SavedDisk::new(Path::new("a.30.kwdisk"), &new),
            SavedDisk::new(Path::new("a.20.kwdisk"), &old),
        ];
        let all = |_: &SavedDisk| true;
        let pick = |disks: &[DiskState]| paired(&record, disks, all).map(|d| d.file.clone());
        assert_eq!(
            pick(&[distro.clone(), old.clone()]).as_deref(),
            Some("a.20.kwdisk")
        );
        assert_eq!(
            pick(&[distro.clone(), new.clone()]).as_deref(),
            Some("a.30.kwdisk")
        );
        // A sibling's disk: the same uid and generation, another stamp.
        let sibling = state("file uid=u size=1", 3, "mtime=4");
        assert_eq!(pick(&[distro.clone(), sibling]), None);
        // Equal states (nothing written between two saves): a missing first entry is passed over.
        let same = [
            SavedDisk::new(Path::new("a.30.kwdisk"), &old),
            SavedDisk::new(Path::new("a.20.kwdisk"), &old),
        ];
        let there = |d: &SavedDisk| d.file != "a.30.kwdisk";
        let found = paired(&same, std::slice::from_ref(&old), there).map(|d| d.file.as_str());
        assert_eq!(found, Some("a.20.kwdisk"));
        // The record reads back as written, and names no other file.
        let back = SavedDisk::from_json("a", &record[0].to_json());
        assert_eq!(back.as_ref(), Some(&record[0]));
        let mut other = record[0].to_json();
        other["file"] = json!("../b.1.kwdisk");
        assert_eq!(SavedDisk::from_json("a", &other), None);
    }

    #[test]
    fn the_layout_is_under_v1() {
        let paths = Paths::new(Path::new("/s"));
        assert_eq!(paths.base("k"), Path::new("/s/v1/base/k.kwsnap.zst"));
        assert_eq!(paths.owner_dir("w"), Path::new("/s/v1/w/w"));
        assert_eq!(
            paths.snapshot("w", "a"),
            Path::new("/s/v1/w/w/a.kwsnap.zst")
        );
        assert_eq!(
            sidecar(&paths.snapshot("w", "a")),
            Path::new("/s/v1/w/w/a.json")
        );
        assert_eq!(
            paths.saved_disk("w", "a.7.kwdisk"),
            Path::new("/s/v1/w/w/a.7.kwdisk")
        );
        let file = paths.new_saved_disk("w", "a");
        let name = file.file_name().unwrap().to_str().unwrap();
        assert!(is_saved_disk("a", name), "{name}");
    }
}
