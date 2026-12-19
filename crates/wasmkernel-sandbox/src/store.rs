// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Saved states on disk: the layout under `save_dir`, the keys and the files (§6.10).
//!
//! `v1/base/<key>.kwsnap.zst` and `.json`; `v1/w/<okey>/_workload.json`;
//! `v1/w/<okey>/<sandbox>.kwsnap.zst` and `.json`. The layout is part 1's, byte for byte.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use wasmkernel::{KernelSet, Snapshot};

use crate::OwnerSpec;
use crate::config::Config;
use crate::error::Error;

/// The file format number of every sidecar.
pub(crate) const FORMAT: u32 = 1;
/// The zstd level of every saved file.
pub(crate) const ZSTD_LEVEL: i32 = 3;

/// The owner's labels, for operators; a sandbox name never starts with `_`, so no sidecar is it.
const MARKER: &str = "_workload.json";
const SNAPSHOT_SUFFIX: &str = ".kwsnap.zst";
const DISK_SUFFIX: &str = ".kwdisk";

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

    /// The saved sandbox's data disk.
    pub(crate) fn saved_disk(&self, okey: &str, name: &str) -> PathBuf {
        self.owner_dir(okey).join(format!("{name}{DISK_SUFFIX}"))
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
    static N: AtomicU64 = AtomicU64::new(0);
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let n = N.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_file_name(format!(".{name}.{}.{n}.tmp", std::process::id()));
    let text = serde_json::to_vec_pretty(value).map_err(io::Error::other)?;
    let written = std::fs::write(&tmp, text).and_then(|()| std::fs::rename(&tmp, path));
    if written.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    written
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

/// Saves a sandbox's state; the size on disk. A failure keeps the previous file.
pub(crate) fn write_saved(
    paths: &Paths,
    owner: &OwnerSpec,
    name: &str,
    cfg: &Config,
    set: &KernelSet,
    snap: &Snapshot,
    forked_from: Option<&str>,
) -> io::Result<u64> {
    let key = okey(&owner.save_key);
    let dir = paths.owner_dir(&key);
    std::fs::create_dir_all(&dir)?;
    let labels: Map<String, Value> = owner
        .labels
        .iter()
        .map(|(k, v)| (k.clone(), Value::String(v.clone())))
        .collect();
    let marker = dir.join(MARKER);
    if !marker.exists() {
        write_json(&marker, &Value::Object(labels.clone()))?;
    }
    let raw = snap.encoded_len();
    write_pair(&paths.snapshot(&key, name), snap, |stored| {
        saved_meta(labels, name, cfg, set, raw, stored, forked_from)
    })
}

/// A sandbox sidecar: the owner's labels, then the fixed keys.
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
    // is read back at a restore, so no label stands in for it.
    let mut meta = labels;
    meta.remove("forked_from");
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

pub(crate) fn delete_saved(paths: &Paths, okey: &str, name: &str) -> Result<(), Error> {
    let path = paths.snapshot(okey, name);
    match std::fs::remove_file(&path) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Err(Error::NoSavedState),
        Err(e) => return Err(Error::Other(format!("the delete failed: {e}"))),
    }
    let _ = std::fs::remove_file(sidecar(&path));
    Ok(())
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
        let labels: Map<String, Value> = [("forked_from", "x"), ("sandbox", "y"), ("team", "t")]
            .into_iter()
            .map(|(k, v)| (k.to_string(), Value::String(v.into())))
            .collect();
        let cfg = Config::default();
        let meta = saved_meta(labels.clone(), "b", &cfg, &set, 10, 5, None);
        assert_eq!(
            (&meta["sandbox"], &meta["team"]),
            (&json!("b"), &json!("t"))
        );
        let snap = dir.join("b.kwsnap.zst");
        write_json(&sidecar(&snap), &meta).unwrap();
        assert_eq!(forked_from(&snap), None, "{meta}");
        let meta = saved_meta(labels, "b", &cfg, &set, 10, 5, Some("a"));
        write_json(&sidecar(&snap), &meta).unwrap();
        assert_eq!(forked_from(&snap).as_deref(), Some("a"));
        let _ = std::fs::remove_dir_all(&dir);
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
    }
}
