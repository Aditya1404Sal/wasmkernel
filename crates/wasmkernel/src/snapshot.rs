// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A saved machine in Node's `KWSNAP1` form: the header fields, the console input, the device
//! states as JSON, and the used 64 KiB chunks of the memory. `file` reads and writes the file.

mod file;
#[cfg(test)]
mod tests;

use std::fmt;
use std::sync::Arc;
use std::time::Duration;

use serde_json::{Map, Value};

use crate::api::CancelToken;
use crate::mem::GuestMem;

pub(crate) const WASM_IRQ_SNAPSHOT: u32 = 1 << 8;
pub(crate) const WASM_IRQ_DROP_CACHES: u32 = 1 << 11;
pub const SNAPSHOT_COMMIT_TIMEOUT: Duration = Duration::from_millis(30_000);
pub(crate) const HOLD_CLOCK_LAG: Duration = Duration::from_millis(1_000);

pub(crate) const CHUNK: usize = 65_536;
const PAGE: usize = 4_096;
/// Both CPU counts of a comparison are taken at most this, as the kernel runs on.
const MAX_CPUS: u32 = 16;

pub struct Snapshot {
    pub(crate) fingerprint: String,
    /// An integer above 1, else 1.
    pub(crate) cpus: u32,
    pub(crate) free_bytes: u64,
    pub(crate) monotonic_ms: f64,
    /// `Control::size_word`'s packing; 0 is unknown.
    pub(crate) console_size: i32,
    pub(crate) input: Vec<u8>,
    pub(crate) disks: Vec<DiskState>,
    pub(crate) devices: DeviceStates,
    pub(crate) ttys: Vec<TtySession>,
    pub(crate) memory: MemImage,
}

impl Snapshot {
    pub fn fingerprint(&self) -> &str {
        &self.fingerprint
    }
    pub fn cpus(&self) -> u32 {
        self.cpus
    }
    pub fn memory_bytes(&self) -> u64 {
        self.memory.memory_bytes
    }
    pub fn free_bytes(&self) -> u64 {
        self.free_bytes
    }
    pub fn disks(&self) -> &[DiskState] {
        &self.disks
    }
    pub fn ttys(&self) -> &[TtySession] {
        &self.ttys
    }
}

/// The header's values only: the memory image can be gigabytes.
impl fmt::Debug for Snapshot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Snapshot")
            .field("fingerprint", &self.fingerprint)
            .field("cpus", &self.cpus)
            .field("memory_bytes", &self.memory.memory_bytes)
            .field("chunks", &self.memory.chunks.len())
            .field("monotonic_ms", &self.monotonic_ms)
            .field("disks", &self.disks)
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiskState {
    pub name: String,
    pub identity: String,
    /// The write generation (JSON `gen`).
    pub generation: u64,
    pub stamp: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TtySession {
    pub id: String,
    pub pid: u32,
    pub pts: u32,
    pub cols: u16,
    pub rows: u16,
}

/// One entry per device kind: absent (no key), `Value::Null` (not started), or its saved object.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct DeviceStates(pub(crate) Map<String, Value>);

/// The used, non-zero chunks of the memory: `data` is `chunks.len()` chunks of 64 KiB.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct MemImage {
    pub(crate) memory_bytes: u64,
    pub(crate) chunks: Vec<u32>,
    pub(crate) data: Vec<u8>,
}

#[cfg(test)]
impl MemImage {
    /// The little-endian u32 at `at` (a zero chunk reads 0); None past the memory.
    pub(crate) fn read_u32(&self, at: u64) -> Option<u32> {
        if at + 4 > self.memory_bytes {
            return None;
        }
        let (c, o) = ((at / CHUNK as u64) as u32, (at % CHUNK as u64) as usize);
        let Some(i) = self.chunks.iter().position(|&x| x == c) else {
            return Some(0);
        };
        let b = &self.data[i * CHUNK + o..i * CHUNK + o + 4];
        Some(u32::from_le_bytes(b.try_into().unwrap()))
    }
}

/// Stores a snapshot while the kernel waits at its consistent point; Err or a panic gives up on
/// it. The token is cancelled when the snapshot is given up (an Err, a panic, the timeout or a
/// stop): remove what was stored, since it will not be resumed as the machine's state.
pub type CommitFn = Box<dyn FnOnce(Arc<Snapshot>, CancelToken) -> Result<(), String> + Send>;
/// Decides, after a commit, whether the kernel stops at the snapshot or runs on; a panic is a
/// stop. No timeout applies; the token is cancelled when the machine stops there, a stop
/// request meanwhile included.
pub type HoldFn = Box<dyn FnOnce(Arc<Snapshot>, CancelToken) -> HoldDecision + Send>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HoldDecision {
    Stop,
    Continue,
}

/// How `Machine::snapshot` takes its snapshot (Node's `SnapshotOptions`).
pub struct SnapshotOptions {
    /// The kernel never runs after the copy: the machine exits 0, "stopped after a snapshot".
    pub stop: bool,
    /// Sync and drop the guest's file caches first; None is `stop || commit`.
    pub drop_caches: Option<bool>,
    /// Runs on the `snapshot-commit` thread, never on a CPU thread; implies `stop` once stored.
    pub commit: Option<CommitFn>,
    /// Awake time the commit may take (default 30 s); the thread of one past it is left.
    pub commit_timeout: Duration,
    /// Needs `commit`; runs after it on the same thread.
    pub hold: Option<HoldFn>,
}

impl Default for SnapshotOptions {
    fn default() -> SnapshotOptions {
        SnapshotOptions {
            stop: false,
            drop_caches: None,
            commit: None,
            commit_timeout: SNAPSHOT_COMMIT_TIMEOUT,
            hold: None,
        }
    }
}

/// Why a snapshot failed, by kind; each text is Node's.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub enum SnapshotError {
    /// Refused, or failed before or at the consistent point, for a reason a retry does not
    /// change (no `kw_resume`, a disk it cannot save, a park that failed, a file).
    Failed(String),
    /// Work in flight at the consistent point, or another snapshot in progress: a later try
    /// may succeed.
    Busy(String),
    /// The kernel is not running, or it ended before its consistent point.
    Ended(String),
    /// Given up after the copy (the commit failed, panicked or timed out, or a stop came); the
    /// text says whether the kernel runs on or has ended.
    NotCommitted { message: String, timed_out: bool },
}

impl fmt::Display for SnapshotError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SnapshotError::Failed(m)
            | SnapshotError::Busy(m)
            | SnapshotError::Ended(m)
            | SnapshotError::NotCommitted { message: m, .. } => f.write_str(m),
        }
    }
}

impl std::error::Error for SnapshotError {}

/// Which devices this machine is given; display, sound, soundIn, camera and gpu are never.
pub(crate) struct Present {
    pub vsock: bool,
    pub shm: bool,
    pub network: bool,
}

pub(crate) fn cpu_mismatch(saved: u32, cpus: u32) -> Option<String> {
    let had = saved.min(MAX_CPUS);
    let cpus = cpus.min(MAX_CPUS);
    if had == cpus {
        return None;
    }
    Some(format!(
        "the snapshot has {had} CPU{}, this machine has {cpus}",
        if had == 1 { "" } else { "s" }
    ))
}

pub(crate) fn disk_letter(i: usize) -> String {
    format!("wd{}", char::from(b'a'.wrapping_add(i.min(25) as u8)))
}

pub(crate) fn disk_mismatch(
    saved: &[DiskState],
    now: &[Result<DiskState, String>],
) -> Option<String> {
    for i in 0..saved.len().max(now.len()) {
        let w = disk_letter(i);
        let Some(n) = now.get(i) else {
            return Some(format!(
                "disk {w} ({}) is missing: the snapshot has {} disk(s), {} given",
                saved[i].name,
                saved.len(),
                now.len()
            ));
        };
        let Some(s) = saved.get(i) else {
            return Some(format!(
                "disk {w} was not in the snapshot: it has {} disk(s), {} given",
                saved.len(),
                now.len()
            ));
        };
        let n = match n {
            Ok(n) => n,
            Err(why) => return Some(format!("disk {w}: {why}")),
        };
        if n.identity != s.identity {
            return Some(format!(
                "disk {w} ({}) is not the disk of the snapshot ({})",
                n.name, s.name
            ));
        }
        if n.generation != s.generation {
            return Some(format!(
                "disk {w} ({}) was written after the snapshot (generation {}, the snapshot has {})",
                n.name, n.generation, s.generation
            ));
        }
        if n.stamp.as_deref().unwrap_or("") != s.stamp.as_deref().unwrap_or("") {
            return Some(stamp_mismatch(&format!("disk {w} ({})", n.name), s, n));
        }
    }
    None
}

/// Why a disk with the snapshot's identity and generation has another stamp. A distro image's
/// stamp is the SHA-256 the caller gave, else the underlying disk's, which differs between a file
/// and a URL of the same image (js/core/snapshot.ts stampMismatch).
fn stamp_mismatch(disk: &str, s: &DiskState, now: &DiskState) -> String {
    let hash = |d: &DiskState| {
        d.stamp
            .as_deref()
            .and_then(|t| t.strip_prefix("sha256="))
            .filter(|h| !h.is_empty())
            .map(str::to_string)
    };
    let (stamp, now_stamp) = (
        s.stamp.as_deref().unwrap_or("-"),
        now.stamp.as_deref().unwrap_or("-"),
    );
    match (hash(s), hash(now)) {
        (Some(was), Some(is)) => {
            format!("{disk} was given the SHA-256 {is}, the snapshot's image has {was}")
        }
        (Some(was), None) => format!(
            "{disk}: the snapshot knows this image by its SHA-256 ({was}): give that as the distro's sha256"
        ),
        (None, Some(_)) => format!(
            "{disk} was given a SHA-256, but the snapshot knows this image by its source ({stamp}): restore without sha256"
        ),
        (None, None) => {
            let changed = format!(
                "{disk} was changed by another program after the snapshot ({stamp}, now {now_stamp})"
            );
            if s.identity.starts_with("distro ") {
                format!(
                    "{changed}, or it is the same image from another file or URL (a snapshot taken with the image's sha256 restores from any copy)"
                )
            } else {
                changed
            }
        }
    }
}

pub(crate) fn device_mismatch(
    saved: &DeviceStates,
    present: &Present,
    mac: Option<[u8; 6]>,
) -> Option<String> {
    let kinds = [
        ("display", false),
        ("sound", false),
        ("soundIn", false),
        ("camera", false),
        ("vsock", present.vsock),
        ("shm", present.shm),
        ("network", present.network),
        ("gpu", false),
    ];
    for (kind, given) in kinds {
        let had = saved.0.contains_key(kind);
        if had && !given {
            return Some(format!(
                "the snapshot has a {kind} device, which this machine is not given"
            ));
        }
        if !had && given {
            return Some(format!(
                "the snapshot has no {kind} device, but this machine is given one"
            ));
        }
    }
    let saved_mac = saved.0.get("network").and_then(|n| n.get("mac"));
    if let (Some(Value::Array(m)), Some(mac)) = (saved_mac, mac) {
        let same =
            m.len() == mac.len() && m.iter().zip(mac).all(|(a, b)| a.as_u64() == Some(b.into()));
        if !same {
            return Some("the network device has another MAC than in the snapshot".into());
        }
    }
    None
}

fn is_zero(b: &[u8]) -> bool {
    let (words, rest) = b.as_chunks::<8>();
    words.iter().all(|w| u64::from_ne_bytes(*w) == 0) && rest.iter().all(|&x| x == 0)
}

/// Copies the used pages of `mem` (`free_map`: one bit per 4,096-byte page, set = free) as the
/// non-zero chunks; also returns the bytes of the free pages left out. Pages past `free_bits`
/// or the map are copied whole.
pub(crate) fn copy_memory(
    mem: &GuestMem,
    free_map: Option<&[u8]>,
    free_bits: u64,
) -> (MemImage, u64) {
    let len = mem.len();
    let total_pages = len / PAGE as u64;
    let pages = match free_map {
        Some(m) => free_bits.min(total_pages).min(m.len() as u64 * 8),
        None => 0,
    };
    let is_free =
        |p: u64| p < pages && free_map.is_some_and(|m| m[(p >> 3) as usize] & (1 << (p & 7)) != 0);
    let mut image = MemImage {
        memory_bytes: len,
        ..MemImage::default()
    };
    let mut free_pages = 0u64;
    let per_chunk = (CHUNK / PAGE) as u64;
    let mut buf = vec![0u8; CHUNK];
    for c in 0..len.div_ceil(CHUNK as u64) {
        buf.fill(0);
        let mut any = false;
        for k in 0..per_chunk {
            let p = c * per_chunk + k;
            let off = p * PAGE as u64;
            if off >= len {
                break;
            }
            if is_free(p) {
                free_pages += 1;
                continue;
            }
            let n = (PAGE as u64).min(len - off);
            if let Ok(src) = mem.get(off, n) {
                let at = k as usize * PAGE;
                buf[at..at + n as usize].copy_from_slice(src);
                any = true;
            }
        }
        if any && !is_zero(&buf) {
            image.chunks.push(c as u32);
            image.data.extend_from_slice(&buf);
        }
    }
    (image, free_pages * PAGE as u64)
}

/// Writes the image and zeroes each chunk below `used_end` that is non-zero in `mem` and not in
/// the image (data segments of the new instance).
pub(crate) fn restore_memory(
    mem: &mut GuestMem,
    image: &MemImage,
    used_end: u64,
) -> Result<(), String> {
    if image.memory_bytes != mem.len() {
        return Err(format!(
            "the snapshot's memory is {} bytes, this machine's is {}",
            image.memory_bytes,
            mem.len()
        ));
    }
    if image.data.len() != image.chunks.len() * CHUNK {
        return Err("the snapshot's memory image is inconsistent".into());
    }
    let total = mem.len().div_ceil(CHUNK as u64) as usize;
    let mut kept = vec![false; total];
    for (i, &c) in image.chunks.iter().enumerate() {
        let c = c as usize;
        if c >= total {
            return Err(format!(
                "chunk {c} is past the memory's end ({total} chunks)"
            ));
        }
        kept[c] = true;
        let off = (c * CHUNK) as u64;
        let n = (CHUNK as u64).min(mem.len() - off) as usize;
        let dst = mem.get_mut(off, n as u64).map_err(|_| "memory fault")?;
        dst.copy_from_slice(&image.data[i * CHUNK..i * CHUNK + n]);
    }
    for (c, &k) in kept.iter().enumerate() {
        let off = (c * CHUNK) as u64;
        if k || off >= used_end {
            continue;
        }
        let n = (CHUNK as u64).min(mem.len() - off);
        let dst = mem.get_mut(off, n).map_err(|_| "memory fault")?;
        if !is_zero(dst) {
            dst.fill(0);
        }
    }
    Ok(())
}
