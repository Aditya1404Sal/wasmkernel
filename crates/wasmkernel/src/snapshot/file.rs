// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The `KWSNAP1` file: `KWSNAP1\n`, a u32 LE header length, the JSON header, the console input,
//! then each used chunk as a u32 LE index and 64 KiB, in ascending order.

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::path::Path;

use serde_json::{Map, Value, json};

use super::{CHUNK, DeviceStates, DiskState, MemImage, Snapshot, SnapshotError, TtySession};
use crate::tmpfile::Temp;

const MAGIC: &[u8; 8] = b"KWSNAP1\n";
const MAX_MEMORY: u64 = 4 << 30;

const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];

/// The memory's cap plus its chunk indexes and a header: a bigger stream is not a snapshot.
#[cfg(feature = "zstd")]
const ZSTD_LIMIT: u64 = MAX_MEMORY + (MAX_MEMORY >> 10) + (64 << 20);

#[cfg(feature = "zstd")]
fn unzstd(path: &Path, bytes: &[u8]) -> Result<Vec<u8>, SnapshotError> {
    unzstd_within(path, bytes, ZSTD_LIMIT)
}

/// The stream decoded, refused past `limit` bytes with a text of its own.
#[cfg(feature = "zstd")]
pub(super) fn unzstd_within(
    path: &Path,
    bytes: &[u8],
    limit: u64,
) -> Result<Vec<u8>, SnapshotError> {
    use std::io::Read;
    let cannot = |e: io::Error| fail(format!("cannot read {}: {e}", path.display()));
    let mut out = Vec::new();
    zstd::Decoder::new(bytes)
        .map_err(cannot)?
        .take(limit.saturating_add(1))
        .read_to_end(&mut out)
        .map_err(cannot)?;
    if out.len() as u64 > limit {
        let p = path.display();
        return Err(fail(format!(
            "snapshot: {p} decompresses to more than {limit} bytes"
        )));
    }
    Ok(out)
}

#[cfg(not(feature = "zstd"))]
fn unzstd(path: &Path, _: &[u8]) -> Result<Vec<u8>, SnapshotError> {
    Err(fail(format!(
        "{}: a zstd-compressed snapshot needs the zstd feature",
        path.display()
    )))
}

fn fail(text: impl Into<String>) -> SnapshotError {
    SnapshotError::Failed(text.into())
}

fn cut_short() -> SnapshotError {
    fail("snapshot: the file is cut short")
}

fn json_str(s: &str) -> String {
    Value::from(s).to_string()
}

/// A JSON number that is a whole number, from an integer or a float with no fraction.
fn whole(v: &Value) -> Option<u64> {
    v.as_u64().or_else(|| {
        let f = v.as_f64()?;
        (f >= 0.0 && f.fract() == 0.0 && f < 9_007_199_254_740_992.0).then_some(f as u64)
    })
}

impl Snapshot {
    /// The indexes into the image of the chunks the file holds: ascending, non-zero, the last of
    /// a repeated index.
    fn records(&self) -> Vec<(u32, usize)> {
        let mut by_index = BTreeMap::new();
        for (i, &c) in self.memory.chunks.iter().enumerate() {
            by_index.insert(c, i);
        }
        by_index
            .into_iter()
            .filter(|&(_, i)| {
                self.memory
                    .data
                    .get(i * CHUNK..(i + 1) * CHUNK)
                    .is_some_and(|d| d.iter().any(|&b| b != 0))
            })
            .collect()
    }

    fn header(&self, chunks: usize) -> Vec<u8> {
        let disks: Vec<Value> = self
            .disks
            .iter()
            .map(|d| {
                let mut o = json!({"name": d.name, "identity": d.identity, "gen": d.generation});
                if let Some(s) = &d.stamp {
                    o["stamp"] = Value::from(s.as_str());
                }
                o
            })
            .collect();
        let mut h = format!(
            "{{\"version\":1,\"fingerprint\":{},\"cpus\":{},\"memory64\":false,\"memoryBytes\":{},\"freeBytes\":{},\"monotonicMs\":{},\"consoleSize\":{},\"inputBytes\":{},\"chunks\":{},\"disks\":{},\"devices\":{}",
            json_str(&self.fingerprint),
            self.cpus,
            self.memory.memory_bytes,
            self.free_bytes,
            Value::from(self.monotonic_ms),
            self.console_size,
            self.input.len(),
            chunks,
            Value::Array(disks),
            Value::Object(self.devices.0.clone()),
        );
        if !self.ttys.is_empty() {
            let ttys: Vec<Value> = self
                .ttys
                .iter()
                .map(|t| json!({"id": t.id, "pid": t.pid, "pts": t.pts, "cols": t.cols, "rows": t.rows}))
                .collect();
            h.push_str(&format!(",\"ttys\":{}", Value::Array(ttys)));
        }
        h.push('}');
        h.into_bytes()
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.encoded_len() as usize);
        let _ = self.write_to(&mut out);
        out
    }

    pub fn encoded_len(&self) -> u64 {
        let rec = self.records();
        (MAGIC.len() + 4 + self.header(rec.len()).len() + self.input.len()) as u64
            + rec.len() as u64 * (4 + CHUNK as u64)
    }

    pub fn write_to(&self, w: &mut dyn Write) -> io::Result<u64> {
        let rec = self.records();
        let header = self.header(rec.len());
        let hlen = u32::try_from(header.len()).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "snapshot header too large")
        })?;
        w.write_all(MAGIC)?;
        w.write_all(&hlen.to_le_bytes())?;
        w.write_all(&header)?;
        w.write_all(&self.input)?;
        for &(c, i) in &rec {
            w.write_all(&c.to_le_bytes())?;
            w.write_all(&self.memory.data[i * CHUNK..(i + 1) * CHUNK])?;
        }
        Ok((MAGIC.len() + 4 + header.len() + self.input.len()) as u64
            + rec.len() as u64 * (4 + CHUNK as u64))
    }

    pub fn decode(bytes: &[u8]) -> Result<Snapshot, SnapshotError> {
        if !bytes.starts_with(MAGIC) {
            return Err(fail("not an unkernel snapshot"));
        }
        let mut p = MAGIC.len();
        let hlen = bytes
            .get(p..p + 4)
            .ok_or_else(cut_short)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()) as usize)?;
        p += 4;
        let text = bytes.get(p..p.saturating_add(hlen)).ok_or_else(cut_short)?;
        p += hlen;
        let h: Value = serde_json::from_slice(text)
            .map_err(|e| fail(format!("snapshot: the header is not JSON ({e})")))?;
        match h.get("version") {
            Some(v) if whole(v) == Some(1) => {}
            Some(v) => return Err(fail(format!("unsupported snapshot version {v}"))),
            None => return Err(fail("unsupported snapshot version undefined")),
        }
        if h.get("memory64").and_then(Value::as_bool) == Some(true) {
            return Err(fail(
                "snapshot: a 64-bit memory; this host runs 32-bit kernels",
            ));
        }
        let need = |key: &str| {
            h.get(key)
                .and_then(whole)
                .ok_or_else(|| fail(format!("snapshot: the header has no valid {key}")))
        };
        let memory_bytes = need("memoryBytes")?;
        if memory_bytes % CHUNK as u64 != 0 {
            return Err(fail(format!(
                "snapshot: memoryBytes {memory_bytes} is not a multiple of 64 KiB"
            )));
        }
        if memory_bytes > MAX_MEMORY {
            return Err(fail(format!(
                "snapshot: memoryBytes {memory_bytes} is above 4 GiB"
            )));
        }
        let input_bytes = need("inputBytes")?;
        let count = need("chunks")?;
        let rest = (bytes.len() - p) as u64;
        let records = count.checked_mul(4 + CHUNK as u64).ok_or_else(cut_short)?;
        if input_bytes.checked_add(records).is_none_or(|t| t > rest) {
            return Err(cut_short());
        }
        let input = bytes[p..p + input_bytes as usize].to_vec();
        p += input_bytes as usize;
        let total = memory_bytes / CHUNK as u64;
        let mut by_index = BTreeMap::new();
        for _ in 0..count {
            let c = u32::from_le_bytes(bytes[p..p + 4].try_into().unwrap());
            if u64::from(c) >= total {
                return Err(fail(format!(
                    "snapshot: chunk {c} is past the memory's end ({total} chunks)"
                )));
            }
            by_index.insert(c, p + 4);
            p += 4 + CHUNK;
        }
        let mut memory = MemImage {
            memory_bytes,
            ..MemImage::default()
        };
        for (c, at) in by_index {
            let d = &bytes[at..at + CHUNK];
            if d.iter().any(|&b| b != 0) {
                memory.chunks.push(c);
                memory.data.extend_from_slice(d);
            }
        }
        let cpus = h
            .get("cpus")
            .and_then(whole)
            .filter(|&n| n > 1)
            .map_or(1, |n| u32::try_from(n).unwrap_or(u32::MAX));
        let text_of =
            |v: &Value, k: &str| v.get(k).and_then(Value::as_str).unwrap_or("").to_string();
        let disks = match h.get("disks") {
            Some(Value::Array(a)) => a
                .iter()
                .map(|d| DiskState {
                    name: text_of(d, "name"),
                    identity: text_of(d, "identity"),
                    generation: d.get("gen").and_then(whole).unwrap_or(0),
                    stamp: d.get("stamp").and_then(Value::as_str).map(str::to_string),
                })
                .collect(),
            _ => Vec::new(),
        };
        let num = |v: &Value, k: &str| v.get(k).and_then(whole).unwrap_or(0);
        let ttys = match h.get("ttys") {
            Some(Value::Array(a)) => a
                .iter()
                .filter(|t| t.get("id").is_some_and(Value::is_string))
                .map(|t| TtySession {
                    id: text_of(t, "id"),
                    pid: u32::try_from(num(t, "pid")).unwrap_or(0),
                    pts: u32::try_from(num(t, "pts")).unwrap_or(0),
                    cols: u16::try_from(num(t, "cols")).unwrap_or(0),
                    rows: u16::try_from(num(t, "rows")).unwrap_or(0),
                })
                .collect(),
            _ => Vec::new(),
        };
        let devices = match h.get("devices") {
            Some(Value::Object(o)) => o.clone(),
            _ => Map::new(),
        };
        Ok(Snapshot {
            fingerprint: text_of(&h, "fingerprint"),
            cpus,
            free_bytes: h.get("freeBytes").and_then(whole).unwrap_or(0),
            monotonic_ms: h.get("monotonicMs").and_then(Value::as_f64).unwrap_or(0.0),
            console_size: h
                .get("consoleSize")
                .and_then(Value::as_i64)
                .map_or(0, |n| n as i32),
            input,
            disks,
            devices: DeviceStates(devices),
            ttys,
            memory,
        })
    }

    /// A plain `KWSNAP1` file, or a zstd-compressed one (told by its first bytes).
    pub fn read_file(path: &Path) -> Result<Snapshot, SnapshotError> {
        let bytes = std::fs::read(path)
            .map_err(|e| fail(format!("cannot read {}: {e}", path.display())))?;
        if bytes.starts_with(&ZSTD_MAGIC) {
            return Snapshot::decode(&unzstd(path, &bytes)?);
        }
        Snapshot::decode(&bytes)
    }

    /// Through a temporary file in the same folder, a rename and a folder sync.
    pub fn write_file(&self, path: &Path) -> io::Result<u64> {
        self.write_file_unless(path, || false)
    }

    /// `write_file`, given up before the rename once `given_up()` holds: `path` keeps its bytes
    /// and no temporary file is left.
    pub fn write_file_unless(&self, path: &Path, given_up: impl Fn() -> bool) -> io::Result<u64> {
        self.write_atomic(path, |w| self.write_to(w), &given_up)
    }

    /// `write_file` with the bytes zstd-compressed at `level`; the size on disk.
    #[cfg(feature = "zstd")]
    pub fn write_file_zstd(&self, path: &Path, level: i32) -> io::Result<u64> {
        let write = |w: &mut dyn Write| {
            let mut enc = zstd::Encoder::new(w, level)?;
            self.write_to(&mut enc)?;
            enc.finish()?;
            Ok(0)
        };
        self.write_atomic(path, write, &|| false)?;
        Ok(std::fs::metadata(path)?.len())
    }

    fn write_atomic(
        &self,
        path: &Path,
        body: impl FnOnce(&mut dyn Write) -> io::Result<u64>,
        given_up: &dyn Fn() -> bool,
    ) -> io::Result<u64> {
        let mut tmp = Temp::new(path, ".tmp-", 0o666)?;
        let mut w = BufWriter::new(tmp.file());
        let n = body(&mut w)?;
        w.flush()?;
        drop(w);
        tmp.file().sync_all()?;
        // The temporary file's drop removes it.
        if given_up() {
            return Err(io::Error::other(
                "the snapshot was given up before its rename",
            ));
        }
        tmp.rename(path)?;
        let folder = path.parent().filter(|d| !d.as_os_str().is_empty());
        File::open(folder.unwrap_or(Path::new(".")))?.sync_all()?;
        Ok(n)
    }
}
