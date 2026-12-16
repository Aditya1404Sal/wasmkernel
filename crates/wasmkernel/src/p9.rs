// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The 9P2000.L server of js/core/9p.ts: its wire codec (Node's framing and qid numbers) and
//! `P9Server`, whose session state stays on the channel thread while backend calls run as jobs on
//! a mount's workers (design 5.7, M12, M13).

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::{Duration, Instant, SystemTime};

use serde_json::{Map, Value};

use crate::cpu::panic_text;
use crate::disk::Log;
use crate::fs::{Errno, FileKind, Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags, FsSetAttr};
use crate::vsockhost::{ConnId, ConnSave, ConnState, Event, Got, VsockCode, VsockError, VsockHost};

pub(crate) const P9_PORT: u32 = 564;
pub(crate) const VERSION: &str = "9P2000.L";
pub(crate) const MSIZE: u32 = 131_072;
pub(crate) const MIN_MSIZE: u32 = 4_096;
/// Requests running per connection.
pub(crate) const WINDOW: usize = 16;
/// Parsed requests waiting behind the running ones.
pub(crate) const QUEUE: usize = 16;
pub(crate) const V9FS_MAGIC: u32 = 0x0102_1997;
pub(crate) const DEFAULT_OWNER: u32 = 1000;
/// A frame's header: size, type, tag.
pub(crate) const HDR: usize = 7;
pub(crate) const NOTAG: u16 = 0xffff;
#[cfg(test)]
pub(crate) const NOFID: u32 = 0xffff_ffff;
pub(crate) const R_LERROR: u8 = 7;
const QT_DIR: u8 = 0x80;
const QT_SYMLINK: u8 = 0x02;

// A reply's type is its request's + 1: the server builds most from that, the tests by name.
pub(crate) const T_STATFS: u8 = 8;
#[cfg(test)]
pub(crate) const R_STATFS: u8 = 9;
pub(crate) const T_LOPEN: u8 = 12;
#[cfg(test)]
pub(crate) const R_LOPEN: u8 = 13;
pub(crate) const T_LCREATE: u8 = 14;
#[cfg(test)]
pub(crate) const R_LCREATE: u8 = 15;
pub(crate) const T_SYMLINK: u8 = 16;
#[cfg(test)]
pub(crate) const R_SYMLINK: u8 = 17;
pub(crate) const T_MKNOD: u8 = 18;
pub(crate) const T_RENAME: u8 = 20;
#[cfg(test)]
pub(crate) const R_RENAME: u8 = 21;
pub(crate) const T_READLINK: u8 = 22;
#[cfg(test)]
pub(crate) const R_READLINK: u8 = 23;
pub(crate) const T_GETATTR: u8 = 24;
#[cfg(test)]
pub(crate) const R_GETATTR: u8 = 25;
pub(crate) const T_SETATTR: u8 = 26;
#[cfg(test)]
pub(crate) const R_SETATTR: u8 = 27;
pub(crate) const T_XATTRWALK: u8 = 30;
pub(crate) const T_XATTRCREATE: u8 = 32;
pub(crate) const T_READDIR: u8 = 40;
#[cfg(test)]
pub(crate) const R_READDIR: u8 = 41;
pub(crate) const T_FSYNC: u8 = 50;
#[cfg(test)]
pub(crate) const R_FSYNC: u8 = 51;
pub(crate) const T_LOCK: u8 = 52;
#[cfg(test)]
pub(crate) const R_LOCK: u8 = 53;
pub(crate) const T_GETLOCK: u8 = 54;
#[cfg(test)]
pub(crate) const R_GETLOCK: u8 = 55;
pub(crate) const T_LINK: u8 = 70;
#[cfg(test)]
pub(crate) const R_LINK: u8 = 71;
pub(crate) const T_MKDIR: u8 = 72;
#[cfg(test)]
pub(crate) const R_MKDIR: u8 = 73;
pub(crate) const T_RENAMEAT: u8 = 74;
#[cfg(test)]
pub(crate) const R_RENAMEAT: u8 = 75;
pub(crate) const T_UNLINKAT: u8 = 76;
#[cfg(test)]
pub(crate) const R_UNLINKAT: u8 = 77;
pub(crate) const T_VERSION: u8 = 100;
pub(crate) const R_VERSION: u8 = 101;
pub(crate) const T_AUTH: u8 = 102;
pub(crate) const T_ATTACH: u8 = 104;
#[cfg(test)]
pub(crate) const R_ATTACH: u8 = 105;
pub(crate) const T_FLUSH: u8 = 108;
pub(crate) const R_FLUSH: u8 = 109;
pub(crate) const T_WALK: u8 = 110;
#[cfg(test)]
pub(crate) const R_WALK: u8 = 111;
pub(crate) const T_READ: u8 = 116;
pub(crate) const R_READ: u8 = 117;
pub(crate) const T_WRITE: u8 = 118;
#[cfg(test)]
pub(crate) const R_WRITE: u8 = 119;
pub(crate) const T_CLUNK: u8 = 120;
#[cfg(test)]
pub(crate) const R_CLUNK: u8 = 121;
pub(crate) const T_REMOVE: u8 = 122;
#[cfg(test)]
pub(crate) const R_REMOVE: u8 = 123;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Qid {
    pub kind: u8,
    pub version: u32,
    pub path: u64,
}

/// Splits a byte stream into whole frames (header included), however it is cut.
pub(crate) struct Assembler {
    buf: VecDeque<u8>,
    max: u32,
}

impl Assembler {
    pub(crate) fn new(max: u32) -> Assembler {
        Assembler {
            buf: VecDeque::new(),
            max,
        }
    }

    pub(crate) fn set_max(&mut self, max: u32) {
        self.max = max;
    }

    pub(crate) fn push(&mut self, bytes: &[u8]) {
        self.buf.extend(bytes);
    }

    /// Bytes of a frame not yet whole.
    pub(crate) fn buffered(&self) -> usize {
        self.buf.len()
    }

    /// The next whole frame; Err for a size under 7 or over max (the connection resets).
    pub(crate) fn next(&mut self) -> Option<Result<Vec<u8>, String>> {
        if self.buf.len() < 4 {
            return None;
        }
        let size = u32::from_le_bytes([self.buf[0], self.buf[1], self.buf[2], self.buf[3]]);
        if size < HDR as u32 || size > self.max {
            return Some(Err(format!(
                "a 9p message of {size} bytes (at most {})",
                self.max
            )));
        }
        let size = size as usize;
        if self.buf.len() < size {
            return None;
        }
        Some(Ok(self.buf.drain(..size).collect()))
    }
}

/// The message ended early (EINVAL to the guest).
#[derive(Debug, PartialEq)]
pub(crate) struct Short;

/// Reads little-endian fields from a frame's body.
pub(crate) struct Reader<'a> {
    body: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    pub(crate) fn new(body: &'a [u8]) -> Reader<'a> {
        Reader { body, at: 0 }
    }

    pub(crate) fn bytes(&mut self, n: usize) -> Result<&'a [u8], Short> {
        let end = self
            .at
            .checked_add(n)
            .filter(|e| *e <= self.body.len())
            .ok_or(Short)?;
        let out = &self.body[self.at..end];
        self.at = end;
        Ok(out)
    }

    pub(crate) fn u8(&mut self) -> Result<u8, Short> {
        Ok(self.bytes(1)?[0])
    }

    pub(crate) fn u16(&mut self) -> Result<u16, Short> {
        Ok(u16::from_le_bytes(
            self.bytes(2)?.try_into().map_err(|_| Short)?,
        ))
    }

    pub(crate) fn u32(&mut self) -> Result<u32, Short> {
        Ok(u32::from_le_bytes(
            self.bytes(4)?.try_into().map_err(|_| Short)?,
        ))
    }

    pub(crate) fn u64(&mut self) -> Result<u64, Short> {
        Ok(u64::from_le_bytes(
            self.bytes(8)?.try_into().map_err(|_| Short)?,
        ))
    }

    /// A 9p string (u16 length, bytes); Err(Eilseq) when it is not UTF-8.
    pub(crate) fn name(&mut self) -> Result<Result<&'a str, Errno>, Short> {
        let n = usize::from(self.u16()?);
        Ok(std::str::from_utf8(self.bytes(n)?).map_err(|_| Errno::Eilseq))
    }
}

/// Builds a reply body; `finish` adds the header.
pub(crate) struct Writer(Vec<u8>);

impl Writer {
    pub(crate) fn new() -> Writer {
        Writer(Vec::new())
    }

    pub(crate) fn u8(&mut self, v: u8) -> &mut Writer {
        self.0.push(v);
        self
    }

    pub(crate) fn u16(&mut self, v: u16) -> &mut Writer {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub(crate) fn u32(&mut self, v: u32) -> &mut Writer {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    pub(crate) fn u64(&mut self, v: u64) -> &mut Writer {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }

    /// A 9p string; one longer than u16::MAX is cut there (names are at most 255 bytes).
    pub(crate) fn str(&mut self, s: &str) -> &mut Writer {
        let b = &s.as_bytes()[..s.len().min(usize::from(u16::MAX))];
        self.u16(b.len() as u16);
        self.bytes(b)
    }

    pub(crate) fn qid(&mut self, q: &Qid) -> &mut Writer {
        self.u8(q.kind).u32(q.version).u64(q.path)
    }

    pub(crate) fn bytes(&mut self, b: &[u8]) -> &mut Writer {
        self.0.extend_from_slice(b);
        self
    }

    /// The body's bytes so far.
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn finish(self, kind: u8, tag: u16) -> Vec<u8> {
        let mut out = Vec::with_capacity(HDR + self.0.len());
        out.extend_from_slice(&((HDR + self.0.len()) as u32).to_le_bytes());
        out.push(kind);
        out.extend_from_slice(&tag.to_le_bytes());
        out.extend_from_slice(&self.0);
        out
    }
}

/// An Rlerror frame.
pub(crate) fn error_reply(tag: u16, errno: u32) -> Vec<u8> {
    let mut w = Writer::new();
    w.u32(errno);
    w.finish(R_LERROR, tag)
}

/// qid.path: the backend's (dev, ino), else two FNV-1a over the path's UTF-16 units with the top bit set.
/// The export root always gets the hash: Linux keeps a mount's root inode for the mount's life.
pub(crate) fn inode(path: &str, ino: Option<u64>, dev: Option<u64>) -> u64 {
    match (ino, dev) {
        (Some(i), Some(d)) if d != 0 && path != "/" => (d << 40) ^ i,
        (Some(i), _) if path != "/" => i,
        _ => {
            let (mut a, mut b) = (0x811c_9dc5_u32, 0x050c_5d1f_u32);
            for c in path.encode_utf16().map(u32::from) {
                a = (a ^ c).wrapping_mul(0x0100_0193);
                b = (b ^ c).wrapping_mul(0x0100_0193) ^ (b >> 15);
            }
            (1 << 63) | (u64::from((a >> 1) | 0x4000_0000) << 32) | u64::from(b)
        }
    }
}

/// The qid of a path: a kind byte, a version (the backend's, else from mtime and size) and `inode`.
pub(crate) fn qid_of(path: &str, a: &FsAttr) -> Qid {
    let kind = match a.kind {
        FileKind::Dir => QT_DIR,
        FileKind::Symlink => QT_SYMLINK,
        FileKind::File => 0,
    };
    let version = a.version.unwrap_or_else(|| {
        let us: i128 = match a.mtime.map(|t| t.duration_since(SystemTime::UNIX_EPOCH)) {
            None => 0,
            Some(Ok(d)) => d.as_micros() as i128,
            Some(Err(e)) => -(e.duration().as_micros() as i128),
        };
        let v = (us as u32) ^ (a.size.unwrap_or(0) as u32).wrapping_mul(0x9e37_79b1);
        if v == 0 { 1 } else { v }
    });
    Qid {
        kind,
        version,
        path: inode(path, a.ino, a.dev),
    }
}

// --- The server ---------------------------------------------------------------------------------

/// Jobs a connection may have on workers at once, flushed ones included.
const MAX_JOBS: usize = 2 * WINDOW;
/// Replies waiting for vsock past which a connection stops reading.
const MAX_REPLIES: usize = WINDOW + QUEUE;
const O_ACCMODE: u32 = 3;
const O_EXCL: u32 = 0o200;
const O_TRUNC: u32 = 0o1000;
const O_APPEND: u32 = 0o2000;
const AT_REMOVEDIR: u32 = 0x200;
const P9_STATS_BASIC: u64 = 0x7ff;
const DT_DIR: u8 = 4;
const DT_REG: u8 = 8;
const DT_LNK: u8 = 10;
/// Requests a read-only export answers with EROFS (Tlopen apart, by its flags).
const MUTATING: [u8; 11] = [
    T_LCREATE,
    T_SYMLINK,
    T_MKNOD,
    T_RENAME,
    T_SETATTR,
    T_XATTRCREATE,
    T_LINK,
    T_MKDIR,
    T_RENAMEAT,
    T_UNLINKAT,
    T_WRITE,
];
/// Requests that resolve a path through the backend (Node's PATH_OPS).
const PATH_OPS: [u8; 14] = [
    T_WALK, T_LOPEN, T_LCREATE, T_MKDIR, T_SYMLINK, T_LINK, T_READLINK, T_GETATTR, T_SETATTR,
    T_READDIR, T_REMOVE, T_UNLINKAT, T_RENAME, T_RENAMEAT,
];
/// Path requests that remove or replace a name: they pass the path gate alone (Node's SWAP_OPS).
const SWAP_OPS: [u8; 4] = [T_REMOVE, T_UNLINKAT, T_RENAME, T_RENAMEAT];
/// The kind of a restore's reopen job: no 9p message has type 0.
const REOPEN: u8 = 0;

/// What names a directory apart from its path: the backend's (dev, ino); None without one.
type DirId = Option<(u64, u64)>;

/// Node's dirId: a directory's (dev, ino), an ino of 0 counting as none.
fn dir_id(a: &FsAttr) -> DirId {
    if a.kind != FileKind::Dir {
        return None;
    }
    let ino = a.ino.filter(|i| *i != 0)?;
    Some((a.dev.unwrap_or(0), ino))
}

/// An export, numbered as its name ("fs1" is 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ExportId(pub u32);

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ExportOpts {
    pub read_only: bool,
    /// A request's time limit; ZERO: never.
    pub timeout: Duration,
    /// Fids a session may hold.
    pub fids: usize,
    /// Files a session may hold open.
    pub open_files: usize,
    /// Bytes of fid paths and cached listings a session may hold.
    pub fid_bytes: usize,
}

/// An export's counters; its mount handle reads them.
#[derive(Debug, Default)]
pub(crate) struct StatCounters {
    pub requests: AtomicU64,
    pub errors: AtomicU64,
    pub bytes_read: AtomicU64,
    pub bytes_written: AtomicU64,
}

/// What the server tells the channel loop.
pub(crate) enum Note {
    /// An export's connection attached (true) or ended (false).
    Connected(ExportId, bool),
    Release(Release),
}

/// What the channel thread lets go: dropped (and `close` run) on the Closer's thread.
pub(crate) struct Release {
    pub files: Vec<Arc<dyn FsFile>>,
    pub fs: Option<Arc<dyn Fs>>,
    /// Run `fs.close()`: no export uses this backend any more.
    pub close: bool,
}

impl Release {
    fn of_files(files: Vec<Arc<dyn FsFile>>) -> Release {
        Release {
            files,
            fs: None,
            close: false,
        }
    }
}

/// How a fid's file was opened and its qid.path then: a restore opens it again so and checks it
/// is the same file (Node's Fid.open).
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct OpenHow {
    pub read: bool,
    pub write: bool,
    pub append: bool,
    pub ino: u64,
}

/// A fid as a snapshot keeps it (Node's P9FidSnapshot).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct FidSave {
    pub fid: u32,
    pub path: String,
    pub kind: FileKind,
    /// An open regular file: reopened by path at a restore.
    pub open: Option<OpenHow>,
    /// The guest unlinked or replaced it while open, or it was stale: ESTALE after a restore.
    pub orphan: bool,
    /// The guest removed its path or a directory above it: path operations answer ESTALE.
    pub gone: bool,
    /// The listing a reader has open, so a readdir goes on where it was.
    pub dir: Option<Vec<FsDirEntry>>,
}

/// An export's session as a snapshot keeps it (Node's P9ExportSnapshot).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ExportSave {
    pub name: String,
    pub conn: ConnSave,
    pub msize: u32,
    pub fids: Vec<FidSave>,
}

impl ExportSave {
    /// Node's JSON: `{name, conn, msize, fids}`, inode numbers as decimal strings.
    pub(crate) fn to_json(&self) -> Value {
        let mut m = Map::new();
        m.insert("name".into(), self.name.clone().into());
        m.insert("conn".into(), self.conn.to_json());
        m.insert("msize".into(), self.msize.into());
        let fids = self.fids.iter().map(FidSave::to_json).collect();
        m.insert("fids".into(), Value::Array(fids));
        Value::Object(m)
    }

    /// From Node's JSON, checked: a field missing or of another kind is an error naming it.
    pub(crate) fn from_json(v: &Value) -> Result<ExportSave, String> {
        let conn = v.get("conn").unwrap_or(&Value::Null);
        let conn = ConnSave::from_json(conn).map_err(|e| format!("conn.{e}"))?;
        let fids = json_field(v, "fids")?
            .as_array()
            .ok_or("fids: not a list")?
            .iter()
            .enumerate()
            .map(|(i, f)| FidSave::from_json(f).map_err(|e| format!("fids[{i}].{e}")))
            .collect::<Result<_, _>>()?;
        Ok(ExportSave {
            name: json_str(v, "name")?.to_string(),
            conn,
            msize: json_u32(v, "msize")?,
            fids,
        })
    }
}

impl FidSave {
    fn to_json(&self) -> Value {
        let mut m = Map::new();
        m.insert("fid".into(), self.fid.into());
        m.insert("path".into(), self.path.clone().into());
        m.insert("type".into(), kind_word(self.kind).into());
        if let Some(o) = &self.open {
            let mut how = Map::new();
            how.insert("read".into(), o.read.into());
            how.insert("write".into(), o.write.into());
            how.insert("append".into(), o.append.into());
            how.insert("ino".into(), o.ino.to_string().into());
            m.insert("open".into(), Value::Object(how));
        }
        if self.orphan {
            m.insert("orphan".into(), true.into());
        }
        if self.gone {
            m.insert("gone".into(), true.into());
        }
        if let Some(list) = &self.dir {
            let entry = |e: &FsDirEntry| {
                let mut d = Map::new();
                d.insert("name".into(), e.name.clone().into());
                d.insert("type".into(), kind_word(e.kind).into());
                if let Some(ino) = e.ino {
                    d.insert("ino".into(), ino.to_string().into());
                }
                if let Some(dev) = e.dev {
                    d.insert("dev".into(), dev.to_string().into());
                }
                Value::Object(d)
            };
            m.insert("dir".into(), Value::Array(list.iter().map(entry).collect()));
        }
        Value::Object(m)
    }

    fn from_json(v: &Value) -> Result<FidSave, String> {
        let path = json_str(v, "path")?;
        if !server_path(path) {
            return Err(format!("path: {path:?} is not a path the server makes"));
        }
        let open = match v.get("open") {
            None => None,
            Some(o) => Some(open_how(o).map_err(|e| format!("open.{e}"))?),
        };
        let dir = match v.get("dir") {
            None => None,
            Some(list) => Some(
                list.as_array()
                    .ok_or("dir: not a list")?
                    .iter()
                    .enumerate()
                    .map(|(i, e)| dir_entry(e).map_err(|e| format!("dir[{i}].{e}")))
                    .collect::<Result<_, _>>()?,
            ),
        };
        Ok(FidSave {
            fid: json_u32(v, "fid")?,
            path: path.to_string(),
            kind: json_kind(v)?,
            open,
            orphan: json_flag(v, "orphan")?,
            gone: json_flag(v, "gone")?,
            dir,
        })
    }
}

fn open_how(v: &Value) -> Result<OpenHow, String> {
    Ok(OpenHow {
        read: json_bool(v, "read")?,
        write: json_bool(v, "write")?,
        append: json_bool(v, "append")?,
        ino: json_decimal(v, "ino")?.ok_or("ino: missing")?,
    })
}

fn dir_entry(v: &Value) -> Result<FsDirEntry, String> {
    Ok(FsDirEntry {
        name: json_str(v, "name")?.to_string(),
        kind: json_kind(v)?,
        ino: json_decimal(v, "ino")?,
        dev: json_decimal(v, "dev")?,
    })
}

/// Node's word for a file type.
fn kind_word(k: FileKind) -> &'static str {
    match k {
        FileKind::File => "file",
        FileKind::Dir => "dir",
        FileKind::Symlink => "symlink",
    }
}

fn json_kind(v: &Value) -> Result<FileKind, String> {
    match json_str(v, "type")? {
        "file" => Ok(FileKind::File),
        "dir" => Ok(FileKind::Dir),
        "symlink" => Ok(FileKind::Symlink),
        t => Err(format!("type: {t:?} is not file, dir or symlink")),
    }
}

/// "/" or "/a/b" with no empty, "." or ".." name: every path a walk or a create makes.
fn server_path(p: &str) -> bool {
    p == "/"
        || p.strip_prefix('/').is_some_and(|rest| {
            rest.split('/')
                .all(|n| !n.is_empty() && n != "." && n != ".." && !n.contains('\0'))
        })
}

pub(crate) fn json_field<'a>(v: &'a Value, key: &str) -> Result<&'a Value, String> {
    v.get(key).ok_or_else(|| format!("{key}: missing"))
}

pub(crate) fn json_str<'a>(v: &'a Value, key: &str) -> Result<&'a str, String> {
    json_field(v, key)?
        .as_str()
        .ok_or_else(|| format!("{key}: not a string"))
}

pub(crate) fn json_bool(v: &Value, key: &str) -> Result<bool, String> {
    json_field(v, key)?
        .as_bool()
        .ok_or_else(|| format!("{key}: not true or false"))
}

pub(crate) fn json_u32(v: &Value, key: &str) -> Result<u32, String> {
    json_field(v, key)?
        .as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| format!("{key}: not a number from 0 to 2^32 - 1"))
}

/// A flag Node writes only when it is set (`orphan: true`).
fn json_flag(v: &Value, key: &str) -> Result<bool, String> {
    match v.get(key) {
        None => Ok(false),
        Some(_) => json_bool(v, key),
    }
}

/// Node's bigint as its JSON holds it, a decimal string; None when absent.
fn json_decimal(v: &Value, key: &str) -> Result<Option<u64>, String> {
    match v.get(key) {
        None => Ok(None),
        Some(Value::String(s)) if s.bytes().all(|b| b.is_ascii_digit()) => s
            .parse::<u64>()
            .map(Some)
            .map_err(|_| format!("{key}: {s:?} is not a decimal number below 2^64")),
        Some(_) => Err(format!("{key}: not a decimal string")),
    }
}

/// A request's backend calls, on owned paths and shared files; built on the loop, run on a worker.
pub(crate) struct Job {
    export: ExportId,
    name: Arc<str>,
    conn: ConnId,
    tag: u16,
    seq: u64,
    kind: u8,
    fs: Arc<dyn Fs>,
    work: Work,
}

/// A job's result, for the loop's commit.
pub(crate) struct Done {
    export: ExportId,
    name: Arc<str>,
    conn: ConnId,
    tag: u16,
    seq: u64,
    kind: u8,
    outcome: Result<Outcome, FsError>,
    /// Bytes a Twrite handed to the backend.
    written: u64,
    /// "WHAT: TEXT" for a reported error or a panic.
    log: Option<String>,
}

enum Work {
    Attach {
        fid: u32,
    },
    Walk {
        newfid: u32,
        path: String,
        kind: FileKind,
        names: Vec<Result<String, FsError>>,
        n: usize,
        /// The directories on the fid's path.
        ids: Vec<DirId>,
    },
    Lopen {
        fid: u32,
        stamp: u64,
        path: String,
        flags: u32,
        /// The fid was walked as a directory.
        dir: bool,
    },
    Lcreate {
        fid: u32,
        stamp: u64,
        path: String,
        flags: u32,
        mode: u32,
    },
    Mkdir {
        path: String,
        mode: u32,
    },
    Symlink {
        path: String,
        target: String,
    },
    Link {
        target: String,
        path: String,
    },
    Unlink {
        path: String,
        dir: bool,
    },
    /// Tremove: the fid's file goes first, then its path (unless the fid is stale).
    Remove {
        file: Option<Arc<dyn FsFile>>,
        path: String,
        dir: bool,
        gone: bool,
    },
    Rename {
        from: String,
        to: String,
        /// The directories of the new parent.
        above: Vec<DirId>,
    },
    Readlink {
        path: String,
    },
    /// By the file when it has getattr; else by path, unless the fid is stale.
    Getattr {
        path: String,
        file: Option<Arc<dyn FsFile>>,
        gone: bool,
    },
    Setattr {
        path: String,
        file: Option<Arc<dyn FsFile>>,
        set: SetFields,
        gone: bool,
    },
    Readdir {
        fid: u32,
        stamp: u64,
        path: String,
        offset: u64,
        count: u32,
    },
    Read {
        file: Arc<dyn FsFile>,
        offset: u64,
        count: u32,
    },
    Write {
        file: Arc<dyn FsFile>,
        dir: bool,
        offset: u64,
        data: Vec<u8>,
    },
    Fsync {
        file: Arc<dyn FsFile>,
    },
    /// Tclunk of an open fid: the file is dropped on the worker.
    Clunk {
        file: Arc<dyn FsFile>,
    },
    Statfs,
    /// A restore's fids: each one's directories looked up again and its open file reopened.
    Reopen {
        fids: Vec<Reopening>,
    },
    #[cfg(test)]
    Call(Box<dyn FnOnce() + Send>),
}

/// A restored fid that the reopen job looks at.
struct Reopening {
    fid: u32,
    stamp: u64,
    path: String,
    kind: FileKind,
    open: Option<OpenHow>,
}

/// What the reopen job found for a fid: the directories on its path (None: one is gone or no
/// directory now) and its file, opened again when it is the same file.
struct Reopened {
    fid: u32,
    stamp: u64,
    ids: Option<Vec<DirId>>,
    file: Option<Arc<dyn FsFile>>,
}

/// Tsetattr's fields; the time "now" is read on the worker.
struct SetFields {
    valid: u32,
    mode: u32,
    uid: u32,
    gid: u32,
    size: u64,
    atime: (u64, u64),
    mtime: (u64, u64),
}

enum Outcome {
    /// A reply body; no fid changes.
    Body(Writer),
    Attach {
        fid: u32,
        qid: Qid,
        id: DirId,
    },
    Walk {
        newfid: u32,
        path: String,
        kind: FileKind,
        qids: Vec<Qid>,
        whole: bool,
        ids: Vec<DirId>,
    },
    Open {
        fid: u32,
        stamp: u64,
        kind: FileKind,
        file: Option<Arc<dyn FsFile>>,
        how: Option<OpenHow>,
        qid: Qid,
    },
    Create {
        fid: u32,
        stamp: u64,
        path: String,
        file: Arc<dyn FsFile>,
        how: OpenHow,
        qid: Qid,
    },
    /// A remove or unlink: the name, and what it was.
    Removed {
        path: String,
        was: FsAttr,
    },
    /// A rename: what `from` was and what `to` had been.
    Renamed {
        from: String,
        to: String,
        was: FsAttr,
        over: Option<FsAttr>,
        above: Vec<DirId>,
    },
    Listed {
        fid: u32,
        stamp: u64,
        path: String,
        list: Vec<FsDirEntry>,
        offset: u64,
        count: u32,
    },
    /// A restore's reopen job, and the first panic of a backend call in it.
    Reopened {
        fids: Vec<Reopened>,
        panic: Option<String>,
    },
}

impl Job {
    /// Runs the backend calls; a panic is caught and answers EIO with a log text.
    pub(crate) fn run(self) -> Done {
        let Job {
            export,
            name,
            conn,
            tag,
            seq,
            kind,
            fs,
            work,
        } = self;
        let mut written = 0;
        let ran = catch_unwind(AssertUnwindSafe(|| work.run(&*fs, &mut written)));
        let what = msg_name(kind);
        let (outcome, log) = match ran {
            Ok(Ok(o)) => (Ok(o), None),
            Ok(Err(e)) => {
                let log = e.reported().then(|| format!("{what}: {e}"));
                (Err(e), log)
            }
            Err(p) => {
                let text = panic_text(&*p);
                let log = Some(format!("{what}: panic: {text}"));
                (Err(FsError::unexpected(text)), log)
            }
        };
        drop(fs);
        Done {
            export,
            name,
            conn,
            tag,
            seq,
            kind,
            outcome,
            written,
            log,
        }
    }

    /// The files this job holds; its `Fs` is dropped here, so only while the export holds another.
    fn into_files(self) -> Vec<Arc<dyn FsFile>> {
        match self.work {
            Work::Remove { file, .. } | Work::Getattr { file, .. } | Work::Setattr { file, .. } => {
                file.into_iter().collect()
            }
            Work::Read { file, .. }
            | Work::Write { file, .. }
            | Work::Fsync { file }
            | Work::Clunk { file } => vec![file],
            _ => Vec::new(),
        }
    }
}

#[cfg(test)]
impl Job {
    /// A job that runs `f`, for the workers' tests.
    pub(crate) fn call(f: impl FnOnce() + Send + 'static) -> Job {
        Job {
            export: ExportId(1),
            name: "fs1".into(),
            conn: ConnId(0),
            tag: 0,
            seq: 0,
            kind: 0,
            fs: Arc::new(crate::memfs::MemFs::new()),
            work: Work::Call(Box::new(f)),
        }
    }

    pub(crate) fn tag(&self) -> u16 {
        self.tag
    }

    pub(crate) fn conn(&self) -> ConnId {
        self.conn
    }
}

/// One connection's sizes, for the bound tests.
#[cfg(test)]
#[derive(Debug)]
pub(crate) struct Sizes {
    pub msize: u32,
    pub fids: usize,
    /// Fids holding an open file: counted, and the session's own count.
    pub files: (usize, usize),
    /// Bytes of fid paths and listings, and listings: counted, and the session's own counts.
    pub held: (usize, usize),
    pub listed: (usize, usize),
    /// Bytes of the replies waiting for vsock that hold a window slot; how many others wait.
    pub slot_bytes: usize,
    pub others: usize,
    pub window: usize,
    /// Requests in the session's hands, and those handed out and still live.
    pub running: usize,
    pub live_out: usize,
    /// The path gate: holders sharing it, one alone, requests waiting.
    pub gate: (usize, bool, usize),
    pub queued: usize,
}

impl Work {
    fn run(self, fs: &dyn Fs, written: &mut u64) -> Result<Outcome, FsError> {
        Ok(match self {
            Work::Attach { fid } => {
                let a = fs.getattr("/")?;
                if a.kind != FileKind::Dir {
                    return Err(FsError::new(
                        Errno::Enotdir,
                        "the file system's root is not a directory",
                    ));
                }
                Outcome::Attach {
                    fid,
                    qid: qid_of("/", &a),
                    id: dir_id(&a),
                }
            }
            Work::Walk {
                newfid,
                mut path,
                mut kind,
                names,
                n,
                mut ids,
            } => {
                let mut qids = Vec::new();
                for (i, name) in names.into_iter().enumerate() {
                    let step = name.and_then(|name| {
                        if kind != FileKind::Dir {
                            return Err(FsError::of(Errno::Enotdir));
                        }
                        let up = name == "..";
                        let next = if up {
                            parent(&path).to_string()
                        } else {
                            check_name(&name)?;
                            join(&path, &name)
                        };
                        let a = fs.getattr(&next)?;
                        Ok((next, a, up))
                    });
                    match step {
                        Ok((next, a, up)) => {
                            if !up && a.kind == FileKind::Dir {
                                ids.push(dir_id(&a));
                            } else if up && path != "/" {
                                ids.pop();
                            }
                            qids.push(qid_of(&next, &a));
                            path = next;
                            kind = a.kind;
                        }
                        Err(e) if i == 0 => return Err(e),
                        Err(_) => break,
                    }
                }
                let whole = qids.len() == n;
                Outcome::Walk {
                    newfid,
                    path,
                    kind,
                    qids,
                    whole,
                    ids,
                }
            }
            Work::Lopen {
                fid,
                stamp,
                path,
                flags,
                dir,
            } => {
                let mut a = fs.getattr(&path)?;
                // A fid is a directory from its walk on, or never: a change between the two was
                // made on the host, or by the guest under another spelling.
                if (a.kind == FileKind::Dir) != dir {
                    let now = if dir {
                        "no longer a directory"
                    } else {
                        "a directory now"
                    };
                    return Err(FsError::new(Errno::Estale, format!("{path}: {now}")));
                }
                let mut file = None;
                let mut opened_as = None;
                if a.kind == FileKind::File {
                    let write = flags & O_ACCMODE != 0;
                    let how = FsOpenFlags {
                        read: flags & O_ACCMODE != 1,
                        write,
                        truncate: flags & O_TRUNC != 0,
                        append: flags & O_APPEND != 0,
                    };
                    let opened = writable(fs.open(&path, how)?, write, &path)?;
                    if how.truncate {
                        a = attr_of(&*opened, fs, &path)?;
                    }
                    file = Some(opened);
                    opened_as = Some(OpenHow {
                        read: how.read,
                        write,
                        append: how.append,
                        ino: inode(&path, a.ino, a.dev),
                    });
                }
                Outcome::Open {
                    fid,
                    stamp,
                    kind: a.kind,
                    file,
                    how: opened_as,
                    qid: qid_of(&path, &a),
                }
            }
            Work::Lcreate {
                fid,
                stamp,
                path,
                flags,
                mode,
            } => {
                let (file, read, append) = match fs.create(&path, mode & 0o7777) {
                    Ok(f) => (Arc::from(f), true, false),
                    // The name exists now (the host made it after the guest's lookup): without
                    // O_EXCL it is opened, as on a local file system.
                    Err(e) if flags & O_EXCL == 0 && e.errno == Errno::Eexist => {
                        let a = fs.getattr(&path)?;
                        match a.kind {
                            FileKind::File => {}
                            FileKind::Dir => return Err(FsError::of(Errno::Eisdir)),
                            FileKind::Symlink => return Err(FsError::of(Errno::Eexist)),
                        }
                        let how = FsOpenFlags {
                            read: flags & O_ACCMODE != 1,
                            write: true,
                            truncate: flags & O_TRUNC != 0,
                            append: flags & O_APPEND != 0,
                        };
                        let file = writable(fs.open(&path, how)?, true, &path)?;
                        (file, how.read, how.append)
                    }
                    Err(e) => return Err(e),
                };
                let a = attr_of(&*file, fs, &path)?;
                Outcome::Create {
                    fid,
                    stamp,
                    qid: qid_of(&path, &a),
                    how: OpenHow {
                        read,
                        write: true,
                        append,
                        ino: inode(&path, a.ino, a.dev),
                    },
                    path,
                    file,
                }
            }
            Work::Mkdir { path, mode } => {
                fs.mkdir(&path, mode)?;
                qid_body(&path, &fs.getattr(&path)?)
            }
            Work::Symlink { path, target } => {
                fs.symlink(&path, &target)?;
                qid_body(&path, &fs.getattr(&path)?)
            }
            Work::Link { target, path } => {
                fs.link(&target, &path)?;
                Outcome::Body(Writer::new())
            }
            Work::Unlink { path, dir } => {
                let was = fs.getattr(&path)?;
                fs.remove(&path, dir)?;
                Outcome::Removed { path, was }
            }
            Work::Remove {
                file,
                path,
                dir,
                gone,
            } => {
                drop(file);
                if path == "/" {
                    return Err(FsError::of(Errno::Ebusy));
                }
                if gone {
                    return Err(stale(&path));
                }
                let was = fs.getattr(&path)?;
                fs.remove(&path, dir)?;
                Outcome::Removed { path, was }
            }
            Work::Rename { from, to, above } => {
                let was = fs.getattr(&from)?;
                let over = fs.getattr(&to).ok();
                fs.rename(&from, &to)?;
                Outcome::Renamed {
                    from,
                    to,
                    was,
                    over,
                    above,
                }
            }
            Work::Readlink { path } => {
                let mut w = Writer::new();
                w.str(&fs.readlink(&path)?);
                Outcome::Body(w)
            }
            Work::Getattr { path, file, gone } => {
                let a = match file.filter(|f| f.caps().getattr) {
                    Some(f) => f.getattr()?,
                    None if gone => return Err(stale(&path)),
                    None => fs.getattr(&path)?,
                };
                Outcome::Body(getattr_body(&path, &a))
            }
            Work::Setattr {
                path,
                file,
                set,
                gone,
            } => {
                let attr = set.attr()?;
                match file.filter(|f| f.caps().setattr) {
                    Some(f) => f.setattr(&attr)?,
                    None if gone => return Err(stale(&path)),
                    None => fs.setattr(&path, &attr)?,
                }
                Outcome::Body(Writer::new())
            }
            Work::Readdir {
                fid,
                stamp,
                path,
                offset,
                count,
            } => Outcome::Listed {
                fid,
                stamp,
                list: fs.readdir(&path)?,
                path,
                offset,
                count,
            },
            Work::Read {
                file,
                offset,
                count,
            } => {
                let data = file.read(offset, count)?;
                let n = data.len().min(count as usize);
                let mut w = Writer::new();
                w.u32(n as u32).bytes(&data[..n]);
                Outcome::Body(w)
            }
            Work::Write {
                file,
                dir,
                offset,
                data,
            } => {
                if !file.caps().write {
                    return Err(FsError::of(if dir { Errno::Eisdir } else { Errno::Ebadf }));
                }
                *written = data.len() as u64;
                let mut w = Writer::new();
                w.u32(file.write(offset, &data)?);
                Outcome::Body(w)
            }
            Work::Fsync { file } => {
                file.fsync()?;
                Outcome::Body(Writer::new())
            }
            Work::Clunk { file } => {
                drop(file);
                Outcome::Body(Writer::new())
            }
            Work::Statfs => {
                let s = fs.statfs()?;
                let mut w = Writer::new();
                w.u32(V9FS_MAGIC)
                    .u32(s.bsize.unwrap_or(4096))
                    .u64(s.blocks.unwrap_or(0))
                    .u64(s.bfree.unwrap_or(0))
                    .u64(s.bavail.or(s.bfree).unwrap_or(0))
                    .u64(s.files.unwrap_or(0))
                    .u64(s.ffree.unwrap_or(0))
                    .u64(0)
                    .u32(s.namelen.unwrap_or(255));
                Outcome::Body(w)
            }
            Work::Reopen { fids } => {
                let mut seen = HashMap::new();
                let mut panic = None;
                let mut out = Vec::with_capacity(fids.len());
                for r in fids {
                    let ran = catch_unwind(AssertUnwindSafe(|| reopen(fs, &r, &mut seen)));
                    let (ids, file) = ran.unwrap_or_else(|p| {
                        panic.get_or_insert_with(|| panic_text(&*p));
                        (None, None)
                    });
                    out.push(Reopened {
                        fid: r.fid,
                        stamp: r.stamp,
                        ids,
                        file,
                    });
                }
                Outcome::Reopened { fids: out, panic }
            }
            #[cfg(test)]
            Work::Call(f) => {
                f();
                Outcome::Body(Writer::new())
            }
        })
    }
}

/// Node's Session.restore for one fid: the directories on its path as they are now, then its
/// file opened again by path, kept only if it is the file it was (the same qid.path).
fn reopen(
    fs: &dyn Fs,
    r: &Reopening,
    seen: &mut HashMap<String, Option<DirId>>,
) -> (Option<Vec<DirId>>, Option<Arc<dyn FsFile>>) {
    let mut ids = Vec::new();
    for dir in dirs_on(&r.path, r.kind) {
        let id = *seen.entry(dir).or_insert_with_key(|dir| {
            let a = fs.getattr(dir).ok()?;
            (a.kind == FileKind::Dir).then(|| dir_id(&a))
        });
        match id {
            Some(id) => ids.push(id),
            None => return (None, None),
        }
    }
    let file = r.open.and_then(|o| {
        let how = FsOpenFlags {
            read: o.read,
            write: o.write,
            truncate: false,
            append: o.append,
        };
        let file: Arc<dyn FsFile> = Arc::from(fs.open(&r.path, how).ok()?);
        let a = attr_of(&*file, fs, &r.path).ok()?;
        let same = a.kind == FileKind::File
            && inode(&r.path, a.ino, a.dev) == o.ino
            && (!o.write || file.caps().write);
        same.then_some(file)
    });
    (Some(ids), file)
}

/// The directories on a fid's path from the root: down to its own (a directory) or its parent's.
fn dirs_on(path: &str, kind: FileKind) -> Vec<String> {
    let end = if kind == FileKind::Dir {
        path.len()
    } else {
        path.rfind('/').unwrap_or(0)
    };
    let mut dirs = vec!["/".to_string()];
    for (at, _) in path.match_indices('/').skip(1) {
        if at < end {
            dirs.push(path[..at].to_string());
        }
    }
    if end > 0 && path != "/" {
        dirs.push(path[..end].to_string());
    }
    dirs
}

impl SetFields {
    /// The attributes to set; a time without its "given" bit is now.
    fn attr(&self) -> Result<FsSetAttr, FsError> {
        let v = self.valid;
        let time = |(s, n): (u64, u64), given: bool| {
            if !given {
                return Ok(SystemTime::now());
            }
            Duration::from_secs(s)
                .checked_add(Duration::from_nanos(n))
                .and_then(|d| SystemTime::UNIX_EPOCH.checked_add(d))
                .ok_or_else(|| FsError::new(Errno::Einval, "a time out of range"))
        };
        Ok(FsSetAttr {
            mode: (v & 1 != 0).then_some(self.mode & 0o7777),
            uid: (v & 2 != 0).then_some(self.uid),
            gid: (v & 4 != 0).then_some(self.gid),
            size: (v & 8 != 0).then_some(self.size),
            atime: (v & 16 != 0)
                .then(|| time(self.atime, v & 128 != 0))
                .transpose()?,
            mtime: (v & 32 != 0)
                .then(|| time(self.mtime, v & 256 != 0))
                .transpose()?,
        })
    }
}

/// An opened file, unless it was opened for writing and cannot write (EACCES; it is dropped here).
fn writable(file: Box<dyn FsFile>, write: bool, path: &str) -> Result<Arc<dyn FsFile>, FsError> {
    if write && !file.caps().write {
        return Err(FsError::new(Errno::Eacces, format!("{path}: not writable")));
    }
    Ok(Arc::from(file))
}

/// An open file's attributes, from the file when it has getattr, else by path.
fn attr_of(file: &dyn FsFile, fs: &dyn Fs, path: &str) -> Result<FsAttr, FsError> {
    if file.caps().getattr {
        file.getattr()
    } else {
        fs.getattr(path)
    }
}

fn qid_body(path: &str, a: &FsAttr) -> Outcome {
    let mut w = Writer::new();
    w.qid(&qid_of(path, a));
    Outcome::Body(w)
}

/// Rgetattr with Node's defaults; a missing time is now.
fn getattr_body(path: &str, a: &FsAttr) -> Writer {
    let size = a.size.unwrap_or(0);
    let (fmt, perm) = match a.kind {
        FileKind::Dir => (0o040_000, 0o755),
        FileKind::Symlink => (0o120_000, 0o777),
        FileKind::File => (0o100_000, 0o644),
    };
    let nlink = if a.kind == FileKind::Dir { 2 } else { 1 };
    let mut w = Writer::new();
    w.u64(P9_STATS_BASIC)
        .qid(&qid_of(path, a))
        .u32(fmt | (a.mode.unwrap_or(perm) & 0o7777))
        .u32(a.uid.unwrap_or(DEFAULT_OWNER))
        .u32(a.gid.unwrap_or(DEFAULT_OWNER))
        .u64(a.nlink.unwrap_or(nlink))
        .u64(0)
        .u64(size)
        .u64(4096)
        .u64(size.div_ceil(512));
    let m = a.mtime.unwrap_or_else(SystemTime::now);
    for t in [a.atime.unwrap_or(m), m, a.ctime.unwrap_or(m)] {
        // Node writes a time before 1970 as 0.
        let d = t.duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default();
        w.u64(d.as_secs()).u64(u64::from(d.subsec_nanos()));
    }
    // btime, gen and data_version.
    w.u64(0).u64(0).u64(0).u64(0);
    w
}

/// Rreaddir from `offset` (an index into `list`): whole entries within `min(count, msize - 11)`.
fn readdir_body(path: &str, list: &[FsDirEntry], offset: u64, count: u32, msize: u32) -> Writer {
    let max = count.min(msize - (HDR as u32) - 4) as usize;
    let mut entries = Writer::new();
    let start = usize::try_from(offset).unwrap_or(usize::MAX);
    for (i, e) in list.iter().enumerate().skip(start) {
        let name = &e.name.as_bytes()[..e.name.len().min(usize::from(u16::MAX))];
        if entries.len() + 24 + name.len() > max {
            break;
        }
        let at = match e.name.as_str() {
            "." => path.to_string(),
            ".." => parent(path).to_string(),
            n => join(path, n),
        };
        let (qt, dt) = match e.kind {
            FileKind::Dir => (QT_DIR, DT_DIR),
            FileKind::Symlink => (QT_SYMLINK, DT_LNK),
            FileKind::File => (0, DT_REG),
        };
        entries
            .u8(qt)
            .u32(0)
            .u64(inode(&at, e.ino, e.dev))
            .u64(i as u64 + 1)
            .u8(dt)
            .u16(name.len() as u16)
            .bytes(name);
    }
    let mut w = Writer::new();
    w.u32(entries.len() as u32).bytes(&entries.0);
    w
}

/// A readdir at `offset` is past the listing's last entry: nothing more to keep it for.
fn at_end(list: &[FsDirEntry], offset: u64) -> bool {
    usize::try_from(offset).map_or(true, |o| o >= list.len())
}

fn version_body(msize: u32, version: &[u8]) -> Writer {
    let mut w = Writer::new();
    let v = if version.starts_with(VERSION.as_bytes()) {
        VERSION
    } else {
        "unknown"
    };
    w.u32(msize).str(v);
    w
}

fn join(dir: &str, name: &str) -> String {
    if dir == "/" {
        format!("/{name}")
    } else {
        format!("{dir}/{name}")
    }
}

fn parent(path: &str) -> &str {
    match path.rfind('/') {
        Some(i) if i > 0 => &path[..i],
        _ => "/",
    }
}

/// `path` is `prefix` or inside it.
fn under(path: &str, prefix: &str) -> bool {
    prefix == "/"
        || path == prefix
        || path
            .strip_prefix(prefix)
            .is_some_and(|rest| rest.starts_with('/'))
}

/// ESTALE for a fid whose path, or a directory above it, the guest removed or replaced.
fn stale(path: &str) -> FsError {
    FsError::new(
        Errno::Estale,
        format!("{path}: the directory it named is gone"),
    )
}

/// Node's #fresh: a fid's path operations answer ESTALE once it is marked.
fn fresh(f: &Fid) -> Result<(), FsError> {
    if f.gone { Err(stale(&f.path)) } else { Ok(()) }
}

fn check_name(name: &str) -> Result<(), FsError> {
    if name.is_empty() || name == "." || name == ".." || name.contains(['/', '\0']) {
        return Err(FsError::new(Errno::Einval, format!("bad name {name:?}")));
    }
    if name.len() > 255 {
        return Err(FsError::of(Errno::Enametoolong));
    }
    Ok(())
}

/// Node's MSG_NAMES: what a log line calls a request.
fn msg_name(kind: u8) -> String {
    let name = match kind {
        T_STATFS => "statfs",
        T_LOPEN => "lopen",
        T_LCREATE => "lcreate",
        T_SYMLINK => "symlink",
        T_MKNOD => "mknod",
        T_RENAME => "rename",
        T_READLINK => "readlink",
        T_GETATTR => "getattr",
        T_SETATTR => "setattr",
        T_READDIR => "readdir",
        T_FSYNC => "fsync",
        T_LINK => "link",
        T_MKDIR => "mkdir",
        T_RENAMEAT => "renameat",
        T_UNLINKAT => "unlinkat",
        T_ATTACH => "attach",
        T_WALK => "walk",
        T_READ => "read",
        T_WRITE => "write",
        T_CLUNK => "clunk",
        T_REMOVE => "remove",
        REOPEN => "restore",
        _ => return kind.to_string(),
    };
    name.to_string()
}

/// Two handles of one backend, whatever their vtables.
fn same_fs(a: &Arc<dyn Fs>, b: &Arc<dyn Fs>) -> bool {
    std::ptr::addr_eq(Arc::as_ptr(a), Arc::as_ptr(b))
}

impl From<Short> for FsError {
    fn from(_: Short) -> FsError {
        FsError::new(Errno::Einval, "a message shorter than its fields")
    }
}

/// A file or link name: EILSEQ unless UTF-8.
fn name(r: &mut Reader) -> Result<String, FsError> {
    match r.name()? {
        Ok(s) => Ok(s.to_string()),
        Err(_) => Err(FsError::new(Errno::Eilseq, "a name that is not UTF-8")),
    }
}

/// A 9p string's bytes, whatever they hold (user and attach names).
fn string<'a>(r: &mut Reader<'a>) -> Result<&'a [u8], Short> {
    let n = r.u16()?;
    r.bytes(usize::from(n))
}

struct Export {
    name: Arc<str>,
    fs: Arc<dyn Fs>,
    opts: ExportOpts,
    stats: Arc<StatCounters>,
    /// The connection that attached first; it stays bound after it ends.
    conn: Option<ConnId>,
    connected: bool,
}

struct Fid {
    /// Tells this fid from a later one under the same number.
    stamp: u64,
    path: String,
    kind: FileKind,
    file: Option<Arc<dyn FsFile>>,
    /// The listing a readdir at offset 0 took, with "." and "..", and its place in `Listings`.
    dir: Option<Vec<FsDirEntry>>,
    listed: u64,
    /// The chain its writes, truncation, fsync, setattr and clunk run on, in order.
    chain: u64,
    /// The directories on its path from the root: down to its own, or to its parent's.
    ids: Vec<DirId>,
    /// The guest removed or replaced its path or a directory above it (Node's pathGone).
    gone: bool,
    /// How `file` was opened, and its qid.path then; a restore's pending reopen until it is done.
    open: Option<OpenHow>,
    /// The guest unlinked or replaced the open file's name: a restore cannot open it again.
    orphan: bool,
    /// Restored without its file: its file operations answer ESTALE.
    stale: bool,
}

/// A request in the session's hands: holding a window slot, or dead and still on a worker.
struct Running {
    tag: u16,
    kind: u8,
    /// Flushed or timed out: its result is dropped.
    dead: bool,
    /// It holds a window slot (until its reply is in vsock, or it is flushed).
    slot: bool,
    /// When it times out; None with no limit, or once it did.
    deadline: Option<Instant>,
    /// It holds the path gate: alone (true) or shared.
    gate: Option<bool>,
    /// The fid chain it heads or waits on.
    chain: Option<u64>,
    at: Park,
}

/// Where a request in the session's hands is.
enum Park {
    /// At the path gate (alone or shared); planned once it enters.
    Gate(Vec<u8>, bool),
    /// Planned, behind its chain's head.
    Chain(Turn),
    /// Handed out to a worker.
    Out,
}

/// An ordered request's part when its turn comes: a job, or an empty answer.
enum Turn {
    Job(Job),
    Empty,
}

impl Turn {
    fn into_files(self) -> Vec<Arc<dyn FsFile>> {
        match self {
            Turn::Job(job) => job.into_files(),
            Turn::Empty => Vec::new(),
        }
    }
}

/// What may go next on a connection.
enum Next {
    /// A request enters the gate with its frame.
    Plan(u64, Vec<u8>),
    /// A chain's next request.
    Turn(u64, Turn),
}

/// Node's PathGate: removes and renames run one at a time and alone, other path requests
/// together, in arrival order.
#[derive(Default)]
struct Gate {
    shared: usize,
    alone: bool,
    waiting: VecDeque<u64>,
}

impl Gate {
    fn open_to(&self, alone: bool) -> bool {
        !(self.alone || (alone && self.shared > 0))
    }

    fn enter(&mut self, alone: bool) {
        if alone {
            self.alone = true;
        } else {
            self.shared += 1;
        }
    }

    fn leave(&mut self, alone: bool) {
        if alone {
            self.alone = false;
        } else {
            self.shared = self.shared.saturating_sub(1);
        }
    }
}

/// One fid's ordered requests: only the head is out; a hung head holds the rest back until it
/// times out.
#[derive(Default)]
struct Chain {
    head: Option<u64>,
    waiting: VecDeque<u64>,
}

struct Reply {
    bytes: Vec<u8>,
    slot: bool,
}

/// Bytes a fid's path and directory ids hold.
fn path_bytes(f: &Fid) -> usize {
    f.path.len() + f.ids.len() * std::mem::size_of::<DirId>()
}

fn listing_bytes(list: &[FsDirEntry]) -> usize {
    let entry = std::mem::size_of::<FsDirEntry>();
    list.iter().map(|e| entry + e.name.len()).sum()
}

/// A session's cached listings: their bytes, and their fids oldest first.
#[derive(Default)]
struct Listings {
    bytes: usize,
    order: BTreeMap<u64, u32>,
    last: u64,
}

impl Listings {
    /// `list` becomes fid `n`'s listing, the newest.
    fn keep(&mut self, n: u32, f: &mut Fid, list: Vec<FsDirEntry>) {
        self.clear(f);
        self.last += 1;
        self.bytes += listing_bytes(&list);
        self.order.insert(self.last, n);
        f.listed = self.last;
        f.dir = Some(list);
    }

    /// `f`'s listing goes.
    fn clear(&mut self, f: &mut Fid) {
        if let Some(d) = f.dir.take() {
            self.bytes = self.bytes.saturating_sub(listing_bytes(&d));
            self.order.remove(&f.listed);
        }
    }
}

/// One guest connection to port 564 and, once it attached, its session.
struct Conn {
    asm: Assembler,
    msize: u32,
    export: Option<ExportId>,
    fids: HashMap<u32, Fid>,
    /// Fids holding an open file.
    files: usize,
    /// Bytes of the fids' paths (`path_bytes`) and of their cached listings.
    paths: usize,
    listings: Listings,
    /// Parsed requests waiting for a window slot.
    queue: VecDeque<(u16, Vec<u8>)>,
    /// Requests holding a slot.
    window: usize,
    running: HashMap<u64, Running>,
    by_tag: HashMap<u16, u64>,
    gate: Gate,
    chains: BTreeMap<u64, Chain>,
    /// Replies not yet wholly in vsock, and how much of the first went.
    out: VecDeque<Reply>,
    out_at: usize,
    /// A write failed: later replies are dropped.
    broken: bool,
    ended: bool,
    /// A restore's reopen job (its seq, and when it times out): nothing is read until it is back.
    restoring: Option<(u64, Option<Instant>)>,
}

impl Conn {
    fn new() -> Conn {
        Conn {
            asm: Assembler::new(MSIZE),
            msize: MSIZE,
            export: None,
            fids: HashMap::new(),
            files: 0,
            paths: 0,
            listings: Listings::default(),
            queue: VecDeque::new(),
            window: 0,
            running: HashMap::new(),
            by_tag: HashMap::new(),
            gate: Gate::default(),
            chains: BTreeMap::new(),
            out: VecDeque::new(),
            out_at: 0,
            broken: false,
            ended: false,
            restoring: None,
        }
    }

    fn fid(&self, n: u32) -> Result<&Fid, FsError> {
        self.fids
            .get(&n)
            .ok_or_else(|| FsError::new(Errno::Ebadf, format!("unknown fid {n}")))
    }

    fn take_fid(&mut self, n: u32) -> Result<Fid, FsError> {
        let mut f = self
            .fids
            .remove(&n)
            .ok_or_else(|| FsError::new(Errno::Ebadf, format!("unknown fid {n}")))?;
        self.forget(&mut f);
        Ok(f)
    }

    /// Puts a new fid (no file open) at `n`; the file of the fid it replaced.
    fn put_fid(&mut self, n: u32, f: Fid) -> Option<Arc<dyn FsFile>> {
        self.paths += path_bytes(&f);
        let mut old = self.fids.insert(n, f)?;
        self.forget(&mut old);
        old.file
    }

    /// A fid left the table: its file, path and listing no longer count.
    fn forget(&mut self, f: &mut Fid) {
        self.files = self.files.saturating_sub(usize::from(f.file.is_some()));
        self.paths = self.paths.saturating_sub(path_bytes(f));
        self.listings.clear(f);
    }

    /// Fid `n`'s listing goes.
    fn unlist(&mut self, n: u32) {
        if let Some(f) = self.fids.get_mut(&n) {
            self.listings.clear(f);
        }
    }

    /// The oldest listings go while the session holds more than `budget`; the newest stays.
    fn trim(&mut self, budget: usize) {
        while self.paths.saturating_add(self.listings.bytes) > budget
            && self.listings.order.len() > 1
        {
            let Some((seq, n)) = self.listings.order.pop_first() else {
                break;
            };
            let f = self.fids.get_mut(&n).filter(|f| f.listed == seq);
            if let Some(d) = f.and_then(|f| f.dir.take()) {
                let bytes = listing_bytes(&d);
                self.listings.bytes = self.listings.bytes.saturating_sub(bytes);
            }
        }
    }

    /// A fid that must be a directory the guest has not removed since (names are made below it).
    fn dir(&self, n: u32) -> Result<&Fid, FsError> {
        let f = self.fid(n)?;
        fresh(f)?;
        if f.kind != FileKind::Dir {
            return Err(FsError::of(Errno::Enotdir));
        }
        Ok(f)
    }

    /// Tflush of a request in the window: its slot is free and it is never answered; one not yet
    /// handed out never runs. The files that lets go.
    fn flush(&mut self, tag: u16) -> Vec<Arc<dyn FsFile>> {
        let Some(seq) = self.by_tag.remove(&tag) else {
            return Vec::new();
        };
        let Some(r) = self.running.get_mut(&seq) else {
            return Vec::new();
        };
        r.dead = true;
        if std::mem::take(&mut r.slot) {
            self.window = self.window.saturating_sub(1);
        }
        if matches!(r.at, Park::Out) {
            return Vec::new();
        }
        self.unpark(seq)
    }

    /// A request at the gate or on a chain leaves for good; the files its job held.
    fn unpark(&mut self, seq: u64) -> Vec<Arc<dyn FsFile>> {
        let Some(r) = self.running.remove(&seq) else {
            return Vec::new();
        };
        self.gate.waiting.retain(|s| *s != seq);
        if let Some(ch) = r.chain.and_then(|id| self.chains.get_mut(&id)) {
            ch.waiting.retain(|s| *s != seq);
        }
        if let Some(alone) = r.gate {
            self.gate.leave(alone);
        }
        match r.at {
            Park::Chain(turn) => turn.into_files(),
            Park::Gate(..) | Park::Out => Vec::new(),
        }
    }

    /// The head of chain `id` is done with (answered, or timed out): the next may go.
    fn end_turn(&mut self, id: u64, seq: u64) {
        if let Some(ch) = self.chains.get_mut(&id)
            && ch.head == Some(seq)
        {
            ch.head = None;
            if ch.waiting.is_empty() {
                self.chains.remove(&id);
            }
        }
    }

    /// The guest unlinked `path` or put another file there: its open fids cannot be reopened by
    /// name (Node's #orphan).
    fn orphan(&mut self, path: &str) {
        for f in self.fids.values_mut() {
            if f.file.is_some() && f.path == path {
                f.orphan = true;
            }
        }
    }

    /// The guest removed `path` or put something else there: fids at or below it, and those that
    /// reached the directory `id` under another name, answer ESTALE for path operations.
    fn invalidate(&mut self, path: &str, id: DirId) {
        for f in self.fids.values_mut() {
            if under(&f.path, path) || (id.is_some() && f.ids.contains(&id)) {
                f.gone = true;
            }
        }
    }

    /// A rename: fids below `from` follow it, under the new parent's directories (`above`); one
    /// that reached the renamed directory `id` under another name cannot follow and is marked.
    fn renamed(&mut self, from: &str, to: &str, id: DirId, above: &[DirId]) {
        let depth = from.split('/').count() - 1;
        for f in self.fids.values_mut() {
            if under(&f.path, from) {
                self.paths = self.paths.saturating_sub(path_bytes(f));
                f.path = format!("{to}{}", &f.path[from.len()..]);
                let below = f.ids.get(depth..).unwrap_or_default();
                f.ids = above.iter().chain(below).copied().collect();
                self.paths += path_bytes(f);
            } else if id.is_some() && f.ids.contains(&id) {
                f.gone = true;
            }
        }
    }

    /// Every fid's open file, the fids gone.
    fn drop_fids(&mut self) -> Vec<Arc<dyn FsFile>> {
        self.files = 0;
        self.paths = 0;
        self.listings = Listings::default();
        self.fids.drain().filter_map(|(_, f)| f.file).collect()
    }

    /// One fid of a reopen job: its directories (none: its path went) and its file (none, or its
    /// path went: stale). A file it cannot take goes to `gone`.
    fn take_reopened(&mut self, r: Reopened, gone: &mut Vec<Arc<dyn FsFile>>) {
        let Conn {
            fids, files, paths, ..
        } = self;
        let Some(f) = fids.get_mut(&r.fid).filter(|f| f.stamp == r.stamp) else {
            gone.extend(r.file);
            return;
        };
        match r.ids {
            Some(ids) => {
                *paths = paths.saturating_sub(path_bytes(f));
                f.ids = ids;
                *paths += path_bytes(f);
            }
            None => f.gone = true,
        }
        match r.file {
            Some(file) if f.open.is_some() && !f.gone => {
                f.file = Some(file);
                *files += 1;
            }
            other => {
                gone.extend(other);
                if f.open.take().is_some() {
                    f.stale = true;
                }
            }
        }
    }

    /// A reopen job that failed or timed out: its fids lose their paths and their files.
    fn reopen_failed(&mut self) {
        for f in self.fids.values_mut() {
            f.gone = true;
            if f.file.is_none() && f.open.take().is_some() {
                f.stale = true;
            }
        }
    }
}

/// What a request needs: a reply now, a job, or its turn on a fid's chain.
enum Plan {
    Now(Writer),
    Work(Work),
    /// On the chain `.0`; with no work, an empty answer in its turn.
    Ordered(u64, Option<Work>),
}

/// The 9p server of one machine on vsock port 564: pure state on the channel thread. Backend calls
/// leave as `Job`s and come back as `Done`s; what it lets go leaves as `Note::Release`.
pub(crate) struct P9Server {
    log: Log,
    exports: BTreeMap<ExportId, Export>,
    conns: BTreeMap<ConnId, Conn>,
    next: u32,
    listening: bool,
    closed: bool,
    last_seq: u64,
    last_stamp: u64,
    /// The latest `now` passed in.
    now: Option<Instant>,
    jobs: Vec<(ExportId, Job)>,
    notes: Vec<Note>,
}

impl P9Server {
    pub(crate) fn new(log: Log) -> P9Server {
        P9Server {
            log,
            exports: BTreeMap::new(),
            conns: BTreeMap::new(),
            next: 1,
            listening: false,
            closed: false,
            last_seq: 0,
            last_stamp: 0,
            now: None,
            jobs: Vec::new(),
            notes: Vec::new(),
        }
    }

    /// Serves `fs` under the next name ("fs1", "fs2", ...); the first export listens on 564.
    pub(crate) fn add(
        &mut self,
        host: &mut VsockHost,
        fs: Arc<dyn Fs>,
        opts: ExportOpts,
        stats: Arc<StatCounters>,
    ) -> Result<(ExportId, String), VsockError> {
        if self.closed {
            return Err(VsockError::new(
                VsockCode::Econnaborted,
                "the 9p server is closed",
            ));
        }
        if !self.listening {
            host.listen(P9_PORT)?;
            self.listening = true;
        }
        let id = ExportId(self.next);
        self.next = self.next.saturating_add(1);
        let name = format!("fs{}", id.0);
        self.exports.insert(
            id,
            Export {
                name: name.as_str().into(),
                fs,
                opts,
                stats,
                conn: None,
                connected: false,
            },
        );
        Ok((id, name))
    }

    /// Stops serving `id`: its connection is reset, and what it held goes out as one Release.
    pub(crate) fn remove(&mut self, id: ExportId, host: &mut VsockHost, now: Instant) {
        self.now = Some(now);
        self.drop_export(id, host);
    }

    pub(crate) fn connected(&self, id: ExportId) -> bool {
        self.exports.get(&id).is_some_and(|e| e.connected)
    }

    /// The number the next export's name gets (fs1, fs2, ...).
    pub(crate) fn next(&self) -> u32 {
        self.next
    }

    /// A restore: names go on from `next` at least.
    pub(crate) fn continue_from(&mut self, next: u32) {
        self.next = self.next.max(next);
    }

    /// A file system the channel thread must not drop goes out as a Release.
    pub(crate) fn let_go(&mut self, fs: Arc<dyn Fs>) {
        self.notes.push(Note::Release(Release {
            files: Vec::new(),
            fs: Some(fs),
            close: false,
        }));
    }

    /// At the snapshot point: why `id` cannot be saved now (Node's exportBusy), or None.
    pub(crate) fn export_busy(&self, id: ExportId, host: &VsockHost) -> Option<String> {
        let bound = self
            .exports
            .get(&id)
            .filter(|e| e.connected)
            .and_then(|e| e.conn);
        let Some((cid, c)) = bound.and_then(|cid| Some((cid, self.conns.get(&cid)?))) else {
            return Some("not attached".into());
        };
        if c.ended || host.state(cid) == ConnState::Closed {
            return Some("its connection ended".into());
        }
        // A flushed or timed-out request still on a worker is not waited for, as in Node.
        let live = c.running.values().any(|r| !r.dead);
        if live || !c.queue.is_empty() || c.asm.buffered() > 0 || c.restoring.is_some() {
            return Some("a request in flight".into());
        }
        // Node's replies go into its vsock writer at once; here they wait in the session.
        if !c.out.is_empty() {
            return Some("its connection: data on the way".into());
        }
        host.save_conn(cid)
            .err()
            .map(|why| format!("its connection: {why}"))
    }

    /// At the snapshot point: the session of `id` and its connection (Node's saveExport); Err is
    /// `export_busy`'s reason.
    pub(crate) fn save_export(&self, id: ExportId, host: &VsockHost) -> Result<ExportSave, String> {
        if let Some(why) = self.export_busy(id, host) {
            return Err(why);
        }
        let attached = self.exports.get(&id).and_then(|e| {
            let cid = e.conn?;
            Some((e, cid, self.conns.get(&cid)?))
        });
        let Some((e, cid, c)) = attached else {
            return Err("not attached".into());
        };
        let conn = host
            .save_conn(cid)
            .map_err(|why| format!("its connection: {why}"))?;
        let mut fids: Vec<FidSave> = c.fids.iter().map(|(n, f)| f.save(*n)).collect();
        fids.sort_by_key(|f| f.fid);
        Ok(ExportSave {
            name: e.name.to_string(),
            conn,
            msize: c.msize,
            fids,
        })
    }

    /// A restore, before the kernel runs (Node's restoreExport): serves `fs` under the saved name
    /// on `conn`, which `VsockHost::adopt` took over, with the saved fids. Open files reopen by
    /// path on a worker, and the connection reads nothing until they have. On an error `fs` goes
    /// out as a Release.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn restore_export(
        &mut self,
        host: &mut VsockHost,
        fs: Arc<dyn Fs>,
        opts: ExportOpts,
        stats: Arc<StatCounters>,
        saved: &ExportSave,
        conn: ConnId,
        now: Instant,
    ) -> Result<(ExportId, String), String> {
        self.now = Some(now);
        let refused = if self.closed {
            Some("the 9p server is closed".to_string())
        } else if self.exports.values().any(|e| *e.name == *saved.name) {
            Some(format!("export {} exists", saved.name))
        } else if !self.listening {
            host.listen(P9_PORT).err().map(|e| e.message)
        } else {
            None
        };
        if let Some(text) = refused {
            self.let_go(fs);
            return Err(text);
        }
        self.listening = true;
        let id = self.restored_id(&saved.name);
        let msize = saved.msize.clamp(MIN_MSIZE, MSIZE);
        let mut c = Conn::new();
        c.msize = msize;
        c.asm.set_max(msize);
        c.export = Some(id);
        let mut todo = Vec::new();
        for s in &saved.fids {
            self.last_stamp += 1;
            let stamp = self.last_stamp;
            let mut f = Fid::new(stamp, s.path.clone(), s.kind, stamp, Vec::new());
            if let Some(d) = &s.dir {
                c.listings.keep(s.fid, &mut f, d.clone());
            }
            f.gone = s.gone;
            f.stale = s.orphan || (s.gone && s.open.is_some());
            if !s.gone {
                f.open = s.open.filter(|_| !s.orphan);
                todo.push(Reopening {
                    fid: s.fid,
                    stamp,
                    path: s.path.clone(),
                    kind: s.kind,
                    open: f.open,
                });
            }
            c.paths += path_bytes(&f);
            c.fids.insert(s.fid, f);
        }
        let name: Arc<str> = saved.name.as_str().into();
        if !todo.is_empty() {
            self.last_seq += 1;
            let seq = self.last_seq;
            let at = (!opts.timeout.is_zero())
                .then(|| now.checked_add(opts.timeout))
                .flatten();
            c.restoring = Some((seq, at));
            let job = Job {
                export: id,
                name: name.clone(),
                conn,
                tag: NOTAG,
                seq,
                kind: REOPEN,
                fs: fs.clone(),
                work: Work::Reopen { fids: todo },
            };
            self.jobs.push((id, job));
        }
        self.exports.insert(
            id,
            Export {
                name,
                fs,
                opts,
                stats,
                conn: Some(conn),
                connected: true,
            },
        );
        self.conns.insert(conn, c);
        self.notes.push(Note::Connected(id, true));
        self.drive(conn, host, now);
        Ok((id, saved.name.clone()))
    }

    /// A restored export's id: "fsN" keeps N, and later names go on after it (Node's next).
    fn restored_id(&mut self, name: &str) -> ExportId {
        let n = name
            .strip_prefix("fs")
            .filter(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
            .and_then(|d| d.parse::<u32>().ok());
        if let Some(n) = n {
            self.next = self.next.max(n.saturating_add(1));
            if !self.exports.contains_key(&ExportId(n)) {
                return ExportId(n);
            }
        }
        let mut k = self.next;
        while self.exports.contains_key(&ExportId(k)) && k < u32::MAX {
            k += 1;
        }
        self.next = self.next.max(k.saturating_add(1));
        ExportId(k)
    }

    /// `Incoming(564)` accepts what waits; the events of its connections move them.
    pub(crate) fn on_event(&mut self, ev: &Event, host: &mut VsockHost, now: Instant) {
        self.now = Some(now);
        match ev {
            Event::Incoming(P9_PORT) => {
                while let Some(id) = host.accept(P9_PORT) {
                    self.conns.insert(id, Conn::new());
                    self.drive(id, host, now);
                }
            }
            Event::Readable(id) | Event::Writable(id) | Event::Closed(id)
                if self.conns.contains_key(id) =>
            {
                self.drive(*id, host, now);
            }
            _ => {}
        }
    }

    /// Commit: a worker's result changes the fids (unless the request was flushed) and is answered.
    pub(crate) fn done(&mut self, d: Done, host: &mut VsockHost, now: Instant) {
        self.now = Some(now);
        let Done {
            export,
            name,
            conn: cid,
            tag,
            seq,
            kind,
            outcome,
            written,
            log,
        } = d;
        if let Some(text) = log {
            (self.log)(&format!("[9p] {name}: {text}"));
        }
        if let Some(e) = self.exports.get(&export) {
            e.stats.bytes_written.fetch_add(written, Relaxed);
        }
        if kind == REOPEN {
            return self.reopened(cid, seq, outcome, &name, host, now);
        }
        let run = match self.conns.get_mut(&cid) {
            Some(c) if !c.ended => {
                if c.by_tag.get(&tag) == Some(&seq) {
                    c.by_tag.remove(&tag);
                }
                c.running.remove(&seq)
            }
            _ => None,
        };
        let Some(run) = run else {
            self.release(outcome_files(outcome));
            return;
        };
        let reply = self.commit(cid, tag, kind, outcome, !run.dead);
        // The backend call has returned and its marks are made: only now does the gate open.
        if let Some(c) = self.conns.get_mut(&cid) {
            if let Some(alone) = run.gate {
                c.gate.leave(alone);
            }
            if let Some(id) = run.chain {
                c.end_turn(id, seq);
            }
        }
        if !run.dead {
            self.send(cid, reply, run.slot);
        }
        self.drive(cid, host, now);
    }

    /// Runs the timers due at `now`: requests past their timeout answer ETIMEDOUT.
    pub(crate) fn on_timer(&mut self, host: &mut VsockHost, now: Instant) {
        self.now = Some(now);
        let ids: Vec<ConnId> = self.conns.keys().copied().collect();
        for cid in ids {
            let late = self.restore_late(cid, now);
            if self.expire(cid, now) || late {
                self.drive(cid, host, now);
            }
        }
    }

    /// The earliest request timeout, for the loop's poll.
    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        let restoring = |c: &Conn| c.restoring.and_then(|(_, at)| at);
        self.conns
            .values()
            .filter(|c| !c.ended)
            .flat_map(|c| {
                c.running
                    .values()
                    .filter_map(|r| r.deadline)
                    .chain(restoring(c))
            })
            .min()
    }

    pub(crate) fn take_jobs(&mut self) -> Vec<(ExportId, Job)> {
        std::mem::take(&mut self.jobs)
    }

    pub(crate) fn take_notes(&mut self) -> Vec<Note> {
        std::mem::take(&mut self.notes)
    }

    /// A restore's reopen job came back: the fids take their directories and files, and the
    /// connection starts reading. One that comes after its timeout lets its files go.
    fn reopened(
        &mut self,
        cid: ConnId,
        seq: u64,
        outcome: Result<Outcome, FsError>,
        name: &str,
        host: &mut VsockHost,
        now: Instant,
    ) {
        let ours = |c: &&mut Conn| !c.ended && c.restoring.is_some_and(|(s, _)| s == seq);
        let Some(c) = self.conns.get_mut(&cid).filter(ours) else {
            self.release(outcome_files(outcome));
            return;
        };
        c.restoring = None;
        let mut gone = Vec::new();
        match outcome {
            Ok(Outcome::Reopened { fids, panic }) => {
                if let Some(text) = panic {
                    (self.log)(&format!("[9p] {name}: restore: panic: {text}"));
                }
                for r in fids {
                    c.take_reopened(r, &mut gone);
                }
            }
            other => {
                gone.extend(outcome_files(other));
                c.reopen_failed();
            }
        }
        self.release(gone);
        self.drive(cid, host, now);
    }

    /// A reopen job past the export's timeout: its fids lose their paths and files, and the
    /// connection starts reading; its late result lets its files go.
    fn restore_late(&mut self, cid: ConnId, now: Instant) -> bool {
        let due = |c: &&mut Conn| {
            !c.ended
                && c.restoring
                    .is_some_and(|(_, at)| at.is_some_and(|at| at <= now))
        };
        let Some(c) = self.conns.get_mut(&cid).filter(due) else {
            return false;
        };
        c.restoring = None;
        c.reopen_failed();
        true
    }

    /// Every export removed, every connection reset, the listener closed; `add` fails after.
    pub(crate) fn shutdown(&mut self, host: &mut VsockHost) {
        self.closed = true;
        let ids: Vec<ExportId> = self.exports.keys().copied().collect();
        for id in ids {
            self.drop_export(id, host);
        }
        let conns: Vec<ConnId> = self.conns.keys().copied().collect();
        for cid in conns {
            if let Some(now) = self.now {
                host.reset(cid, now);
            }
            let files = self.wind_down(cid);
            self.release(files);
            self.release_if_closed(cid, host);
        }
        if std::mem::take(&mut self.listening) {
            host.unlisten(P9_PORT);
        }
    }

    /// Parsed requests waiting for a slot, on every connection.
    #[cfg(test)]
    pub(crate) fn waiting(&self) -> usize {
        self.conns.values().map(|c| c.queue.len()).sum()
    }

    /// Each live connection's sizes.
    #[cfg(test)]
    pub(crate) fn sizes(&self) -> Vec<(ConnId, Sizes)> {
        self.conns
            .iter()
            .filter(|(_, c)| !c.ended)
            .map(|(id, c)| {
                let files = c.fids.values().filter(|f| f.file.is_some()).count();
                let lists = c.fids.values().filter_map(|f| f.dir.as_deref());
                let held = c.fids.values().map(path_bytes).sum::<usize>()
                    + lists.clone().map(listing_bytes).sum::<usize>();
                let slot = |slot: bool| c.out.iter().filter(move |r| r.slot == slot);
                let out = |r: &&Running| !r.dead && matches!(r.at, Park::Out);
                let s = Sizes {
                    msize: c.msize,
                    fids: c.fids.len(),
                    files: (files, c.files),
                    held: (held, c.paths + c.listings.bytes),
                    listed: (lists.count(), c.listings.order.len()),
                    slot_bytes: slot(true).map(|r| r.bytes.len()).sum(),
                    others: slot(false).count(),
                    window: c.window,
                    running: c.running.len(),
                    live_out: c.running.values().filter(out).count(),
                    gate: (c.gate.shared, c.gate.alone, c.gate.waiting.len()),
                    queued: c.queue.len(),
                };
                (*id, s)
            })
            .collect()
    }

    fn drop_export(&mut self, id: ExportId, host: &mut VsockHost) {
        let Some(e) = self.exports.remove(&id) else {
            return;
        };
        let mut files = Vec::new();
        if let Some(cid) = e.conn
            && self.conns.contains_key(&cid)
        {
            // A connection exists only after `on_event`, which set `now`.
            if let Some(now) = self.now {
                host.reset(cid, now);
            }
            files = self.wind_down(cid);
            self.release_if_closed(cid, host);
        }
        let (mine, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut self.jobs)
            .into_iter()
            .partition(|(x, _)| *x == id);
        self.jobs = rest;
        // Each job's Fs is a clone of `e.fs`, which is still held: none of these drops is the last.
        for (_, job) in mine {
            files.extend(job.into_files());
        }
        let close = !self.exports.values().any(|x| same_fs(&x.fs, &e.fs));
        self.notes.push(Note::Release(Release {
            files,
            fs: Some(e.fs),
            close,
        }));
    }

    /// Moves what can move on `cid`: replies into vsock, waiting requests into the window, bytes in.
    fn drive(&mut self, cid: ConnId, host: &mut VsockHost, now: Instant) {
        loop {
            let mut moved = self.write_out(cid, host, now);
            moved |= self.start_queued(cid, now);
            moved |= self.read_in(cid, host, now);
            if !moved {
                break;
            }
        }
        self.release_if_closed(cid, host);
    }

    fn write_out(&mut self, cid: ConnId, host: &mut VsockHost, now: Instant) -> bool {
        let Some(c) = self.conns.get_mut(&cid) else {
            return false;
        };
        let mut moved = false;
        while let Some(r) = c.out.front() {
            let wrote = host.write(cid, &r.bytes[c.out_at..], now);
            let (len, slot) = (r.bytes.len(), r.slot);
            match wrote {
                Ok(n) => {
                    c.out_at += n;
                    if c.out_at < len {
                        // Writable comes with the credit.
                        break;
                    }
                    c.out.pop_front();
                    c.out_at = 0;
                    if slot {
                        c.window = c.window.saturating_sub(1);
                    }
                    moved = true;
                }
                Err(_) => {
                    c.broken = true;
                    for r in c.out.drain(..) {
                        if r.slot {
                            c.window = c.window.saturating_sub(1);
                        }
                    }
                    c.out_at = 0;
                    moved = true;
                }
            }
        }
        moved
    }

    /// Lets in what may go, then starts waiting requests while the window has room.
    fn start_queued(&mut self, cid: ConnId, now: Instant) -> bool {
        let mut moved = false;
        loop {
            moved |= self.admit(cid);
            let Some(c) = self.conns.get_mut(&cid) else {
                break;
            };
            if c.ended || c.export.is_none() || c.window >= WINDOW || c.running.len() >= MAX_JOBS {
                break;
            }
            let Some((tag, frame)) = c.queue.pop_front() else {
                break;
            };
            c.window += 1;
            moved = true;
            self.start(cid, tag, frame, now);
        }
        moved
    }

    /// A request takes its window slot: its timeout starts, and a path request passes the gate or
    /// waits there in order.
    fn start(&mut self, cid: ConnId, tag: u16, frame: Vec<u8>, now: Instant) {
        let Some(c) = self.conns.get_mut(&cid) else {
            return;
        };
        let Some(e) = c.export.and_then(|id| self.exports.get(&id)) else {
            c.window = c.window.saturating_sub(1);
            return;
        };
        let kind = frame[4];
        let limit = e.opts.timeout;
        self.last_seq += 1;
        let seq = self.last_seq;
        let mut r = Running {
            tag,
            kind,
            dead: false,
            slot: true,
            deadline: if limit.is_zero() {
                None
            } else {
                now.checked_add(limit)
            },
            gate: None,
            chain: None,
            at: Park::Out,
        };
        c.by_tag.insert(tag, seq);
        if PATH_OPS.contains(&kind) {
            let alone = SWAP_OPS.contains(&kind);
            if !c.gate.waiting.is_empty() || !c.gate.open_to(alone) {
                r.at = Park::Gate(frame, alone);
                c.running.insert(seq, r);
                c.gate.waiting.push_back(seq);
                return;
            }
            c.gate.enter(alone);
            r.gate = Some(alone);
        }
        c.running.insert(seq, r);
        self.plan_one(cid, seq, &frame);
    }

    /// Lets in, in order, the requests the gate now admits and the chains' next turns.
    fn admit(&mut self, cid: ConnId) -> bool {
        let mut moved = false;
        while let Some(next) = self.next_in(cid) {
            moved = true;
            match next {
                Next::Plan(seq, frame) => self.plan_one(cid, seq, &frame),
                Next::Turn(seq, turn) => self.take_turn(cid, seq, turn),
            }
        }
        moved
    }

    /// The next request that may go on `cid`: the gate's first waiting one, else a chain's next.
    fn next_in(&mut self, cid: ConnId) -> Option<Next> {
        let c = self.conns.get_mut(&cid).filter(|c| !c.ended)?;
        if let Some(&seq) = c.gate.waiting.front()
            && let Some(r) = c.running.get_mut(&seq)
            && let Park::Gate(frame, alone) = &mut r.at
            && c.gate.open_to(*alone)
        {
            let (frame, alone) = (std::mem::take(frame), *alone);
            r.at = Park::Out;
            r.gate = Some(alone);
            c.gate.waiting.pop_front();
            c.gate.enter(alone);
            return Some(Next::Plan(seq, frame));
        }
        loop {
            let id = *c.chains.iter().find(|(_, ch)| ch.head.is_none())?.0;
            let ch = c.chains.get_mut(&id)?;
            let Some(seq) = ch.waiting.pop_front() else {
                c.chains.remove(&id);
                continue;
            };
            ch.head = Some(seq);
            if let Some(r) = c.running.get_mut(&seq)
                && let Park::Chain(turn) = &mut r.at
            {
                let turn = std::mem::replace(turn, Turn::Empty);
                r.at = Park::Out;
                return Some(Next::Turn(seq, turn));
            }
            // Not a waiting request (unparked ones leave the list): the chain goes on.
            ch.head = None;
        }
    }

    /// Plan of a request past its gate: answered now, handed out, or put on its fid's chain.
    fn plan_one(&mut self, cid: ConnId, seq: u64, frame: &[u8]) {
        let Some(c) = self.conns.get_mut(&cid) else {
            return;
        };
        let Some((id, e)) = c.export.and_then(|id| Some((id, self.exports.get(&id)?))) else {
            return;
        };
        let (kind, tag) = (frame[4], u16::from_le_bytes([frame[5], frame[6]]));
        let job = |work| Job {
            export: id,
            name: e.name.clone(),
            conn: cid,
            tag,
            seq,
            kind,
            fs: e.fs.clone(),
            work,
        };
        match plan(c, e, &mut self.notes, kind, &frame[HDR..]) {
            Ok(Plan::Now(w)) => self.answer(cid, seq, w.finish(kind.wrapping_add(1), tag)),
            Ok(Plan::Work(work)) => {
                let job = job(work);
                self.hand_out(cid, seq, job);
            }
            Ok(Plan::Ordered(chain, work)) => {
                let turn = work.map_or(Turn::Empty, |w| Turn::Job(job(w)));
                self.enqueue(cid, seq, chain, turn);
            }
            Err(err) => {
                if err.reported() {
                    (self.log)(&format!("[9p] {}: {}: {err}", e.name, msg_name(kind)));
                }
                self.answer(cid, seq, error_reply(tag, err.errno.linux()));
            }
        }
    }

    /// An ordered request joins its fid's chain: it goes now if the chain is idle, else waits.
    fn enqueue(&mut self, cid: ConnId, seq: u64, id: u64, turn: Turn) {
        let Some(c) = self.conns.get_mut(&cid) else {
            self.release(turn.into_files());
            return;
        };
        let Some(r) = c.running.get_mut(&seq) else {
            self.release(turn.into_files());
            return;
        };
        r.chain = Some(id);
        let ch = c.chains.entry(id).or_default();
        if ch.head.is_none() && ch.waiting.is_empty() {
            ch.head = Some(seq);
            self.take_turn(cid, seq, turn);
        } else {
            ch.waiting.push_back(seq);
            r.at = Park::Chain(turn);
        }
    }

    /// A chain head's turn: its job is handed out, or it is answered empty.
    fn take_turn(&mut self, cid: ConnId, seq: u64, turn: Turn) {
        match turn {
            Turn::Job(job) => self.hand_out(cid, seq, job),
            Turn::Empty => {
                let r = self.conns.get(&cid).and_then(|c| c.running.get(&seq));
                if let Some((tag, kind)) = r.map(|r| (r.tag, r.kind)) {
                    let reply = Writer::new().finish(kind.wrapping_add(1), tag);
                    self.answer(cid, seq, reply);
                }
            }
        }
    }

    fn hand_out(&mut self, cid: ConnId, seq: u64, job: Job) {
        if let Some(r) = self
            .conns
            .get_mut(&cid)
            .and_then(|c| c.running.get_mut(&seq))
        {
            r.at = Park::Out;
        }
        self.jobs.push((job.export, job));
    }

    /// A request answered on the loop: it leaves the gate and its chain.
    fn answer(&mut self, cid: ConnId, seq: u64, reply: Vec<u8>) {
        let Some(c) = self.conns.get_mut(&cid) else {
            return;
        };
        let Some(r) = c.running.remove(&seq) else {
            return;
        };
        if c.by_tag.get(&r.tag) == Some(&seq) {
            c.by_tag.remove(&r.tag);
        }
        if let Some(alone) = r.gate {
            c.gate.leave(alone);
        }
        if let Some(id) = r.chain {
            c.end_turn(id, seq);
        }
        if !r.dead {
            self.send(cid, reply, r.slot);
        }
    }

    /// Requests on `cid` past their timeout answer ETIMEDOUT with a log line; one that had not
    /// been handed out never runs, and a hung chain head lets the next go.
    fn expire(&mut self, cid: ConnId, now: Instant) -> bool {
        let Some(c) = self.conns.get_mut(&cid).filter(|c| !c.ended) else {
            return false;
        };
        let mut due: Vec<u64> = c
            .running
            .iter()
            .filter(|(_, r)| r.deadline.is_some_and(|d| d <= now))
            .map(|(seq, _)| *seq)
            .collect();
        if due.is_empty() {
            return false;
        }
        due.sort_unstable();
        let Some(e) = c.export.and_then(|id| self.exports.get(&id)) else {
            return false;
        };
        let ms = e.opts.timeout.as_millis();
        let mut replies = Vec::new();
        let mut files = Vec::new();
        for seq in due {
            let Some(r) = c.running.get_mut(&seq) else {
                continue;
            };
            r.deadline = None;
            if !r.dead {
                r.dead = true;
                let what = msg_name(r.kind);
                (self.log)(&format!(
                    "[9p] {}: {what}: the handler did not answer within {ms} ms; the guest gets ETIMEDOUT",
                    e.name
                ));
                replies.push((
                    error_reply(r.tag, Errno::Etimedout.linux()),
                    std::mem::take(&mut r.slot),
                ));
                if c.by_tag.get(&r.tag) == Some(&seq) {
                    c.by_tag.remove(&r.tag);
                }
            }
            match (matches!(r.at, Park::Out), r.chain) {
                (true, Some(id)) => c.end_turn(id, seq),
                (true, None) => {}
                (false, _) => files.extend(c.unpark(seq)),
            }
        }
        for (reply, slot) in replies {
            self.send(cid, reply, slot);
        }
        self.release(files);
        true
    }

    /// Bytes from vsock into frames while the session takes them.
    fn read_in(&mut self, cid: ConnId, host: &mut VsockHost, now: Instant) -> bool {
        let mut moved = false;
        loop {
            let Some(c) = self.conns.get_mut(&cid) else {
                return moved;
            };
            if c.ended
                || c.restoring.is_some()
                || c.queue.len() >= QUEUE
                || c.out.len() >= MAX_REPLIES
            {
                return moved;
            }
            match c.asm.next() {
                Some(Ok(frame)) => {
                    moved = true;
                    self.frame(cid, frame);
                    continue;
                }
                Some(Err(msg)) => {
                    let who = c
                        .export
                        .and_then(|id| self.exports.get(&id))
                        .map_or_else(|| "connection".to_string(), |e| e.name.to_string());
                    (self.log)(&format!("[9p] {who}: {msg}; resetting"));
                    host.reset(cid, now);
                    let files = self.wind_down(cid);
                    self.release(files);
                    return true;
                }
                None => {}
            }
            let max = c.msize as usize;
            match host.read(cid, max, now) {
                Got::Bytes(b) => {
                    c.asm.push(&b);
                    moved = true;
                }
                Got::Wait => return moved,
                Got::Eof => {
                    host.close(cid, now);
                    let files = self.wind_down(cid);
                    self.release(files);
                    return true;
                }
                Got::Reset(_) => {
                    let files = self.wind_down(cid);
                    self.release(files);
                    return true;
                }
            }
        }
    }

    /// One frame off the wire: Tflush at once; before an attach, Tversion and the binding Tattach;
    /// the rest waits for a slot.
    fn frame(&mut self, cid: ConnId, frame: Vec<u8>) {
        let Some(c) = self.conns.get_mut(&cid) else {
            return;
        };
        let kind = frame[4];
        let tag = u16::from_le_bytes([frame[5], frame[6]]);
        let bound = c.export;
        if let Some(e) = bound.and_then(|id| self.exports.get(&id)) {
            e.stats.requests.fetch_add(1, Relaxed);
        }
        if kind == T_FLUSH {
            let mut freed = Vec::new();
            if let Some(old) = frame.get(HDR..HDR + 2) {
                let old = u16::from_le_bytes([old[0], old[1]]);
                match c.queue.iter().position(|(t, _)| *t == old) {
                    Some(i) => drop(c.queue.remove(i)),
                    None => freed = c.flush(old),
                }
            }
            self.release(freed);
            self.send(cid, Writer::new().finish(R_FLUSH, tag), false);
            return;
        }
        if bound.is_some() {
            c.queue.push_back((tag, frame));
            return;
        }
        match kind {
            T_VERSION => {
                let mut r = Reader::new(&frame[HDR..]);
                let parsed = r.u32().and_then(|m| Ok((m, string(&mut r)?)));
                let reply = match parsed {
                    Ok((m, v)) => {
                        c.msize = m.clamp(MIN_MSIZE, MSIZE);
                        c.asm.set_max(c.msize);
                        version_body(c.msize, v).finish(R_VERSION, tag)
                    }
                    Err(Short) => error_reply(tag, Errno::Eproto.linux()),
                };
                self.send(cid, reply, false);
            }
            T_ATTACH => self.bind(cid, tag, frame),
            T_AUTH => self.send(cid, error_reply(tag, Errno::Eopnotsupp.linux()), false),
            _ => self.send(cid, error_reply(tag, Errno::Ebadf.linux()), false),
        }
    }

    /// The first Tattach binds the connection to the export it names; any other connection gets
    /// EBUSY, for good.
    fn bind(&mut self, cid: ConnId, tag: u16, frame: Vec<u8>) {
        let mut r = Reader::new(&frame[HDR..]);
        let aname = (|| {
            r.u32()?;
            r.u32()?;
            string(&mut r)?;
            string(&mut r)
        })()
        .ok();
        let found = aname.and_then(|a| {
            self.exports
                .iter()
                .find(|(_, e)| e.name.as_bytes() == a)
                .map(|(id, _)| *id)
        });
        let Some((id, e)) = found.and_then(|id| Some((id, self.exports.get_mut(&id)?))) else {
            (self.log)("[9p] attach to a file system that is not served");
            self.send(cid, error_reply(tag, Errno::Enoent.linux()), false);
            return;
        };
        if e.conn.is_some() {
            let line = format!("[9p] {}: attach from a second connection refused", e.name);
            (self.log)(&line);
            self.send(cid, error_reply(tag, Errno::Ebusy.linux()), false);
            return;
        }
        e.conn = Some(cid);
        e.connected = true;
        e.stats.requests.fetch_add(1, Relaxed);
        self.notes.push(Note::Connected(id, true));
        if let Some(c) = self.conns.get_mut(&cid) {
            c.export = Some(id);
            c.queue.push_back((tag, frame));
        }
    }

    /// A reply onto the connection's queue for vsock; one for an ended session is dropped.
    fn send(&mut self, cid: ConnId, bytes: Vec<u8>, slot: bool) {
        let Some(c) = self.conns.get_mut(&cid) else {
            return;
        };
        if c.ended {
            return;
        }
        if c.broken {
            if slot {
                c.window = c.window.saturating_sub(1);
            }
            return;
        }
        if let Some(e) = c.export.and_then(|id| self.exports.get(&id)) {
            match bytes[4] {
                R_LERROR => {
                    e.stats.errors.fetch_add(1, Relaxed);
                }
                R_READ => {
                    let n = bytes.len().saturating_sub(HDR + 4) as u64;
                    e.stats.bytes_read.fetch_add(n, Relaxed);
                }
                _ => {}
            }
        }
        c.out.push_back(Reply { bytes, slot });
    }

    /// Commit of one result; the reply frame (dropped by the caller for a flushed request).
    fn commit(
        &mut self,
        cid: ConnId,
        tag: u16,
        kind: u8,
        outcome: Result<Outcome, FsError>,
        live: bool,
    ) -> Vec<u8> {
        let reply = kind.wrapping_add(1);
        let o = match outcome {
            Ok(o) => o,
            Err(e) => return error_reply(tag, e.errno.linux()),
        };
        let Some(c) = self.conns.get_mut(&cid) else {
            self.release(outcome_files(Ok(o)));
            return error_reply(tag, Errno::Ebadf.linux());
        };
        let (max_fids, max_files, max_bytes) = c
            .export
            .and_then(|id| self.exports.get(&id))
            .map_or((usize::MAX, usize::MAX, usize::MAX), |e| {
                (e.opts.fids, e.opts.open_files, e.opts.fid_bytes)
            });
        let enfile = |c: &Conn, n: u32| !c.fids.contains_key(&n) && c.fids.len() >= max_fids;
        // A walk's new path past the byte cap (the fid it replaces gives its bytes back).
        let too_long = |c: &Conn, n: u32, path: &str, ids: &[DirId]| {
            let old = c.fids.get(&n).map_or(0, path_bytes);
            let new = path.len() + std::mem::size_of_val(ids);
            c.paths.saturating_sub(old).saturating_add(new) > max_bytes
        };
        let mut gone = Vec::new();
        let mut w = Writer::new();
        let mut refused = None;
        match o {
            Outcome::Body(body) => w = body,
            Outcome::Attach { fid, qid, id } => {
                if live && enfile(c, fid) {
                    refused = Some(Errno::Enfile);
                } else if live {
                    self.last_stamp += 1;
                    let s = self.last_stamp;
                    let root = Fid::new(s, "/".to_string(), FileKind::Dir, s, vec![id]);
                    gone.extend(c.put_fid(fid, root));
                }
                w.qid(&qid);
            }
            Outcome::Walk {
                newfid,
                path,
                kind,
                qids,
                whole,
                ids,
            } => {
                if live && whole && (enfile(c, newfid) || too_long(c, newfid, &path, &ids)) {
                    refused = Some(Errno::Enfile);
                } else if live && whole {
                    // A fid replaced here (newfid in use, or walked in place) lets its file go
                    // and hands on its chain.
                    self.last_stamp += 1;
                    let s = self.last_stamp;
                    let chain = c.fids.get(&newfid).map_or(s, |f| f.chain);
                    gone.extend(c.put_fid(newfid, Fid::new(s, path, kind, chain, ids)));
                }
                w.u16(qids.len() as u16);
                for q in &qids {
                    w.qid(q);
                }
            }
            Outcome::Open {
                fid,
                stamp,
                kind,
                file,
                how,
                qid,
            } => {
                let Conn {
                    fids,
                    files,
                    listings,
                    ..
                } = &mut *c;
                match fids.get_mut(&fid).filter(|f| live && f.stamp == stamp) {
                    Some(f) if file.is_some() && f.file.is_none() && *files >= max_files => {
                        gone.extend(file);
                        refused = Some(Errno::Emfile);
                    }
                    Some(f) => {
                        if let Some(file) = file {
                            match f.file.replace(file) {
                                Some(old) => gone.push(old),
                                None => *files += 1,
                            }
                            f.open = how;
                        }
                        f.kind = kind;
                        listings.clear(f);
                    }
                    None => gone.extend(file),
                }
                w.qid(&qid).u32(0);
            }
            Outcome::Create {
                fid,
                stamp,
                path,
                file,
                how,
                qid,
            } => {
                let Conn {
                    fids, files, paths, ..
                } = &mut *c;
                match fids.get_mut(&fid).filter(|f| live && f.stamp == stamp) {
                    Some(f) if f.file.is_none() && *files >= max_files => {
                        gone.push(file);
                        refused = Some(Errno::Emfile);
                    }
                    Some(f) => {
                        match f.file.replace(file) {
                            Some(old) => gone.push(old),
                            None => *files += 1,
                        }
                        *paths = paths.saturating_sub(path_bytes(f));
                        f.path = path;
                        *paths += path_bytes(f);
                        f.kind = FileKind::File;
                        f.open = Some(how);
                    }
                    None => gone.push(file),
                }
                w.qid(&qid).u32(0);
            }
            // The marks are made whether or not the request was flushed: the name is gone.
            Outcome::Removed { path, was } => {
                c.orphan(&path);
                c.invalidate(&path, dir_id(&was));
            }
            Outcome::Renamed {
                from,
                to,
                was,
                over,
                above,
            } => {
                // Two names of one file or directory (a hard link, another spelling): nothing was
                // replaced. Fids follow the rename even when the request was flushed.
                let same = was.ino.is_some()
                    && over
                        .as_ref()
                        .is_some_and(|o| o.ino == was.ino && o.dev == was.dev);
                if !same {
                    c.orphan(&to);
                    c.invalidate(&to, over.as_ref().and_then(dir_id));
                }
                c.renamed(&from, &to, dir_id(&was), &above);
            }
            Outcome::Listed {
                fid,
                stamp,
                path,
                list,
                offset,
                count,
            } => {
                let dots = |name: &str| FsDirEntry {
                    name: name.to_string(),
                    kind: FileKind::Dir,
                    ino: None,
                    dev: None,
                };
                let mut all = vec![dots("."), dots("..")];
                all.extend(list);
                w = readdir_body(&path, &all, offset, count, c.msize);
                let end = at_end(&all, offset);
                let Conn { fids, listings, .. } = &mut *c;
                if let Some(f) = fids.get_mut(&fid).filter(|f| f.stamp == stamp) {
                    if end {
                        listings.clear(f);
                    } else {
                        listings.keep(fid, f, all);
                    }
                }
            }
            // `done` takes these before a commit; one here lets its files go.
            o @ Outcome::Reopened { .. } => gone.extend(outcome_files(Ok(o))),
        }
        c.trim(max_bytes);
        self.release(gone);
        match refused {
            Some(errno) => error_reply(tag, errno.linux()),
            None => w.finish(reply, tag),
        }
    }

    /// The session ends: no more reading or replies; running requests lose their results; its
    /// files are returned; its export hears of it.
    fn wind_down(&mut self, cid: ConnId) -> Vec<Arc<dyn FsFile>> {
        let Some(c) = self.conns.get_mut(&cid) else {
            return Vec::new();
        };
        if c.ended {
            return Vec::new();
        }
        c.ended = true;
        c.restoring = None;
        c.queue.clear();
        c.out.clear();
        c.out_at = 0;
        c.window = 0;
        c.by_tag.clear();
        // Requests at the gate or on a chain never run; those on workers lose their results.
        let parked: Vec<u64> = c
            .running
            .iter()
            .filter(|(_, r)| !matches!(r.at, Park::Out))
            .map(|(seq, _)| *seq)
            .collect();
        let mut files = Vec::new();
        for seq in parked {
            files.extend(c.unpark(seq));
        }
        c.gate = Gate::default();
        c.chains.clear();
        for r in c.running.values_mut() {
            r.dead = true;
            r.slot = false;
            r.deadline = None;
        }
        files.extend(c.drop_fids());
        if let Some(e) = c.export.and_then(|id| self.exports.get_mut(&id))
            && e.conn == Some(cid)
            && std::mem::take(&mut e.connected)
        {
            let id = c.export.unwrap_or(ExportId(0));
            self.notes.push(Note::Connected(id, false));
        }
        files
    }

    /// An ended connection whose vsock end is closed is let go.
    fn release_if_closed(&mut self, cid: ConnId, host: &mut VsockHost) {
        if self.conns.get(&cid).is_some_and(|c| c.ended) && host.state(cid) == ConnState::Closed {
            host.release(cid);
            self.conns.remove(&cid);
        }
    }

    fn release(&mut self, files: Vec<Arc<dyn FsFile>>) {
        if !files.is_empty() {
            self.notes.push(Note::Release(Release::of_files(files)));
        }
    }
}

impl Fid {
    fn new(stamp: u64, path: String, kind: FileKind, chain: u64, ids: Vec<DirId>) -> Fid {
        Fid {
            stamp,
            path,
            kind,
            file: None,
            dir: None,
            listed: 0,
            chain,
            ids,
            gone: false,
            open: None,
            orphan: false,
            stale: false,
        }
    }

    /// The fid as a snapshot keeps it (Node's Session.save).
    fn save(&self, fid: u32) -> FidSave {
        let file = self.file.is_some();
        FidSave {
            fid,
            path: self.path.clone(),
            kind: self.kind,
            open: self.open.filter(|_| file && !self.orphan),
            orphan: (file && (self.orphan || self.open.is_none())) || self.stale,
            gone: self.gone,
            dir: self.dir.clone(),
        }
    }
}

/// ESTALE for a file operation on a fid restored without its file (Node's fileOf).
fn not_reopened(f: &Fid) -> Result<(), FsError> {
    if f.stale {
        let text = format!("{}: the file open before the snapshot is gone", f.path);
        return Err(FsError::new(Errno::Estale, text));
    }
    Ok(())
}

/// The files a result holds (an open or create whose fid is gone).
fn outcome_files(o: Result<Outcome, FsError>) -> Vec<Arc<dyn FsFile>> {
    match o {
        Ok(Outcome::Open { file: Some(f), .. } | Outcome::Create { file: f, .. }) => vec![f],
        Ok(Outcome::Reopened { fids, .. }) => fids.into_iter().filter_map(|r| r.file).collect(),
        _ => Vec::new(),
    }
}

/// Plan of one request on its session: parse with checks, the fids, the read-only rule.
fn plan(
    c: &mut Conn,
    e: &Export,
    notes: &mut Vec<Note>,
    kind: u8,
    body: &[u8],
) -> Result<Plan, FsError> {
    let mut r = Reader::new(body);
    let empty = || Ok(Plan::Now(Writer::new()));
    if e.opts.read_only {
        let flags = match kind {
            T_LOPEN => Reader::new(body.get(4..).unwrap_or_default()).u32()?,
            _ => 0,
        };
        if MUTATING.contains(&kind) || (kind == T_LOPEN && flags & (O_ACCMODE | O_TRUNC) != 0) {
            return Err(FsError::of(Errno::Erofs));
        }
        if kind == T_REMOVE {
            // The fid goes away as Tremove's would, and the answer is EROFS.
            let f = c.take_fid(r.u32()?)?;
            if let Some(file) = f.file {
                notes.push(Note::Release(Release::of_files(vec![file])));
            }
            return Err(FsError::of(Errno::Erofs));
        }
    }
    Ok(Plan::Work(match kind {
        T_VERSION => {
            // A second Tversion: a new session on this connection.
            let m = r.u32()?;
            let v = string(&mut r)?;
            c.msize = m.min(c.msize).max(MIN_MSIZE);
            c.asm.set_max(c.msize);
            let files = c.drop_fids();
            if !files.is_empty() {
                notes.push(Note::Release(Release::of_files(files)));
            }
            return Ok(Plan::Now(version_body(c.msize, v)));
        }
        T_AUTH | T_MKNOD | T_XATTRWALK | T_XATTRCREATE => {
            return Err(FsError::of(Errno::Eopnotsupp));
        }
        T_ATTACH => {
            // The guest attaches again for each uid it acts as (access=client).
            let fid = r.u32()?;
            r.u32()?;
            string(&mut r)?;
            if string(&mut r)? != e.name.as_bytes() {
                return Err(FsError::new(
                    Errno::Enoent,
                    "an attach to another file system on this connection",
                ));
            }
            room_for_fid(c, e, fid)?;
            Work::Attach { fid }
        }
        T_WALK => {
            let fid = r.u32()?;
            let newfid = r.u32()?;
            let n = r.u16()?;
            let f = c.fid(fid)?;
            fresh(f)?;
            room_for_fid(c, e, newfid)?;
            // A qid per name: names past what one reply of msize holds are not walked.
            let fit = (c.msize as usize - HDR - 2) / 13;
            let mut names = Vec::new();
            for _ in 0..usize::from(n).min(fit) {
                match name(&mut r) {
                    Err(e) if e.errno == Errno::Einval => {
                        names.push(Err(e));
                        break;
                    }
                    got => names.push(got),
                }
            }
            Work::Walk {
                newfid,
                path: f.path.clone(),
                kind: f.kind,
                names,
                n: usize::from(n),
                ids: f.ids.clone(),
            }
        }
        T_CLUNK => {
            let f = c.take_fid(r.u32()?)?;
            let work = f.file.map(|file| Work::Clunk { file });
            return Ok(Plan::Ordered(f.chain, work));
        }
        T_REMOVE => {
            let f = c.take_fid(r.u32()?)?;
            let work = Work::Remove {
                dir: f.kind == FileKind::Dir,
                file: f.file,
                path: f.path,
                gone: f.gone,
            };
            return Ok(Plan::Ordered(f.chain, Some(work)));
        }
        T_STATFS => {
            c.fid(r.u32()?)?;
            Work::Statfs
        }
        T_LOPEN => {
            let fid = r.u32()?;
            let f = c.fid(fid)?;
            fresh(f)?;
            let flags = r.u32()?;
            let dir = f.kind == FileKind::Dir;
            if !dir {
                room_for_file(c, e, f)?;
            }
            Work::Lopen {
                fid,
                stamp: f.stamp,
                path: f.path.clone(),
                flags,
                dir,
            }
        }
        T_LCREATE => {
            let fid = r.u32()?;
            let d = c.dir(fid)?;
            let name = name(&mut r)?;
            let flags = r.u32()?;
            let mode = r.u32()?;
            check_name(&name)?;
            room_for_file(c, e, d)?;
            let path = join(&d.path, &name);
            room_for_bytes(c, e, path.len() - d.path.len())?;
            Work::Lcreate {
                fid,
                stamp: d.stamp,
                path,
                flags,
                mode,
            }
        }
        T_MKDIR | T_SYMLINK => {
            let d = c.dir(r.u32()?)?;
            let name = name(&mut r)?;
            check_name(&name)?;
            let path = join(&d.path, &name);
            if kind == T_MKDIR {
                Work::Mkdir {
                    path,
                    mode: r.u32()? & 0o7777,
                }
            } else {
                Work::Symlink {
                    path,
                    target: self::name(&mut r)?,
                }
            }
        }
        T_LINK => {
            // Tlink dfid fid name: a new name in the directory dfid for the file fid.
            let d = c.dir(r.u32()?)?;
            let f = c.fid(r.u32()?)?;
            let name = name(&mut r)?;
            check_name(&name)?;
            not_reopened(f)?;
            fresh(f)?;
            // Regular files only: a hard link to a symlink is one some hosts' link(2) follows.
            if f.kind != FileKind::File {
                let what = if f.kind == FileKind::Dir {
                    "dir"
                } else {
                    "symlink"
                };
                return Err(FsError::new(
                    Errno::Eperm,
                    format!("a hard link to a {what}"),
                ));
            }
            Work::Link {
                target: f.path.clone(),
                path: join(&d.path, &name),
            }
        }
        T_UNLINKAT => {
            let d = c.dir(r.u32()?)?;
            let name = name(&mut r)?;
            let flags = r.u32()?;
            check_name(&name)?;
            Work::Unlink {
                path: join(&d.path, &name),
                dir: flags & AT_REMOVEDIR != 0,
            }
        }
        T_RENAMEAT | T_RENAME => {
            let (from, to, above) = if kind == T_RENAMEAT {
                let od = c.dir(r.u32()?)?.path.clone();
                let on = name(&mut r)?;
                let nd = c.dir(r.u32()?)?;
                let nn = name(&mut r)?;
                check_name(&on)?;
                check_name(&nn)?;
                (join(&od, &on), join(&nd.path, &nn), nd.ids.clone())
            } else {
                let f = c.fid(r.u32()?)?;
                let d = c.dir(r.u32()?)?;
                let name = name(&mut r)?;
                check_name(&name)?;
                fresh(f)?;
                (f.path.clone(), join(&d.path, &name), d.ids.clone())
            };
            if from == "/" {
                return Err(FsError::of(Errno::Ebusy));
            }
            if under(&to, &from) && to != from {
                return Err(FsError::of(Errno::Einval));
            }
            if from == to {
                return empty();
            }
            room_for_rename(c, e, &from, &to, &above)?;
            Work::Rename { from, to, above }
        }
        T_READLINK => {
            let f = c.fid(r.u32()?)?;
            fresh(f)?;
            Work::Readlink {
                path: f.path.clone(),
            }
        }
        T_GETATTR => {
            // An open file with getattr answers by its handle; else the path must still be there.
            let f = c.fid(r.u32()?)?;
            not_reopened(f)?;
            if f.file.is_none() {
                fresh(f)?;
            }
            Work::Getattr {
                path: f.path.clone(),
                file: f.file.clone(),
                gone: f.gone,
            }
        }
        T_SETATTR => {
            let f = c.fid(r.u32()?)?;
            let set = SetFields {
                valid: r.u32()?,
                mode: r.u32()?,
                uid: r.u32()?,
                gid: r.u32()?,
                size: r.u64()?,
                atime: (r.u64()?, r.u64()?),
                mtime: (r.u64()?, r.u64()?),
            };
            not_reopened(f)?;
            if f.file.is_none() {
                fresh(f)?;
            }
            // No attribute named: nothing to do.
            if set.valid & 0x3f == 0 {
                return empty();
            }
            let work = Work::Setattr {
                path: f.path.clone(),
                file: f.file.clone(),
                set,
                gone: f.gone,
            };
            return Ok(Plan::Ordered(f.chain, Some(work)));
        }
        T_READDIR => {
            let fid = r.u32()?;
            let offset = r.u64()?;
            let count = r.u32()?;
            let f = c.fid(fid)?;
            if f.kind != FileKind::Dir {
                return Err(FsError::of(Errno::Enotdir));
            }
            fresh(f)?;
            match &f.dir {
                Some(list) if offset != 0 => {
                    let body = readdir_body(&f.path, list, offset, count, c.msize);
                    if at_end(list, offset) {
                        c.unlist(fid);
                    }
                    return Ok(Plan::Now(body));
                }
                _ => Work::Readdir {
                    fid,
                    stamp: f.stamp,
                    path: f.path.clone(),
                    offset,
                    count,
                },
            }
        }
        T_READ => {
            let f = c.fid(r.u32()?)?;
            let offset = r.u64()?;
            let count = r.u32()?.min(c.msize - (HDR as u32) - 4);
            not_reopened(f)?;
            let Some(file) = &f.file else {
                return Err(not_open(f));
            };
            Work::Read {
                file: file.clone(),
                offset,
                count,
            }
        }
        T_WRITE => {
            let f = c.fid(r.u32()?)?;
            let offset = r.u64()?;
            let count = r.u32()?;
            let data = r.bytes(count as usize)?.to_vec();
            not_reopened(f)?;
            let Some(file) = &f.file else {
                return Err(not_open(f));
            };
            let work = Work::Write {
                file: file.clone(),
                dir: f.kind == FileKind::Dir,
                offset,
                data,
            };
            return Ok(Plan::Ordered(f.chain, Some(work)));
        }
        T_FSYNC => {
            // A directory, or a fid not open: nothing to do on this side, in its turn.
            let f = c.fid(r.u32()?)?;
            not_reopened(f)?;
            let work = f.file.clone().map(|file| Work::Fsync { file });
            return Ok(Plan::Ordered(f.chain, work));
        }
        T_LOCK => {
            // Locks are the guest's own: its kernel checks conflicts before asking.
            c.fid(r.u32()?)?;
            let mut w = Writer::new();
            w.u8(0);
            return Ok(Plan::Now(w));
        }
        T_GETLOCK => {
            c.fid(r.u32()?)?;
            r.u8()?;
            let start = r.u64()?;
            let length = r.u64()?;
            let proc_id = r.u32()?;
            let client = string(&mut r)?;
            let mut w = Writer::new();
            w.u8(2)
                .u64(start)
                .u64(length)
                .u32(proc_id)
                .u16(client.len() as u16)
                .bytes(client);
            return Ok(Plan::Now(w));
        }
        _ => {
            return Err(FsError::new(
                Errno::Eopnotsupp,
                format!("unknown message type {kind}"),
            ));
        }
    }))
}

/// ENFILE when a new fid `n` would pass the export's cap.
fn room_for_fid(c: &Conn, e: &Export, n: u32) -> Result<(), FsError> {
    if c.fids.contains_key(&n) || c.fids.len() < e.opts.fids {
        return Ok(());
    }
    Err(FsError::new(Errno::Enfile, "too many fids"))
}

/// ENFILE when fid paths growing by `more` bytes would pass the export's byte cap (as a walk).
fn room_for_bytes(c: &Conn, e: &Export, more: usize) -> Result<(), FsError> {
    if more == 0 || c.paths.saturating_add(more) <= e.opts.fid_bytes {
        return Ok(());
    }
    Err(FsError::new(Errno::Enfile, "too many fid bytes"))
}

/// `room_for_bytes` for the growth `Conn::renamed` will give the fids below `from`.
fn room_for_rename(
    c: &Conn,
    e: &Export,
    from: &str,
    to: &str,
    above: &[DirId],
) -> Result<(), FsError> {
    let depth = from.split('/').count() - 1;
    let more: usize = (c.fids.values().filter(|f| under(&f.path, from)))
        .map(|f| {
            let ids = above.len() + f.ids.len().saturating_sub(depth);
            let new = to.len() + f.path.len() - from.len() + ids * std::mem::size_of::<DirId>();
            new.saturating_sub(path_bytes(f))
        })
        .sum();
    room_for_bytes(c, e, more)
}

/// EMFILE when a file opened on `f` would pass the export's cap.
fn room_for_file(c: &Conn, e: &Export, f: &Fid) -> Result<(), FsError> {
    if f.file.is_some() || c.files < e.opts.open_files {
        return Ok(());
    }
    Err(FsError::new(Errno::Emfile, "too many open files"))
}

/// A read or write through a fid with no open file.
fn not_open(f: &Fid) -> FsError {
    FsError::of(if f.kind == FileKind::Dir {
        Errno::Eisdir
    } else {
        Errno::Ebadf
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fs::{Errno, FileKind, FsAttr};
    use std::time::{Duration, SystemTime};

    fn frame(kind: u8, tag: u16, body: &[u8]) -> Vec<u8> {
        let mut w = Writer::new();
        w.bytes(body);
        w.finish(kind, tag)
    }

    #[test]
    fn frames_come_whole_however_the_stream_is_cut() {
        let frames = [
            frame(T_VERSION, 1, b"abc"),
            frame(T_CLUNK, 2, &[]),
            frame(T_READ, 3, &[9; 40]),
        ];
        let all: Vec<u8> = frames.concat();
        let drain = |a: &mut Assembler| {
            let mut out = Vec::new();
            while let Some(f) = a.next() {
                out.push(f.unwrap());
            }
            out
        };
        let mut a = Assembler::new(MSIZE);
        let mut got = Vec::new();
        for b in &all {
            a.push(&[*b]);
            got.extend(drain(&mut a));
        }
        assert_eq!(got, frames);
        let mut a = Assembler::new(MSIZE);
        a.push(&all);
        assert_eq!(drain(&mut a), frames);
        for cut in 1..all.len() {
            let mut a = Assembler::new(MSIZE);
            a.push(&all[..cut]);
            let mut got = drain(&mut a);
            a.push(&all[cut..]);
            got.extend(drain(&mut a));
            assert_eq!(got, frames, "cut at {cut}");
        }
        let mut a = Assembler::new(MSIZE);
        a.push(&[6, 0, 0, 0, 0, 0]);
        assert!(a.next().unwrap().is_err());
        let mut a = Assembler::new(100);
        a.push(&[101, 0, 0, 0]);
        assert!(a.next().unwrap().is_err());
        let mut a = Assembler::new(100);
        a.push(&[100, 0, 0, 0]);
        assert!(a.next().is_none());
    }

    #[test]
    fn inode_is_nodes_hash() {
        assert_eq!(inode("/", None, None), 0xd506_4baf_2276_b888);
        assert_eq!(inode("/a", None, None), 0xf869_0c16_29e5_5226);
        assert_eq!(inode("/a/b", None, None), 0xffd0_7e06_cabd_d939);
        assert_eq!(inode("/é", None, None), 0xf469_6a8a_a1e4_045e);
        assert_eq!(inode("/😀", None, None), 0xf62e_93cd_3fb2_bf92);
        assert_eq!(inode("/x", Some(42), None), 42);
        assert_eq!(inode("/x", Some(42), Some(0)), 42);
        assert_eq!(inode("/x", Some(42), Some(3)), 0x300_0000_002a);
        assert_eq!(inode("/", Some(42), Some(3)), inode("/", None, None));
        assert_eq!(inode("/", Some(42), None), inode("/", None, None));
    }

    #[test]
    fn qid_version_is_nodes() {
        let at = SystemTime::UNIX_EPOCH + Duration::from_micros(1_700_000_000_123_456);
        let a = FsAttr {
            mtime: Some(at),
            size: Some(6),
            ..FsAttr::default()
        };
        assert_eq!(qid_of("/f", &a).version, 0xad6c_f866);
        assert_eq!(
            qid_of(
                "/f",
                &FsAttr {
                    size: Some(0),
                    ..FsAttr::default()
                }
            )
            .version,
            1
        );
        assert_eq!(
            qid_of(
                "/f",
                &FsAttr {
                    version: Some(0),
                    ..FsAttr::default()
                }
            )
            .version,
            0
        );
        let k = |kind| {
            qid_of(
                "/f",
                &FsAttr {
                    kind,
                    ..FsAttr::default()
                },
            )
            .kind
        };
        assert_eq!(
            (k(FileKind::Dir), k(FileKind::Symlink), k(FileKind::File)),
            (0x80, 0x02, 0)
        );
    }

    #[test]
    fn strings_that_are_not_utf8_are_eilseq_and_short_bodies_are_short() {
        let mut r = Reader::new(&[3, 0, 0x61, 0xff, 0x62]);
        assert_eq!(r.name(), Ok(Err(Errno::Eilseq)));
        assert_eq!(Reader::new(&[1, 2, 3]).u32(), Err(Short));
        assert_eq!(error_reply(7, 2), [11, 0, 0, 0, 7, 7, 0, 2, 0, 0, 0]);
    }
}

#[cfg(test)]
mod server_tests {
    use super::*;
    use crate::fs::{FileCaps, Fs, FsDirEntry, FsError, FsFile, FsOpenFlags, FsStatFs};
    use crate::memfs::{ChangeKind, MemChange, MemFs};
    use crate::p9test::{Dec, Enc, Lower, P9Client, P9Rig, RunMode, opts, rread};
    use crate::vsocktest::Rng;
    use std::collections::BTreeMap;
    use std::io;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};
    use std::sync::{Arc, Mutex};
    use std::time::SystemTime;

    const O_RDONLY: u32 = 0;
    const O_WRONLY: u32 = 1;
    const O_RDWR: u32 = 2;
    const O_EXCL: u32 = 0o200;
    const O_TRUNC: u32 = 0o1000;
    const NONE: &[&str] = &[];

    fn mem(files: &[(&str, &str)]) -> MemFs {
        let fs = MemFs::new();
        for (path, data) in files {
            fs.write_file(path, *data).unwrap();
        }
        fs
    }

    type ReadFn = Box<dyn Fn(u64, u32) -> Result<Vec<u8>, FsError> + Send + Sync>;
    type WriteFn = Box<dyn Fn(u64, &[u8]) -> Result<u32, FsError> + Send + Sync>;

    /// A file with `read` and maybe `write` (Node's `filesOnly` files); its drop counts as Node's `close`.
    struct TestFile {
        read: ReadFn,
        write: Option<WriteFn>,
        drops: Option<Arc<AtomicUsize>>,
    }

    impl TestFile {
        fn text(s: &str) -> TestFile {
            let b = s.as_bytes().to_vec();
            TestFile::reads(move |_, _| Ok(b.clone()))
        }

        fn reads(
            f: impl Fn(u64, u32) -> Result<Vec<u8>, FsError> + Send + Sync + 'static,
        ) -> TestFile {
            TestFile {
                read: Box::new(f),
                write: None,
                drops: None,
            }
        }

        fn writes(
            mut self,
            f: impl Fn(u64, &[u8]) -> Result<u32, FsError> + Send + Sync + 'static,
        ) -> TestFile {
            self.write = Some(Box::new(f));
            self
        }

        fn counting(mut self, n: &Arc<AtomicUsize>) -> TestFile {
            self.drops = Some(n.clone());
            self
        }
    }

    impl FsFile for TestFile {
        fn caps(&self) -> FileCaps {
            FileCaps {
                write: self.write.is_some(),
                ..FileCaps::default()
            }
        }

        fn read(&self, offset: u64, len: u32) -> Result<Vec<u8>, FsError> {
            (self.read)(offset, len)
        }

        fn write(&self, offset: u64, data: &[u8]) -> Result<u32, FsError> {
            match &self.write {
                Some(w) => w(offset, data),
                None => Err(FsError::of(Errno::Eacces)),
            }
        }
    }

    impl Drop for TestFile {
        fn drop(&mut self) {
            if let Some(n) = &self.drops {
                n.fetch_add(1, SeqCst);
            }
        }
    }

    type OpenFn = Box<dyn Fn(&str) -> Result<TestFile, FsError> + Send + Sync>;

    /// Node's `filesOnly`: the root is a directory, any other path a file that `open` makes.
    struct FilesOnly(OpenFn);

    fn files_only(
        f: impl Fn(&str) -> Result<TestFile, FsError> + Send + Sync + 'static,
    ) -> FilesOnly {
        FilesOnly(Box::new(f))
    }

    impl Fs for FilesOnly {
        fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
            Ok(match path {
                "/" => FsAttr {
                    kind: FileKind::Dir,
                    ..FsAttr::default()
                },
                _ => FsAttr {
                    kind: FileKind::File,
                    size: Some(1),
                    ..FsAttr::default()
                },
            })
        }

        fn readdir(&self, _: &str) -> Result<Vec<FsDirEntry>, FsError> {
            Ok(Vec::new())
        }

        fn open(&self, path: &str, _: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
            Ok(Box::new((self.0)(path)?))
        }
    }

    /// A backend without inode numbers: paths and kinds only.
    struct PathOnly(BTreeMap<&'static str, FileKind>);

    impl Fs for PathOnly {
        fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
            let kind = *self.0.get(path).ok_or(FsError::of(Errno::Enoent))?;
            Ok(FsAttr {
                kind,
                size: Some(0),
                ..FsAttr::default()
            })
        }

        fn readdir(&self, path: &str) -> Result<Vec<FsDirEntry>, FsError> {
            let prefix = if path == "/" {
                "/".to_string()
            } else {
                format!("{path}/")
            };
            Ok(self
                .0
                .iter()
                .filter(|(k, _)| {
                    **k != path && k.starts_with(&prefix) && !k[prefix.len()..].contains('/')
                })
                .map(|(k, kind)| FsDirEntry {
                    name: k[prefix.len()..].to_string(),
                    kind: *kind,
                    ino: None,
                    dev: None,
                })
                .collect())
        }

        fn open(&self, _: &str, _: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
            Ok(Box::new(TestFile::text("")))
        }

        fn statfs(&self) -> Result<FsStatFs, FsError> {
            Ok(FsStatFs {
                bfree: Some(7),
                ..FsStatFs::default()
            })
        }
    }

    /// A MemFs whose `close` counts.
    struct Closing {
        inner: MemFs,
        closed: Arc<AtomicUsize>,
    }

    impl Fs for Closing {
        fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
            self.inner.getattr(path)
        }

        fn readdir(&self, path: &str) -> Result<Vec<FsDirEntry>, FsError> {
            self.inner.readdir(path)
        }

        fn open(&self, path: &str, flags: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
            self.inner.open(path, flags)
        }

        fn close(&self) {
            self.closed.fetch_add(1, SeqCst);
        }
    }

    fn read_body(fid: u32, count: u32) -> Enc {
        Enc::new().u32(fid).u64(0).u32(count)
    }

    #[test]
    fn version_attach_walk_getattr_open_read() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/hello.txt", "hello\n"), ("/dir/a.txt", "a")]);
        let (_, name) = r.add(Arc::new(fs), opts());
        let (_, other) = r.add(Arc::new(MemFs::new()), opts());
        let mut c = r.client();
        assert_eq!(c.version(r, 1 << 24), Ok((131_072, "9P2000.L".to_string())));
        assert_eq!(c.attach(r, &name, 0).unwrap().kind, 0x80);
        assert_eq!(c.walk(r, 0, &["dir", "a.txt"]).unwrap().0.len(), 2);
        assert_eq!(c.walk(r, 0, &["nope"]).err(), Some(2));
        let partial = c.walk_to(r, 0, 77, &["dir", "nope", "x"]).unwrap();
        assert_eq!(
            partial.len(),
            1,
            "a partial walk returns the qids walked, and no fid"
        );
        assert_eq!(c.getattr(r, 77).err(), Some(9));
        let fid = c.open(r, "hello.txt", O_RDONLY).unwrap();
        assert_eq!(c.read(r, fid, 0, 100).unwrap(), b"hello\n");
        assert_eq!(c.read(r, fid, 2, 2).unwrap(), b"ll");
        let a = c.getattr(r, fid).unwrap();
        assert_eq!((a.size, a.mode), (6, 0o100_644));
        assert_ne!(a.qid.version, 0, "a cacheable qid.version");
        assert_eq!(
            c.attach(r, &name, 50).unwrap().kind,
            0x80,
            "the guest attaches again per uid"
        );
        assert_eq!(
            c.attach(r, &other, 51).err(),
            Some(2),
            "a later attach naming another file system"
        );
        let mut c2 = r.client();
        assert_eq!(c2.attach(r, "missing", 0).err(), Some(2));
        assert_eq!(
            c2.attach(r, &name, 0).err(),
            Some(16),
            "one connection per export"
        );
        assert_eq!(c2.attach(r, &other, 0).unwrap().kind, 0x80, "a free export");
        assert_eq!(
            c.read(r, fid, 0, 100).unwrap(),
            b"hello\n",
            "the first connection is unaffected"
        );
        // Once the bound connection ends, the export is not attached again.
        c.end(r);
        let mut c3 = r.client();
        assert_eq!(c3.attach(r, &name, 0).err(), Some(16));
        let logs = r.logs.lock().unwrap().clone();
        assert!(
            logs.iter()
                .any(|l| l == "[9p] attach to a file system that is not served"),
            "{logs:?}"
        );
        assert!(
            logs.iter()
                .any(|l| l == "[9p] fs1: attach from a second connection refused"),
            "{logs:?}"
        );
    }

    #[test]
    fn qids_follow_data_and_renames_and_hash_paths() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/d/sub/f.txt", "1"), ("/x.txt", "x")]);
        let (_, mut c) = r.mount(Arc::new(fs.clone()), opts());
        let f1 = c.walk(r, 0, &["d", "sub", "f.txt"]).unwrap().1.unwrap();
        let before = c.getattr(r, f1).unwrap();
        fs.write_file("/d/sub/f.txt", "22").unwrap();
        let after = c.getattr(r, f1).unwrap();
        assert_ne!(after.qid.version, before.qid.version);
        assert_eq!(
            after.qid.path, before.qid.path,
            "the host's write keeps the inode"
        );
        c.renameat(r, 0, "d", 0, "e").unwrap();
        let f2 = c.walk(r, 0, &["e", "sub", "f.txt"]).unwrap().1.unwrap();
        assert_eq!(c.getattr(r, f2).unwrap().qid.path, before.qid.path);
        assert_eq!(
            c.getattr(r, f1).unwrap().size,
            2,
            "a fid walked before the rename follows it"
        );
        let sub = c.open(r, "e/sub", O_RDONLY).unwrap();
        let listed = c.readdir(r, sub, 0, 8192).unwrap();
        let f = listed.iter().find(|e| e.name == "f.txt").unwrap();
        assert_eq!(f.qid.path, before.qid.path, "readdir's inode is getattr's");
        assert_eq!(c.link(r, 0, f2, "hard"), Err(1), "no hard links");
        // A path-only backend: inode numbers from the path, the same in walk and readdir.
        let plain = PathOnly(BTreeMap::from([
            ("/", FileKind::Dir),
            ("/a", FileKind::Dir),
            ("/a/b", FileKind::File),
        ]));
        let (_, mut p) = r.mount(Arc::new(plain), opts());
        let b = p.walk(r, 0, &["a", "b"]).unwrap().0[1];
        assert!(
            b.path >= 1 << 63,
            "a hashed number, apart from backends' own"
        );
        let a = p.open(r, "a", O_RDONLY).unwrap();
        let listed = p.readdir(r, a, 0, 8192).unwrap();
        assert_eq!(
            listed.iter().find(|e| e.name == "b").unwrap().qid.path,
            b.path
        );
        assert_ne!(p.walk(r, 0, &["a"]).unwrap().0[0].path, b.path);
    }

    /// Node's 9p.test.ts:359 (upstream 7cd65ac): a guest restored onto another folder keeps its
    /// mount's root, whose inode Linux keeps for the mount's life.
    #[test]
    fn the_export_roots_qid_path_comes_from_its_path_not_the_backends_inode() {
        struct RootWith(u64);
        impl Fs for RootWith {
            fn getattr(&self, path: &str) -> Result<FsAttr, FsError> {
                let (kind, ino) = match path {
                    "/" => (FileKind::Dir, self.0),
                    "/f" => (FileKind::File, self.0 + 1),
                    _ => return Err(FsError::of(Errno::Enoent)),
                };
                let (ino, size) = (Some(ino), Some(0));
                Ok(FsAttr {
                    kind,
                    ino,
                    size,
                    ..FsAttr::default()
                })
            }

            fn readdir(&self, _: &str) -> Result<Vec<FsDirEntry>, FsError> {
                let (name, kind) = ("f".to_string(), FileKind::File);
                let (ino, dev) = (Some(self.0 + 1), None);
                Ok(vec![FsDirEntry {
                    name,
                    kind,
                    ino,
                    dev,
                }])
            }

            fn open(&self, _: &str, _: FsOpenFlags) -> Result<Box<dyn FsFile>, FsError> {
                Ok(Box::new(TestFile::text("")))
            }
        }
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let (_, mut a) = r.mount(Arc::new(RootWith(100)), opts());
        let (_, mut b) = r.mount(Arc::new(RootWith(200)), opts());
        let root = a.getattr(r, 0).unwrap().qid.path;
        assert_eq!(root, b.getattr(r, 0).unwrap().qid.path);
        assert_eq!(root, inode("/", None, None));
        assert_eq!(a.walk(r, 0, &["f"]).unwrap().0[0].path, 101);
        assert_eq!(b.walk(r, 0, &["f"]).unwrap().0[0].path, 201);
        let up = a.walk(r, 0, &[".."]).unwrap().0[0].path;
        assert_eq!(up, root, "a walk to .. of the root");
        let d = a.open(r, "", O_RDONLY).unwrap();
        let listed = a.readdir(r, d, 0, 8192).unwrap();
        let dot = listed.iter().find(|e| e.name == ".").unwrap();
        assert_eq!(dot.qid.path, root, "the listing's . is getattr's");
    }

    #[test]
    fn an_open_file_survives_rename_and_remove_and_a_walk_over_it_closes_it() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/f.txt", "abc")]);
        let (_, mut c) = r.mount(Arc::new(fs.clone()), opts());
        let fid = c.open(r, "f.txt", O_RDWR).unwrap();
        c.renameat(r, 0, "f.txt", 0, "g.txt").unwrap();
        c.unlinkat(r, 0, "g.txt", 0).unwrap();
        assert!(!fs.exists("/g.txt"));
        assert_eq!(c.write(r, fid, 3, b"def"), Ok(3));
        assert_eq!(c.read(r, fid, 0, 10).unwrap(), b"abcdef");
        assert_eq!(c.getattr(r, fid).unwrap().size, 6);
        c.truncate(r, fid, 2).unwrap();
        assert_eq!(c.read(r, fid, 0, 10).unwrap(), b"ab");
        c.clunk(r, fid).unwrap();
        let closed = Arc::new(AtomicUsize::new(0));
        let n = closed.clone();
        let counting = files_only(move |_| Ok(TestFile::text("x").counting(&n)));
        let (_, mut k) = r.mount(Arc::new(counting), opts());
        let o = k.open(r, "a", O_RDONLY).unwrap();
        let before = r.released.len();
        k.walk_to(r, 0, o, &["b"]).unwrap();
        assert_eq!(
            closed.load(SeqCst),
            0,
            "the file is not dropped on the loop"
        );
        assert_eq!(r.released.len(), before + 1);
        r.released.clear();
        assert_eq!(
            closed.load(SeqCst),
            1,
            "Twalk onto an open fid closes its file"
        );
        assert_eq!(
            k.read(r, o, 0, 1).err(),
            Some(9),
            "the replaced fid is not open"
        );
    }

    #[test]
    fn a_computed_file_is_evaluated_once_per_open() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let n = Arc::new(AtomicU64::new(8));
        let fs = MemFs::new();
        let m = n.clone();
        // Each result is longer than the one before ("9\n" nine times, then "10\n" ten times, ...).
        fs.write_computed("/count", move || {
            let v = m.fetch_add(1, SeqCst) + 1;
            format!("{v}\n").repeat(v as usize).into_bytes()
        })
        .unwrap();
        let (_, mut c) = r.mount(Arc::new(fs), opts());
        let fid = c.open(r, "count", O_RDONLY).unwrap();
        let evaluated = n.load(SeqCst);
        let a = c.getattr(r, fid).unwrap();
        assert_eq!(a.qid.version, 0, "the guest reads it uncached");
        let mut got = Vec::new();
        for off in (0..).step_by(3) {
            let b = c.read(r, fid, off, 3).unwrap();
            if b.is_empty() {
                break;
            }
            got.extend_from_slice(&b);
        }
        assert_eq!(
            n.load(SeqCst),
            evaluated,
            "reads and getattr of the open file evaluate nothing"
        );
        let v = evaluated as usize;
        assert_eq!(
            got,
            format!("{v}\n").repeat(v).into_bytes(),
            "one whole result, read in pieces"
        );
        assert_eq!(
            a.size,
            got.len() as u64,
            "the open file's size is its result's"
        );
        let again = c.open(r, "count", O_RDONLY).unwrap();
        assert!(n.load(SeqCst) > evaluated, "a new open evaluates again");
        let w = n.load(SeqCst) as usize;
        assert_eq!(
            c.read(r, again, 0, 1000).unwrap(),
            format!("{w}\n").repeat(w).into_bytes()
        );
        assert_eq!(
            c.read(r, fid, 0, 1000).unwrap(),
            got,
            "the first open file keeps its result"
        );
        assert_eq!(c.open(r, "count", O_RDWR).err(), Some(13));
    }

    #[test]
    fn create_mkdir_symlink_readlink_readdir_unlink_rename_truncate() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = MemFs::new();
        let changes = Arc::new(Mutex::new(Vec::<MemChange>::new()));
        let seen = changes.clone();
        fs.on_change(move |ch| seen.lock().unwrap().push(ch.clone()));
        let (_, mut c) = r.mount(Arc::new(fs.clone()), opts());
        let d = c.walk(r, 0, NONE).unwrap().1.unwrap();
        c.lcreate(r, d, "new.txt", O_RDWR).unwrap();
        assert_eq!(
            c.write(r, d, 0, b"hello"),
            Ok(5),
            "the fid is now the created file, open"
        );
        assert_eq!(fs.read_file("/new.txt").unwrap(), b"hello");
        let e = c.walk(r, 0, NONE).unwrap().1.unwrap();
        assert_eq!(c.lcreate(r, e, "new.txt", O_RDWR | O_EXCL).err(), Some(17));
        c.mkdir(r, 0, "dir").unwrap();
        c.symlink(r, 0, "lnk", "new.txt").unwrap();
        let (qids, l) = c.walk(r, 0, &["lnk"]).unwrap();
        assert_eq!(qids[0].kind, 0x02);
        let l = l.unwrap();
        assert_eq!(c.readlink(r, l), Ok("new.txt".to_string()));
        assert_eq!(
            c.walk(r, 0, &["lnk", "x"]).unwrap().0.len(),
            1,
            "never walks through a symlink"
        );
        assert_eq!(c.walk(r, l, &["x"]).err(), Some(20));
        for i in 0..50 {
            fs.write_file(&format!("/dir/f{i}"), "").unwrap();
        }
        let dfid = c.open(r, "dir", O_RDONLY).unwrap();
        let names = c.readdir_all(r, dfid, 100).unwrap();
        assert_eq!(names.len(), 52);
        assert_eq!(names[..2], [".", ".."]);
        assert_eq!(c.unlinkat(r, 0, "dir", 0x200), Err(39));
        c.unlinkat(r, 0, "lnk", 0).unwrap();
        fs.write_file("/other.txt", "other").unwrap();
        c.renameat(r, 0, "other.txt", 0, "new.txt").unwrap();
        assert_eq!(fs.read_file("/new.txt").unwrap(), b"other");
        let t = c.open(r, "new.txt", O_WRONLY | O_TRUNC).unwrap();
        assert_eq!(fs.read_file("/new.txt").unwrap(), b"");
        c.clunk(r, t).unwrap();
        let kinds: Vec<ChangeKind> = changes.lock().unwrap().iter().map(|x| x.kind).collect();
        use ChangeKind::*;
        assert_eq!(
            kinds,
            [Create, Write, Mkdir, Symlink, Remove, Rename, Truncate]
        );
        let renamed = changes
            .lock()
            .unwrap()
            .iter()
            .find(|x| x.kind == Rename)
            .cloned()
            .unwrap();
        assert_eq!(
            (renamed.path.as_str(), renamed.to.as_deref()),
            ("/other.txt", Some("/new.txt"))
        );
        // Without O_EXCL an existing file is opened (the host made it after the guest's lookup); O_TRUNC truncates it.
        fs.write_file("/racy.txt", "from the host").unwrap();
        let rc = c.walk(r, 0, NONE).unwrap().1.unwrap();
        c.lcreate(r, rc, "racy.txt", O_RDWR).unwrap();
        assert_eq!(c.read(r, rc, 0, 100).unwrap(), b"from the host");
        c.clunk(r, rc).unwrap();
        let rt = c.walk(r, 0, NONE).unwrap().1.unwrap();
        c.lcreate(r, rt, "racy.txt", O_RDWR | O_TRUNC).unwrap();
        assert_eq!(c.write(r, rt, 0, b"guest"), Ok(5));
        assert_eq!(fs.read_file("/racy.txt").unwrap(), b"guest");
        c.clunk(r, rt).unwrap();
        let x = c.walk(r, 0, NONE).unwrap().1.unwrap();
        assert_eq!(
            c.lcreate(r, x, "dir", O_RDWR).err(),
            Some(21),
            "a directory is not opened"
        );
    }

    #[test]
    fn names_that_are_not_utf8_answer_eilseq() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/\u{FFFD}", "the replacement character's own file")]);
        let (_, mut c) = r.mount(Arc::new(fs.clone()), opts());
        let d = c.walk(r, 0, NONE).unwrap().1.unwrap();
        assert_eq!(c.lcreate(r, d, [0x61, 0xff, 0x62], O_RDWR).err(), Some(84));
        assert_eq!(
            c.walk(r, 0, &[[0xffu8]]).err(),
            Some(84),
            "not aliased to the file named U+FFFD"
        );
        assert_eq!(fs.list("/"), ["\u{FFFD}"]);
        assert_eq!(c.walk(r, 0, &["\u{FFFD}"]).unwrap().0.len(), 1);
    }

    #[test]
    fn errors_map_to_errnos_and_panics_to_eio_with_one_log_line() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = files_only(|p| match p {
            "/acc" => Err(FsError::from_io(&io::Error::from_raw_os_error(
                libc::EACCES,
            ))),
            "/p9" => Err(FsError::of(Errno::Enospc)),
            "/bug" => panic!("a bug"),
            _ => Ok(TestFile::text("r")),
        });
        let (id, mut c) = r.mount(Arc::new(fs), opts());
        assert_eq!(c.open(r, "acc", O_RDONLY).err(), Some(13));
        assert_eq!(c.open(r, "p9", O_RDONLY).err(), Some(28));
        assert_eq!(c.open(r, "bug", O_RDONLY).err(), Some(5));
        let d = c.walk(r, 0, NONE).unwrap().1.unwrap();
        assert_eq!(c.lcreate(r, d, "x", O_RDWR).err(), Some(30));
        assert_eq!(c.mkdir(r, 0, "m").err(), Some(30));
        assert_eq!(c.symlink(r, 0, "s", "t").err(), Some(95));
        let xattr = Enc::new().u32(0).u32(99).str("security.capability");
        assert_eq!(c.rpc(r, T_XATTRWALK, xattr, None).err(), Some(95));
        assert_eq!(
            c.open(r, "ro", O_RDWR).err(),
            Some(13),
            "a file without write is not opened for writing"
        );
        let ro = c.open(r, "ro", O_RDONLY).unwrap();
        assert_eq!(c.read(r, ro, 0, 9).unwrap(), b"r");
        let logs = r.logs.lock().unwrap().clone();
        assert_eq!(logs.len(), 1, "{logs:?}");
        assert!(
            logs[0].starts_with("[9p] fs1: lopen: ") && logs[0].contains("a bug"),
            "{logs:?}"
        );
        assert_eq!(r.stats[&id].errors.load(SeqCst), 8);
    }

    #[test]
    fn read_only_answers_erofs_before_the_backend() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/f.txt", "x")]);
        fs.mkdirp("/d").unwrap();
        let changes = Arc::new(Mutex::new(Vec::<MemChange>::new()));
        let seen = changes.clone();
        fs.on_change(move |ch| seen.lock().unwrap().push(ch.clone()));
        let ro = ExportOpts {
            read_only: true,
            ..opts()
        };
        let (_, mut c) = r.mount(Arc::new(fs.clone()), ro);
        let f = c.open(r, "f.txt", O_RDONLY).unwrap();
        assert_eq!(c.read(r, f, 0, 9).unwrap(), b"x");
        assert_eq!(c.open(r, "f.txt", O_RDWR).err(), Some(30));
        assert_eq!(c.open(r, "f.txt", O_RDONLY | O_TRUNC).err(), Some(30));
        let d = c.walk(r, 0, NONE).unwrap().1.unwrap();
        assert_eq!(c.lcreate(r, d, "n", O_RDWR).err(), Some(30));
        assert_eq!(c.mkdir(r, 0, "m").err(), Some(30));
        assert_eq!(c.unlinkat(r, 0, "f.txt", 0), Err(30));
        assert_eq!(c.renameat(r, 0, "f.txt", 0, "g"), Err(30));
        let w = c.walk(r, 0, &["f.txt"]).unwrap().1.unwrap();
        assert_eq!(c.remove(r, w), Err(30));
        assert_eq!(
            c.getattr(r, w).err(),
            Some(9),
            "the fid is gone after Tremove"
        );
        assert_eq!(fs.read_file("/f.txt").unwrap(), b"x");
        assert_eq!(*changes.lock().unwrap(), []);
    }

    #[test]
    fn flush_answers_at_once_and_the_window_holds_16() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = files_only(|p| {
            let late = p == "/hang";
            Ok(TestFile::reads(move |_, _| {
                Ok(if late {
                    b"late".to_vec()
                } else {
                    b"ok".to_vec()
                })
            }))
        });
        let (_, mut c) = r.mount(Arc::new(fs), opts());
        let hang = c.open(r, "hang", O_RDONLY).unwrap();
        let ok = c.open(r, "ok", O_RDONLY).unwrap();
        r.mode = RunMode::Held;
        for tag in 100..124 {
            c.send(r, T_READ, read_body(hang, 2), tag);
        }
        assert_eq!(r.held.len(), 16, "the window holds 16");
        assert_eq!(r.srv.waiting(), 8, "the rest wait parsed");
        c.send(r, T_READ, read_body(ok, 2), 200);
        assert_eq!(
            (r.held.len(), r.srv.waiting()),
            (16, 9),
            "a read waits behind them"
        );
        // The queued ones first (dropped), then the running ones (each frees a slot).
        for (i, old) in (100..124u16).rev().enumerate() {
            let tag = 500 + i as u16;
            c.send(r, T_FLUSH, Enc::new().u16(old), tag);
            let got = c.replies(r);
            assert_eq!(got.len(), 1, "Tflush {old} is answered at once");
            assert_eq!(
                (got[0].0, got[0].1.as_ref().map(|f| f[4])),
                (tag, Ok(R_FLUSH))
            );
        }
        assert_eq!(r.srv.waiting(), 0);
        assert_eq!(
            r.held.len(),
            17,
            "no flushed read was handed out past the 16"
        );
        r.run(16);
        let got = c.replies(r);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].0, 200);
        assert_eq!(
            rread(got[0].1.as_ref().unwrap()),
            b"ok",
            "the read behind them ran once slots were free"
        );
        while !r.held.is_empty() {
            r.run(0);
        }
        assert!(c.replies(r).is_empty());
        assert_eq!(c.stray, [0u16; 0], "no reply for a flushed tag");
        r.mode = RunMode::Inline;
        assert_eq!(c.read(r, ok, 0, 2).unwrap(), b"ok");
    }

    #[test]
    fn replies_come_as_requests_finish() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = files_only(|p| {
            let p = p.to_string();
            Ok(TestFile::reads(move |_, _| {
                if p == "/boom" {
                    return Err(FsError::unexpected("boom"));
                }
                Ok(p.clone().into_bytes())
            }))
        });
        let (_, mut c) = r.mount(Arc::new(fs), opts());
        let slow = c.open(r, "slow", O_RDONLY).unwrap();
        let fast = c.open(r, "fast", O_RDONLY).unwrap();
        let boom = c.open(r, "boom", O_RDONLY).unwrap();
        r.mode = RunMode::Held;
        c.send(r, T_READ, read_body(slow, 9), 1);
        c.send(r, T_READ, read_body(fast, 9), 2);
        c.send(r, T_READ, read_body(boom, 9), 3);
        let tags: Vec<u16> = r.held.iter().map(|(_, j)| j.tag()).collect();
        assert_eq!(tags, [1, 2, 3]);
        r.run(2);
        r.run(1);
        r.run(0);
        let got = c.replies(r);
        let done: Vec<(u16, Result<Vec<u8>, u32>)> = got
            .into_iter()
            .map(|(t, f)| (t, f.map(|f| rread(&f))))
            .collect();
        assert_eq!(
            done,
            [
                (3, Err(5)),
                (2, Ok(b"/fast".to_vec())),
                (1, Ok(b"/slow".to_vec()))
            ]
        );
    }

    #[test]
    fn remove_resets_the_connection_and_close_runs_once_its_last_export_is_gone() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let closed = Arc::new(AtomicUsize::new(0));
        let fs: Arc<dyn Fs> = Arc::new(Closing {
            inner: mem(&[("/a", "1")]),
            closed: closed.clone(),
        });
        let (e1, n1) = r.add(fs.clone(), opts());
        let (e2, n2) = r.add(fs.clone(), opts());
        assert_ne!(n1, n2);
        let mut c = r.client();
        c.attach(r, &n1, 0).unwrap();
        assert_eq!(r.connected, [(e1, true)]);
        assert!(r.srv.connected(e1));
        let mut c2 = r.client();
        c2.attach(r, &n2, 0).unwrap();
        assert!(
            r.srv.connected(e2),
            "the same backend at a second export has its own connection"
        );
        r.remove(e1);
        c.sync(r);
        c2.sync(r);
        assert!(c.g.was_reset);
        assert!(!c2.g.was_reset);
        assert!(!r.srv.connected(e1));
        let rel = std::mem::take(&mut r.released);
        assert_eq!(rel.len(), 1);
        assert!(
            rel[0].fs.is_some() && !rel[0].close,
            "still mounted elsewhere"
        );
        drop(rel);
        r.remove(e2);
        let rel = std::mem::take(&mut r.released);
        assert_eq!(rel.len(), 1);
        assert!(
            rel[0].fs.is_some() && rel[0].close,
            "the last export of the backend"
        );
        drop(rel);
        assert_eq!(closed.load(SeqCst), 0, "close runs on the Closer, not here");
        let (_, n3) = r.add(Arc::new(MemFs::new()), opts());
        let mut late = r.client();
        assert_eq!(
            late.attach(r, &n2, 0).err(),
            Some(2),
            "a removed export is not served"
        );
        r.shutdown();
        late.sync(r);
        assert!(late.g.was_reset);
        let rel = std::mem::take(&mut r.released);
        assert_eq!(rel.len(), 1);
        assert!(rel[0].fs.is_some() && rel[0].close);
        assert!(r.try_client().is_none(), "nothing listens on 564");
        let _ = n3;
    }

    #[test]
    fn defaults_locks_and_unsupported_requests() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let (_, mut c) = r.mount(Arc::new(files_only(|_| Ok(TestFile::text("r")))), opts());
        let secs = |t: SystemTime| t.duration_since(SystemTime::UNIX_EPOCH).unwrap().as_secs();
        let before = secs(SystemTime::now());
        let f = c.open(r, "f", O_RDONLY).unwrap();
        let a = c.getattr(r, f).unwrap();
        let after = secs(SystemTime::now());
        assert_eq!(
            (a.mode, a.uid, a.gid, a.nlink, a.size, a.blksize, a.blocks),
            (0o100_644, 1000, 1000, 1, 1, 4096, 1)
        );
        assert!(
            (before..=after).contains(&a.mtime.0),
            "a missing time is now"
        );
        assert_eq!((a.atime, a.ctime), (a.mtime, a.mtime));
        let d = c.getattr(r, 0).unwrap();
        assert_eq!((d.mode, d.nlink, d.blocks), (0o040_755, 2, 0));
        assert_eq!(c.fsync(r, f), Ok(()));
        assert_eq!(c.fsync(r, 0), Ok(()), "a fid not open: nothing to do");
        let s = c.statfs(r, 0).unwrap();
        assert_eq!(
            (s.kind, s.bsize, s.blocks, s.bfree, s.bavail, s.namelen),
            (V9FS_MAGIC, 4096, 0, 0, 0, 255)
        );
        let lock = Enc::new().u32(f).u8(0).u32(0).u64(0).u64(0).u32(1).str("c");
        let got = c.rpc(r, T_LOCK, lock, None).unwrap();
        assert_eq!(got[HDR..], [0], "Tlock succeeds");
        let getlock = Enc::new().u32(f).u8(0).u64(5).u64(10).u32(42).str("c");
        let got = c.rpc(r, T_GETLOCK, getlock, None).unwrap();
        let want = Enc::new()
            .u8(2)
            .u64(5)
            .u64(10)
            .u32(42)
            .str("c")
            .frame(R_GETLOCK, 0);
        assert_eq!(got[HDR..], want[HDR..], "Tgetlock answers unlocked");
        let auth = || Enc::new().u32(9).str("root").str("fs1").u32(0);
        assert_eq!(c.rpc(r, T_AUTH, auth(), None).err(), Some(95));
        let mknod = Enc::new().u32(0).str("n").u32(0o644).u32(0).u32(0).u32(0);
        assert_eq!(c.rpc(r, T_MKNOD, mknod, None).err(), Some(95));
        let xattr = Enc::new().u32(0).str("user.x").u64(0).u32(0);
        assert_eq!(c.rpc(r, T_XATTRCREATE, xattr, None).err(), Some(95));
        assert_eq!(c.rpc(r, 200, Enc::new(), None).err(), Some(95));
        let mut fresh = r.client();
        assert_eq!(
            fresh.rpc(r, T_AUTH, auth(), None).err(),
            Some(95),
            "Tauth before an attach"
        );
        assert_eq!(
            fresh.rpc(r, T_CLUNK, Enc::new().u32(0), None).err(),
            Some(9)
        );
        let plain = PathOnly(BTreeMap::from([
            ("/", FileKind::Dir),
            ("/l", FileKind::Symlink),
        ]));
        let (_, mut p) = r.mount(Arc::new(plain), opts());
        let l = p.walk(r, 0, &["l"]).unwrap().1.unwrap();
        assert_eq!(p.getattr(r, l).unwrap().mode, 0o120_777);
        assert_eq!(p.statfs(r, 0).unwrap().bavail, 7, "bavail follows bfree");
        assert_eq!(
            *r.logs.lock().unwrap(),
            [""; 0],
            "no log line for any of them"
        );
    }

    #[test]
    fn counts_are_clamped_and_readdir_never_splits_an_entry() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = MemFs::new();
        fs.write_file("/big", vec![7u8; 65_536]).unwrap();
        let names: Vec<String> = (0..12).map(|i| format!("{i:020}")).collect();
        for n in &names {
            fs.write_file(&format!("/d/{n}"), "").unwrap();
        }
        let (_, name) = r.add(Arc::new(fs), opts());
        let mut c = r.client();
        assert_eq!(c.version(r, 8_192), Ok((8_192, "9P2000.L".to_string())));
        c.attach(r, &name, 0).unwrap();
        let big = c.open(r, "big", O_RDONLY).unwrap();
        assert_eq!(c.read(r, big, 0, 1 << 20).unwrap().len(), 8_192 - 11);
        let d = c.open(r, "d", O_RDONLY).unwrap();
        for (offset, want) in [(0, &["."][..]), (1, &[".."][..]), (2, &[][..])] {
            let part = c.readdir(r, d, offset, 30).unwrap();
            let got: Vec<&str> = part.iter().map(|e| e.name.as_str()).collect();
            assert_eq!(got, want, "whole entries only, at offset {offset}");
        }
        let all = c.readdir_all(r, d, 64).unwrap();
        let mut want = vec![".".to_string(), "..".to_string()];
        want.extend(names);
        assert_eq!(all, want, "every name once, in order");
        // A frame one byte over msize resets the connection and releases the session's files.
        let data = vec![0u8; 8_193 - HDR - 16];
        let body = Enc::new()
            .u32(big)
            .u64(0)
            .u32(data.len() as u32)
            .bytes(&data);
        c.send(r, T_WRITE, body, 9);
        c.sync(r);
        assert!(c.g.was_reset);
        let rel = std::mem::take(&mut r.released);
        assert_eq!(rel.len(), 1);
        assert_eq!((rel[0].files.len(), rel[0].fs.is_some()), (1, false));
        let logs = r.logs.lock().unwrap().clone();
        assert!(
            logs.iter()
                .any(|l| l == "[9p] fs1: a 9p message of 8193 bytes (at most 8192); resetting"),
            "{logs:?}"
        );
    }

    // --- The rules of Task 4: order, timeouts, the path gate, stale fids, the caps ---

    const MS: Duration = Duration::from_millis(1);

    /// Node's options with a 50 ms request timeout.
    fn fast() -> ExportOpts {
        ExportOpts {
            timeout: 50 * MS,
            ..opts()
        }
    }

    fn walk_body(fid: u32, newfid: u32, names: &[&str]) -> Enc {
        let mut e = Enc::new().u32(fid).u32(newfid).u16(names.len() as u16);
        for n in names {
            e = e.str(n);
        }
        e
    }

    fn write_body(fid: u32, offset: u64, data: &[u8]) -> Enc {
        Enc::new()
            .u32(fid)
            .u64(offset)
            .u32(data.len() as u32)
            .bytes(data)
    }

    /// The tags of the jobs handed out and not yet run.
    fn held_tags(r: &P9Rig) -> Vec<u16> {
        r.held.iter().map(|(_, j)| j.tag()).collect()
    }

    /// Runs the held job of `tag`.
    fn run_tag(r: &mut P9Rig, tag: u16) {
        let at = r.held.iter().position(|(_, j)| j.tag() == tag);
        let at = at.unwrap_or_else(|| panic!("no job for tag {tag}: {:?}", held_tags(r)));
        r.run(at);
    }

    /// Each reply's tag, and its errno if it is an Rlerror.
    fn errnos(got: Vec<(u16, Result<Vec<u8>, u32>)>) -> Vec<(u16, Option<u32>)> {
        got.into_iter().map(|(t, f)| (t, f.err())).collect()
    }

    /// One reply that must be there: its frame.
    fn the_reply(r: &mut P9Rig, c: &mut P9Client, tag: u16) -> Vec<u8> {
        let got = c.replies(r);
        assert_eq!(got.len(), 1, "one reply: {:?}", errnos(got));
        assert_eq!(got[0].0, tag);
        got.into_iter().next().unwrap().1.expect("not an error")
    }

    #[test]
    fn writes_through_one_fid_run_in_order() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let order = Arc::new(Mutex::new(Vec::<String>::new()));
        let store = Arc::new(Mutex::new(vec![0u8; 16]));
        let (o, s) = (order.clone(), store.clone());
        let fs = files_only(move |_| {
            let (o, s) = (o.clone(), s.clone());
            Ok(TestFile::text("").writes(move |off, data| {
                o.lock()
                    .unwrap()
                    .push(String::from_utf8_lossy(data).into_owned());
                let at = off as usize;
                s.lock().unwrap()[at..at + data.len()].copy_from_slice(data);
                Ok(data.len() as u32)
            }))
        });
        let (_, mut c) = r.mount(Arc::new(fs), opts());
        let fid = c.open(r, "f", O_RDWR).unwrap();
        let want: Vec<String> = (b'a'..=b'l')
            .map(|b| char::from(b).to_string().repeat(4))
            .collect();
        r.mode = RunMode::Held;
        for (i, w) in want.iter().enumerate() {
            c.send(r, T_WRITE, write_body(fid, 0, w.as_bytes()), 10 + i as u16);
        }
        let mut got = Vec::new();
        while !r.held.is_empty() {
            assert_eq!(r.held.len(), 1, "only the head of the fid's chain is out");
            r.run(0);
            for (tag, f) in c.replies(r) {
                got.push((tag, f.map(|f| Dec::new(&f).u32())));
            }
        }
        assert_eq!(*order.lock().unwrap(), want);
        assert_eq!(&store.lock().unwrap()[..4], b"llll");
        let answered: Vec<(u16, Result<u32, u32>)> = (10..22).map(|t| (t, Ok(4))).collect();
        assert_eq!(got, answered);
    }

    #[test]
    fn a_hung_call_times_out_and_a_late_open_is_closed() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let closed = Arc::new(AtomicUsize::new(0));
        let n = closed.clone();
        let fs = files_only(move |_| {
            Ok(TestFile::text("ok")
                .writes(|_, d| Ok(d.len() as u32))
                .counting(&n))
        });
        let (_, mut c) = r.mount(Arc::new(fs), fast());
        let hang = c.open(r, "hang", O_RDONLY).unwrap();
        r.mode = RunMode::Held;
        c.send(r, T_READ, read_body(hang, 1), 1);
        assert_eq!(held_tags(r), [1]);
        r.advance(49 * MS);
        assert!(c.replies(r).is_empty(), "not before its time");
        r.advance(MS);
        assert_eq!(errnos(c.replies(r)), [(1, Some(110))]);
        let line = |what| {
            format!(
                "[9p] fs1: {what}: the handler did not answer within 50 ms; the guest gets ETIMEDOUT"
            )
        };
        assert_eq!(*r.logs.lock().unwrap(), [line("read")]);
        // An open that answers after its timeout: the file it opened is let go.
        r.mode = RunMode::Inline;
        let slow = c.walk(r, 0, &["slow-open"]).unwrap().1.unwrap();
        r.mode = RunMode::Held;
        c.send(r, T_LOPEN, Enc::new().u32(slow).u32(O_RDONLY), 2);
        r.advance(50 * MS);
        assert_eq!(errnos(c.replies(r)), [(2, Some(110))]);
        r.released.clear();
        run_tag(r, 2);
        assert!(c.replies(r).is_empty(), "a late answer is dropped");
        assert_eq!(r.released.len(), 1);
        assert_eq!(r.released[0].files.len(), 1);
        assert_eq!(closed.load(SeqCst), 0, "not dropped on the loop");
        r.released.clear();
        assert_eq!(
            closed.load(SeqCst),
            1,
            "the file opened after the timeout is closed"
        );
        r.mode = RunMode::Inline;
        assert_eq!(
            c.read(r, slow, 0, 1).err(),
            Some(9),
            "the fid did not keep it"
        );
        // A hung write holds the fid's next write back until its own timeout, no longer.
        let w = c.open(r, "w", O_RDWR).unwrap();
        r.mode = RunMode::Held;
        c.send(r, T_WRITE, write_body(w, 0, b"first"), 3);
        r.advance(10 * MS);
        c.send(r, T_WRITE, write_body(w, 0, b"second"), 4);
        assert_eq!(held_tags(r), [1, 3], "the second write waits for the first");
        r.advance(40 * MS);
        assert_eq!(errnos(c.replies(r)), [(3, Some(110))]);
        assert_eq!(held_tags(r), [1, 3, 4], "out once the first timed out");
        run_tag(r, 4);
        assert_eq!(Dec::new(&the_reply(r, &mut c, 4)).u32(), 6);
        r.mode = RunMode::Inline;
        let ok = c.open(r, "ok", O_RDONLY).unwrap();
        assert_eq!(c.read(r, ok, 0, 2).unwrap(), b"ok");
        // The hung calls return at last: nothing reaches the guest.
        run_tag(r, 1);
        run_tag(r, 3);
        r.advance(80 * MS);
        assert!(c.replies(r).is_empty());
        assert_eq!(c.stray, [0u16; 0], "a late answer is dropped");
        assert_eq!(
            *r.logs.lock().unwrap(),
            [line("read"), line("lopen"), line("write")]
        );
    }

    #[test]
    fn the_path_gate_with_a_hung_call() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/f", "data"), ("/g", "x")]);
        fs.mkdirp("/d").unwrap();
        let (_, mut c) = r.mount(Arc::new(fs.clone()), fast());
        let f = c.open(r, "f", O_RDONLY).unwrap();
        r.mode = RunMode::Held;
        c.send(r, T_WALK, walk_body(0, 100, &["hang"]), 1);
        r.advance(50 * MS);
        assert_eq!(errnos(c.replies(r)), [(1, Some(110))]);
        // The walk is still in the backend: a remove must not run beside it.
        c.send(r, T_UNLINKAT, Enc::new().u32(0).str("g").u32(0), 2);
        assert_eq!(held_tags(r), [1], "the remove waits at the gate");
        r.advance(10 * MS);
        c.send(r, T_WALK, walk_body(0, 101, &["d"]), 3);
        assert_eq!(held_tags(r), [1], "a later path request waits behind it");
        c.send(r, T_READ, read_body(f, 4), 4);
        assert_eq!(held_tags(r), [1, 4], "an open file's read goes on");
        run_tag(r, 4);
        assert_eq!(rread(&the_reply(r, &mut c, 4)), b"data");
        r.advance(40 * MS);
        assert_eq!(errnos(c.replies(r)), [(2, Some(110))]);
        assert_eq!(
            held_tags(r),
            [1, 3],
            "the walk goes on once the remove gave up"
        );
        run_tag(r, 3);
        assert_eq!(Dec::new(&the_reply(r, &mut c, 3)).u16(), 1);
        assert_eq!(fs.read_file("/g").unwrap(), b"x");
        run_tag(r, 1);
        assert!(c.replies(r).is_empty());
        assert_eq!(
            fs.read_file("/g").unwrap(),
            b"x",
            "the remove that timed out never ran"
        );
        r.mode = RunMode::Inline;
        c.unlinkat(r, 0, "g", 0).unwrap();
        assert_eq!(c.walk(r, 0, &["g"]).err(), Some(2));
        assert_eq!(c.stray, [0u16; 0]);
    }

    #[test]
    fn stale_fids_answer_estale_after_their_directory_goes() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/a/secret", "guest\n")]);
        let (_, mut c) = r.mount(Arc::new(fs.clone()), opts());
        // The guest keeps fids on a directory and a file in it, then puts a symlink in its place.
        let sfid = c.walk(r, 0, &["a", "secret"]).unwrap().1.unwrap();
        let dfid = c.walk(r, 0, &["a"]).unwrap().1.unwrap();
        c.unlinkat(r, dfid, "secret", 0).unwrap();
        c.unlinkat(r, 0, "a", 0x200).unwrap();
        c.symlink(r, 0, "a", "/outside").unwrap();
        assert_eq!(c.getattr(r, sfid).err(), Some(116), "getattr, file fid");
        assert_eq!(
            c.lopen(r, sfid, O_RDONLY).err(),
            Some(116),
            "open, file fid"
        );
        assert_eq!(c.lopen(r, dfid, O_RDONLY).err(), Some(116), "open, dir fid");
        assert_eq!(c.walk(r, dfid, &["secret"]).err(), Some(116), "walk below");
        assert_eq!(c.readdir(r, dfid, 0, 8192).err(), Some(116), "readdir");
        assert_eq!(c.lcreate(r, dfid, "planted", O_RDWR).err(), Some(116));
        assert_eq!(c.mkdir(r, dfid, "planted-dir").err(), Some(116));
        assert_eq!(c.symlink(r, dfid, "planted-link", "/etc").err(), Some(116));
        assert_eq!(c.unlinkat(r, dfid, "secret", 0), Err(116));
        assert_eq!(c.renameat(r, dfid, "secret", 0, "pulled"), Err(116));
        assert_eq!(fs.list("/"), ["a"], "nothing made or moved");
        assert_eq!(fs.stat("/a").unwrap().kind, FileKind::Symlink);
    }

    #[test]
    fn a_remove_or_rename_runs_alone_among_path_requests() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/a/secret", "guest\n")]);
        fs.mkdirp("/b").unwrap();
        let (_, mut c) = r.mount(Arc::new(fs.clone()), opts());
        let afid = c.walk(r, 0, &["a"]).unwrap().1.unwrap();
        let bfid = c.walk(r, 0, &["b"]).unwrap().1.unwrap();
        r.mode = RunMode::Held;
        // A walk is in the backend when the guest removes the name it walks to.
        c.send(r, T_WALK, walk_body(0, 100, &["a", "secret"]), 1);
        c.send(r, T_UNLINKAT, Enc::new().u32(afid).str("secret").u32(0), 2);
        assert_eq!(held_tags(r), [1], "the remove waits for the walk");
        run_tag(r, 1);
        assert_eq!(Dec::new(&the_reply(r, &mut c, 1)).u16(), 2, "walked");
        assert_eq!(held_tags(r), [2], "then removed");
        run_tag(r, 2);
        the_reply(r, &mut c, 2);
        r.mode = RunMode::Inline;
        c.unlinkat(r, 0, "a", 0x200).unwrap();
        c.symlink(r, 0, "a", "/outside").unwrap();
        assert_eq!(
            c.lopen(r, 100, O_RDONLY).err(),
            Some(116),
            "the walked fid is stale once its directory is gone"
        );
        // A mkdir is on its way to the backend when the guest removes its directory.
        r.mode = RunMode::Held;
        let mkdir = Enc::new().u32(bfid).str("planted").u32(0o755).u32(0);
        c.send(r, T_MKDIR, mkdir, 3);
        c.send(r, T_UNLINKAT, Enc::new().u32(0).str("b").u32(0x200), 4);
        assert_eq!(held_tags(r), [3]);
        run_tag(r, 3);
        the_reply(r, &mut c, 3);
        run_tag(r, 4);
        assert_eq!(
            errnos(c.replies(r)),
            [(4, Some(39))],
            "the rmdir ran after the mkdir, and found its directory"
        );
        assert_eq!(fs.stat("/b/planted").unwrap().kind, FileKind::Dir);
        // A rename is in the backend: path requests wait for it, then see where things went.
        let rename = Enc::new().u32(0).str("b").u32(0).str("c");
        c.send(r, T_RENAMEAT, rename, 5);
        c.send(r, T_WALK, walk_body(bfid, 101, &["planted"]), 6);
        assert_eq!(held_tags(r), [5]);
        run_tag(r, 5);
        the_reply(r, &mut c, 5);
        assert_eq!(held_tags(r), [6]);
        run_tag(r, 6);
        assert_eq!(Dec::new(&the_reply(r, &mut c, 6)).u16(), 1);
        r.mode = RunMode::Inline;
        assert_eq!(
            c.getattr(r, 101).unwrap().mode & 0o170_000,
            0o040_000,
            "the walk ran after the rename, below the directory's new name"
        );
    }

    #[test]
    fn a_directory_known_by_several_names_is_stale_under_each() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/a/secret", "guest\n"), ("/b/secret", "guest\n")]);
        let lower = Lower(Arc::new(fs.clone()));
        let (_, mut c) = r.mount(Arc::new(lower), opts());
        fn to(r: &mut P9Rig, c: &mut P9Client, fid: u32, names: &[&str]) -> u32 {
            c.walk(r, fid, names).unwrap().1.unwrap()
        }
        // Removed under another spelling.
        let kept = to(r, &mut c, 0, &["a", "secret"]);
        let kept_dir = to(r, &mut c, 0, &["a"]);
        let upper = to(r, &mut c, 0, &["A"]);
        c.unlinkat(r, upper, "secret", 0).unwrap();
        c.unlinkat(r, 0, "A", 0x200).unwrap();
        c.symlink(r, 0, "a", "/outside").unwrap();
        assert_eq!(c.lopen(r, kept, O_RDONLY).err(), Some(116));
        assert_eq!(c.getattr(r, kept).err(), Some(116));
        assert_eq!(c.walk(r, kept_dir, &["secret"]).err(), Some(116));
        assert_eq!(c.mkdir(r, kept_dir, "planted").err(), Some(116));
        // Renamed under another spelling: that fid cannot follow and is stale; one under the
        // spelling used follows.
        let other = to(r, &mut c, 0, &["b", "secret"]);
        let used = to(r, &mut c, 0, &["B", "secret"]);
        c.renameat(r, 0, "B", 0, "moved").unwrap();
        c.symlink(r, 0, "b", "/outside").unwrap();
        assert_eq!(c.lopen(r, other, O_RDONLY).err(), Some(116));
        c.lopen(r, used, O_RDONLY).unwrap();
        assert_eq!(c.read(r, used, 0, 100).unwrap(), b"guest\n");
        // A rename to another spelling of the same name replaces nothing.
        let in_moved = to(r, &mut c, 0, &["moved", "secret"]);
        c.renameat(r, 0, "moved", 0, "MOVED").unwrap();
        assert_eq!(c.getattr(r, in_moved).unwrap().size, 6);
        // A fid moved by a rename is found under its new directories, one of them renamed
        // under another spelling.
        for (up, name) in [(&[][..], "p"), (&["p"][..], "x"), (&[][..], "q")] {
            let d = to(r, &mut c, 0, up);
            c.mkdir(r, d, name).unwrap();
        }
        fs.write_file("/p/x/secret", "guest\n").unwrap();
        let deep = to(r, &mut c, 0, &["p", "x", "secret"]);
        let deep_dir = to(r, &mut c, 0, &["p", "x"]);
        let (p, q) = (to(r, &mut c, 0, &["p"]), to(r, &mut c, 0, &["q"]));
        c.renameat(r, p, "x", q, "x").unwrap();
        assert_eq!(c.getattr(r, deep).unwrap().size, 6);
        c.renameat(r, 0, "Q", 0, "r").unwrap();
        c.symlink(r, 0, "q", "/outside").unwrap();
        assert_eq!(c.lopen(r, deep, O_RDWR).err(), Some(116));
        assert_eq!(c.mkdir(r, deep_dir, "planted").err(), Some(116));
        // A file fid whose name the guest makes a directory under another spelling never
        // becomes a directory fid.
        fs.write_file("/f", "file\n").unwrap();
        let ffid = to(r, &mut c, 0, &["f"]);
        c.unlinkat(r, 0, "F", 0).unwrap();
        c.mkdir(r, 0, "F").unwrap();
        assert_eq!(c.lopen(r, ffid, O_RDONLY).err(), Some(116));
        c.unlinkat(r, 0, "F", 0x200).unwrap();
        c.symlink(r, 0, "f", "/outside").unwrap();
        assert_eq!(c.readdir(r, ffid, 0, 8192).err(), Some(20));
        assert_eq!(c.walk(r, ffid, &["secret"]).err(), Some(20));
        let mut top = fs.list("/");
        top.sort();
        assert_eq!(top, ["a", "b", "f", "moved", "p", "q", "r"]);
        assert_eq!(fs.list("/moved"), ["secret"], "nothing planted");
        assert_eq!(fs.list("/p"), [""; 0]);
        assert_eq!(fs.list("/r/x"), ["secret"]);
    }

    #[test]
    fn fids_moved_out_of_a_directory_stay_good() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/a/f", "data\n"), ("/c/f", "data\n")]);
        for d in ["/a/sub", "/b", "/c/sub"] {
            fs.mkdirp(d).unwrap();
        }
        let (_, mut c) = r.mount(Arc::new(fs.clone()), opts());
        let a = c.walk(r, 0, &["a"]).unwrap().1.unwrap();
        let b = c.walk(r, 0, &["b"]).unwrap().1.unwrap();
        let cd = c.walk(r, 0, &["c"]).unwrap().1.unwrap();
        for (from, how) in [(a, "removed"), (cd, "renamed")] {
            let f = c.walk(r, from, &["f"]).unwrap().1.unwrap();
            let sub = c.walk(r, from, &["sub"]).unwrap().1.unwrap();
            c.renameat(r, from, "f", b, &format!("f-{how}")).unwrap();
            c.renameat(r, from, "sub", b, &format!("sub-{how}"))
                .unwrap();
            if how == "removed" {
                c.unlinkat(r, 0, "a", 0x200).unwrap();
            } else {
                c.renameat(r, 0, "c", 0, "elsewhere").unwrap();
            }
            assert_eq!(c.getattr(r, f).unwrap().size, 5, "{how}");
            c.lopen(r, f, O_RDONLY).unwrap();
            assert_eq!(c.read(r, f, 0, 10).unwrap(), b"data\n");
            c.mkdir(r, sub, "x").unwrap();
            let made = fs.stat(&format!("/b/sub-{how}/x")).unwrap();
            assert_eq!(made.kind, FileKind::Dir, "{how}");
        }
    }

    #[test]
    fn fids_and_open_files_past_the_caps_answer_enfile_and_emfile() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/f1", "1"), ("/f2", "2"), ("/f3", "3")]);
        let four = ExportOpts { fids: 4, ..opts() };
        let (_, name) = r.add(Arc::new(fs.clone()), four);
        let mut c = r.client();
        c.attach(r, &name, 0).unwrap();
        let f1 = c.walk(r, 0, &["f1"]).unwrap().1.unwrap();
        let _f2 = c.walk(r, 0, &["f2"]).unwrap().1.unwrap();
        let f3 = c.walk(r, 0, &["f3"]).unwrap().1.unwrap();
        assert_eq!(c.walk(r, 0, &["f1"]).err(), Some(23), "a fifth fid");
        assert_eq!(
            c.attach(r, &name, 50).err(),
            Some(23),
            "an attach to a new fid"
        );
        assert_eq!(
            c.walk_to(r, 0, f1, &["f2"]).map(|q| q.len()),
            Ok(1),
            "a walk onto a fid in use holds no more"
        );
        c.clunk(r, f3).unwrap();
        let f3 = c.walk(r, 0, &["f3"]).unwrap().1.unwrap();
        // Two walks out at once with room for one: the second answers ENFILE as it lands.
        c.clunk(r, f3).unwrap();
        r.mode = RunMode::Held;
        c.send(r, T_WALK, walk_body(0, 90, &["f1"]), 1);
        c.send(r, T_WALK, walk_body(0, 91, &["f2"]), 2);
        assert_eq!(held_tags(r), [1, 2]);
        run_tag(r, 1);
        run_tag(r, 2);
        assert_eq!(errnos(c.replies(r)), [(1, None), (2, Some(23))]);
        r.mode = RunMode::Inline;
        assert_eq!(c.getattr(r, 91).err(), Some(9), "no fid past the cap");
        let two = ExportOpts {
            open_files: 2,
            ..opts()
        };
        let (_, mut c) = r.mount(Arc::new(fs.clone()), two);
        let o1 = c.open(r, "f1", O_RDONLY).unwrap();
        let o2 = c.open(r, "f2", O_RDWR).unwrap();
        assert_eq!(
            c.open(r, "f3", O_RDONLY).err(),
            Some(24),
            "a third open file"
        );
        let d = c.walk(r, 0, NONE).unwrap().1.unwrap();
        assert_eq!(c.lcreate(r, d, "new", O_RDWR).err(), Some(24));
        assert!(!fs.exists("/new"), "refused before the backend");
        c.lopen(r, d, O_RDONLY).unwrap();
        c.lopen(r, o1, O_RDONLY).unwrap();
        assert_eq!(
            c.read(r, o1, 0, 9).unwrap(),
            b"1",
            "a directory, and a fid opened again, open no more"
        );
        c.clunk(r, o2).unwrap();
        let o3 = c.open(r, "f3", O_RDONLY).unwrap();
        assert_eq!(c.read(r, o3, 0, 9).unwrap(), b"3", "after a clunk");
        // Two opens out at once with room for one: the second's file is let go, EMFILE.
        c.clunk(r, o3).unwrap();
        let (w1, w2) = (90, 91);
        c.walk_to(r, 0, w1, &["f2"]).unwrap();
        c.walk_to(r, 0, w2, &["f3"]).unwrap();
        r.mode = RunMode::Held;
        c.send(r, T_LOPEN, Enc::new().u32(w1).u32(O_RDONLY), 3);
        c.send(r, T_LOPEN, Enc::new().u32(w2).u32(O_RDONLY), 4);
        r.released.clear();
        run_tag(r, 3);
        run_tag(r, 4);
        assert_eq!(errnos(c.replies(r)), [(3, None), (4, Some(24))]);
        assert_eq!(r.released.len(), 1, "the late file is let go");
        r.mode = RunMode::Inline;
        assert_eq!(c.read(r, w2, 0, 9).err(), Some(9), "w2 is not open");
        assert_eq!(c.read(r, w1, 0, 9).unwrap(), b"2");
    }

    /// The bytes of the cached listings of a saved session.
    fn listed_bytes(saved: &ExportSave) -> Vec<usize> {
        let entry = std::mem::size_of::<FsDirEntry>();
        let dirs = saved.fids.iter().filter_map(|f| f.dir.as_ref());
        dirs.map(|d| d.iter().map(|e| entry + e.name.len()).sum())
            .collect()
    }

    #[test]
    fn cached_listings_stay_within_the_session_budget() {
        const BUDGET: usize = 1 << 20;
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = MemFs::new();
        let names: Vec<String> = (0..1_000).map(|i| format!("{i:0>200}")).collect();
        for n in &names {
            fs.write_file(&format!("/d/{n}"), "").unwrap();
        }
        let small = ExportOpts {
            fid_bytes: BUDGET,
            ..opts()
        };
        let (id, mut c) = r.mount(Arc::new(fs.clone()), small);
        // A reader per fid with one entry read, as `getdents` on many descriptors does.
        let fids: Vec<u32> = (0..20)
            .map(|_| c.open(r, "/d", O_RDONLY).unwrap())
            .collect();
        for &d in &fids {
            assert_eq!(c.readdir(r, d, 0, 64).unwrap().len(), 2, ". and ..");
        }
        let held = listed_bytes(&r.save(id).unwrap());
        let one = held.iter().max().copied().unwrap_or(0);
        assert!(one > 200_000, "a listing of {one} bytes");
        let sum: usize = held.iter().sum();
        assert!(sum <= BUDGET, "{} listings of {sum} bytes", held.len());
        // A reader whose listing went reads the directory again, from where it was.
        let rest = c.readdir(r, fids[0], 2, 8192).unwrap();
        assert_eq!(rest[0].name, names[0]);
        let mut got: Vec<String> = Vec::new();
        let mut at = 2;
        loop {
            let part = c.readdir(r, fids[1], at, 8192).unwrap();
            let Some(last) = part.last() else { break };
            at = last.offset;
            got.extend(part.into_iter().map(|e| e.name));
        }
        assert_eq!(got, names, "every name once");
        let saved = r.save(id).unwrap();
        let f = saved.fids.iter().find(|f| f.fid == fids[1]).unwrap();
        assert_eq!(f.dir, None, "a listing read to its end is dropped");
        assert!(listed_bytes(&saved).iter().sum::<usize>() <= BUDGET);
    }

    #[test]
    fn fid_paths_past_the_session_budget_answer_enfile() {
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let deep = format!("/{}/f", ["d"; 100].join("/"));
        let fs = mem(&[(deep.as_str(), "x")]);
        let path = deep.trim_start_matches('/').split('/').collect::<Vec<_>>();
        let small = ExportOpts {
            fid_bytes: 64 * 1024,
            ..opts()
        };
        let (_, mut c) = r.mount(Arc::new(fs.clone()), small);
        let mut fids = Vec::new();
        let refused = loop {
            assert!(fids.len() < 1_000, "no bound on the paths");
            match c.walk(r, 0, &path) {
                Ok((_, Some(f))) => fids.push(f),
                other => break other.err(),
            }
        };
        assert_eq!(refused, Some(23), "after {} fids", fids.len());
        assert!(fids.len() > 10, "{}", fids.len());
        c.clunk(r, fids[0]).unwrap();
        assert!(c.walk(r, 0, &path).unwrap().1.is_some(), "after a clunk");
        assert_eq!(c.walk(r, 0, &["d"]).map(|w| w.1.is_some()), Ok(true));
    }

    /// The fid bytes of the one connection: counted, and summed over its fids.
    fn fid_bytes(r: &P9Rig) -> (usize, usize) {
        let all = r.srv.sizes();
        assert_eq!(all.len(), 1);
        all[0].1.held
    }

    #[test]
    fn a_rename_that_grows_fid_paths_past_the_budget_answers_enfile() {
        const BUDGET: usize = 64 * 1024;
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let deep: Vec<String> = (0..20).map(|i| format!("{i:0>100}")).collect();
        let fs = mem(&[(format!("/{}/x", deep.join("/")).as_str(), "")]);
        for i in 0..200 {
            fs.write_file(&format!("/a/f{i}"), "").unwrap();
        }
        let small = ExportOpts {
            fid_bytes: BUDGET,
            ..opts()
        };
        let (_, mut c) = r.mount(Arc::new(fs.clone()), small);
        for i in 0..200 {
            let f = c.walk(r, 0, &["a", &format!("f{i}")]).unwrap().1;
            assert!(f.is_some(), "fid {i}");
        }
        let nd = c.walk(r, 0, &deep).unwrap().1.expect("the deep directory");
        assert!(fid_bytes(r).0 < BUDGET / 2, "{:?}", fid_bytes(r));
        // Each of the 200 fids would grow by about 2.5 KB: 500 KB against 64 KiB.
        assert_eq!(c.renameat(r, 0, "a", nd, "a"), Err(23));
        let (counted, held) = fid_bytes(r);
        assert!(counted == held && held <= BUDGET, "{counted} {held}");
        assert!(fs.getattr("/a/f0").is_ok(), "the backend renamed nothing");
        // A rename that fits still goes through.
        assert_eq!(c.renameat(r, 0, "a", 0, "b"), Ok(()));
        assert!(fs.getattr("/b/f0").is_ok());
    }

    #[test]
    fn an_lcreate_that_grows_its_fid_past_the_budget_answers_enfile() {
        const BUDGET: usize = 4_096;
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = mem(&[("/d/x", "")]);
        let small = ExportOpts {
            fid_bytes: BUDGET,
            ..opts()
        };
        let (_, mut c) = r.mount(Arc::new(fs.clone()), small);
        let mut fids = Vec::new();
        while let Ok((_, Some(f))) = c.walk(r, 0, &["d"]) {
            fids.push(f);
            assert!(fids.len() < 1_000, "no bound on the paths");
        }
        // One walk's room back: less than the 201 bytes the name adds.
        c.clunk(r, fids.pop().unwrap()).unwrap();
        let long = "n".repeat(200);
        assert_eq!(c.lcreate(r, fids[0], &long, O_RDWR), Err(23));
        let (counted, held) = fid_bytes(r);
        assert!(counted == held && held <= BUDGET, "{counted} {held}");
        assert!(
            fs.getattr(&format!("/d/{long}")).is_err(),
            "nothing created"
        );
    }

    /// A reply's fields add up to its size.
    fn check_reply(f: &[u8]) {
        let mut d = Dec::new(f);
        let rest = match d.kind() {
            R_LERROR | R_WRITE => 4,
            R_ATTACH | R_MKDIR | R_SYMLINK => 13,
            R_LOPEN | R_LCREATE => 17,
            R_GETATTR => 153,
            R_STATFS => 60,
            R_LOCK => 1,
            R_FLUSH | R_CLUNK | R_REMOVE | R_FSYNC | R_SETATTR | R_LINK | R_RENAME | R_RENAMEAT
            | R_UNLINKAT => 0,
            R_VERSION => {
                d.u32();
                usize::from(d.u16())
            }
            R_WALK => 13 * usize::from(d.u16()),
            R_READ => d.u32() as usize,
            R_READLINK => usize::from(d.u16()),
            R_GETLOCK => {
                d.take(21);
                usize::from(d.u16())
            }
            R_READDIR => {
                let n = d.u32() as usize;
                assert_eq!(d.rest(), n, "Rreaddir's count");
                while d.rest() > 0 {
                    d.take(13 + 8 + 1);
                    let k = usize::from(d.u16());
                    d.take(k);
                }
                0
            }
            k => panic!("a reply of type {k}"),
        };
        assert_eq!(d.rest(), rest, "reply type {}", d.kind());
    }

    /// Random requests: mostly well formed on fids that may be in use, else of any type, cut
    /// short, a flush, or a burst of large reads; and the msize asked for by a Tversion.
    fn random_frames(g: &mut Rng, aname: &str, msize: u32) -> (Vec<Vec<u8>>, Option<u32>) {
        const NAMES: [&str; 18] = [
            "a", "a", "b", "c.txt", "x", "d", "d", "big", "big", "l", "count", "new", "new", "..",
            ".", "", "A", "e",
        ];
        const KINDS: [u8; 24] = [
            T_WALK, T_WALK, T_LOPEN, T_LOPEN, T_LCREATE, T_MKDIR, T_SYMLINK, T_LINK, T_UNLINKAT,
            T_RENAMEAT, T_RENAME, T_READLINK, T_GETATTR, T_SETATTR, T_READDIR, T_READ, T_READ,
            T_WRITE, T_WRITE, T_FSYNC, T_CLUNK, T_REMOVE, T_STATFS, T_GETLOCK,
        ];
        let tag = g.below(48) as u16;
        // Half the time one of the first few fids, which are most likely in use.
        let fid = |g: &mut Rng| {
            let n = if g.below(2) == 0 { 4 } else { 24 };
            g.below(n) as u32
        };
        let newfid = |g: &mut Rng| 1 + g.below(23) as u32;
        let name = |g: &mut Rng| NAMES[g.below(NAMES.len() as u64) as usize];
        let one = |f: Vec<u8>| (vec![f], None);
        if g.below(1000) < 3 {
            let m = [MIN_MSIZE, 8192, 1 << 20][g.below(3) as usize];
            let e = Enc::new().u32(m).str(VERSION);
            return (vec![e.frame(T_VERSION, NOTAG)], Some(m));
        }
        let pick = g.below(100);
        let kind = match pick {
            0..8 => return one(Enc::new().u16(g.below(48) as u16).frame(T_FLUSH, tag)),
            8..14 => {
                let body: Vec<u8> = (0..g.below(48)).map(|_| g.next() as u8).collect();
                return one(Enc::new().bytes(&body).frame(g.next() as u8, tag));
            }
            14..16 => {
                // As many ".." as the frame holds: a reply of one qid each would pass msize.
                let n = ((msize as usize - 40) / 4).min(3_000);
                let mut e = Enc::new().u32(0).u32(newfid(g)).u16(n as u16);
                for _ in 0..n {
                    e = e.str("..");
                }
                return one(e.frame(T_WALK, tag));
            }
            16..18 => {
                let aname = if g.below(4) == 0 { "fs999" } else { aname };
                let fid = if g.below(2) == 0 { 0 } else { fid(g) };
                let e = Enc::new().u32(fid).u32(NOFID).str("root").str(aname);
                return one(e.u32(g.below(3) as u32).frame(T_ATTACH, tag));
            }
            18..23 => {
                // A large file opened and read whole: replies of msize each.
                let k = newfid(g);
                let mut frames = vec![
                    walk_body(0, k, &["big"]).frame(T_WALK, tag),
                    Enc::new().u32(k).u32(0).frame(T_LOPEN, tag.wrapping_add(1)),
                ];
                for i in 0..4 {
                    let read = Enc::new().u32(k).u64(g.below(150_000)).u32(1 << 18);
                    frames.push(read.frame(T_READ, tag.wrapping_add(2 + i)));
                }
                return (frames, None);
            }
            _ => KINDS[g.below(KINDS.len() as u64) as usize],
        };
        let e = match kind {
            T_WALK => {
                let n = g.below(4);
                let mut e = Enc::new().u32(fid(g)).u32(newfid(g)).u16(n as u16);
                for _ in 0..n {
                    e = e.str(name(g));
                }
                e
            }
            T_LOPEN => {
                let flags = [0, 1, 2, 2 | O_TRUNC, 1 | 0o2000][g.below(5) as usize];
                Enc::new().u32(fid(g)).u32(flags)
            }
            T_LCREATE => {
                let flags = [2, 2 | O_EXCL, 2 | O_TRUNC][g.below(3) as usize];
                Enc::new()
                    .u32(fid(g))
                    .str(name(g))
                    .u32(flags)
                    .u32(0o644)
                    .u32(0)
            }
            T_MKDIR => Enc::new().u32(fid(g)).str(name(g)).u32(0o755).u32(0),
            T_SYMLINK => Enc::new().u32(fid(g)).str(name(g)).str(name(g)).u32(0),
            T_LINK => Enc::new().u32(fid(g)).u32(fid(g)).str(name(g)),
            T_UNLINKAT => {
                let flags = if g.below(2) == 0 { 0 } else { 0x200 };
                Enc::new().u32(fid(g)).str(name(g)).u32(flags)
            }
            T_RENAMEAT => Enc::new().u32(fid(g)).str(name(g)).u32(fid(g)).str(name(g)),
            T_RENAME => Enc::new().u32(fid(g)).u32(fid(g)).str(name(g)),
            T_GETATTR => Enc::new().u32(fid(g)).u64(0x7ff),
            T_SETATTR => Enc::new()
                .u32(fid(g))
                .u32(g.below(0x200) as u32)
                .u32(0o644)
                .u32(1000)
                .u32(1000)
                .u64(g.below(300_000))
                .u64(g.below(1 << 31))
                .u64(g.below(1_000_000_000))
                .u64(g.below(1 << 31))
                .u64(g.below(1_000_000_000)),
            T_READDIR => Enc::new()
                .u32(fid(g))
                .u64(g.below(6))
                .u32(g.below(1 << 18) as u32),
            T_READ => Enc::new()
                .u32(fid(g))
                .u64(g.below(250_000))
                .u32(g.below(1 << 18) as u32),
            T_WRITE => {
                let n = if g.below(20) == 0 {
                    g.below(4_000)
                } else {
                    g.below(64)
                };
                let data = vec![b'w'; n as usize];
                write_body(fid(g), g.below(4096), &data)
            }
            T_FSYNC => Enc::new().u32(fid(g)).u32(0),
            T_GETLOCK => Enc::new().u32(fid(g)).u8(0).u64(0).u64(9).u32(1).str("c"),
            // Tclunk and Tremove: the root fid only now and then.
            T_CLUNK | T_REMOVE => Enc::new().u32(if g.below(50) == 0 { 0 } else { newfid(g) }),
            _ => Enc::new().u32(fid(g)),
        };
        let mut f = e.frame(kind, tag);
        if pick < 31 {
            // Cut short: the size field agrees, the fields run out.
            let keep = HDR + g.below((f.len() - HDR) as u64 + 1) as usize;
            f.truncate(keep);
            f[..4].copy_from_slice(&(keep as u32).to_le_bytes());
        }
        one(f)
    }

    /// One connection of the random test: its client, its export's name, and its msize.
    struct Peer {
        c: P9Client,
        name: String,
        msize: u32,
        /// The msize at its attach; later Tversions only lower it.
        top: u32,
    }

    impl Peer {
        fn new(r: &mut P9Rig, fs: &MemFs, caps: &ExportOpts, g: &mut Rng) -> Peer {
            let mode = std::mem::replace(&mut r.mode, RunMode::Inline);
            let (_, name) = r.add(Arc::new(fs.clone()), caps.clone());
            let mut c = r.client();
            let msize = [MIN_MSIZE, 8192, MSIZE][g.below(3) as usize];
            c.version(r, msize).unwrap();
            c.attach(r, &name, 0).unwrap();
            c.frames = Some(Vec::new());
            r.mode = mode;
            Peer {
                c,
                name,
                msize,
                top: msize,
            }
        }

        /// Every reply decodes and fits the msize.
        fn check(&mut self) {
            for f in self
                .c
                .frames
                .as_mut()
                .map(std::mem::take)
                .unwrap_or_default()
            {
                check_reply(&f);
                assert!(f.len() <= self.top as usize, "{} bytes", f.len());
            }
            self.c.stray.clear();
        }
    }

    /// The bounds of each connection, and of the jobs out.
    fn check_sizes(r: &P9Rig, caps: &ExportOpts, top: &mut BTreeMap<ConnId, u32>) {
        let mut out: BTreeMap<ConnId, usize> = BTreeMap::new();
        for (_, j) in &r.held {
            *out.entry(j.conn()).or_default() += 1;
        }
        assert!(out.values().all(|n| *n <= MAX_JOBS), "jobs out: {out:?}");
        for (id, s) in r.srv.sizes() {
            let m = *top.entry(id).or_insert(s.msize) as usize;
            assert!(s.fids <= caps.fids, "{s:?}");
            assert!(s.files.0 <= caps.open_files, "{s:?}");
            assert_eq!(s.files.0, s.files.1, "the count of open files: {s:?}");
            assert_eq!(s.held.0, s.held.1, "the fid bytes: {s:?}");
            assert_eq!(s.listed.0, s.listed.1, "the listings: {s:?}");
            assert!(s.slot_bytes <= WINDOW * m, "{s:?}");
            assert!(s.others <= MAX_REPLIES, "{s:?}");
            assert!(s.window <= WINDOW && s.live_out <= WINDOW, "{s:?}");
            assert!(s.running <= MAX_JOBS && s.queued <= QUEUE, "{s:?}");
        }
    }

    #[test]
    fn random_messages_never_panic_and_stay_bounded() {
        let mut g = Rng::new(0x9b);
        let mut rig = P9Rig::new(RunMode::Inline);
        let r = &mut rig;
        let fs = MemFs::new();
        // The host puts its files back now and then, whatever the guests did to them.
        let refill = |fs: &MemFs| {
            let _ = fs.write_file("/big", vec![7u8; 200_000]);
            for (p, d) in [
                ("/a/b/c.txt", "c"),
                ("/a/x", "x"),
                ("/d/e", "e"),
                ("/new", "n"),
            ] {
                let _ = fs.write_file(p, d);
            }
            let _ = fs.write_link("/l", "a");
            let _ = fs.write_computed("/count", || b"counted".to_vec());
        };
        refill(&fs);
        let caps = ExportOpts {
            timeout: 50 * MS,
            fids: 12,
            open_files: 6,
            fid_bytes: 2_048,
            ..opts()
        };
        let mut peers: Vec<Peer> = (0..4).map(|_| Peer::new(r, &fs, &caps, &mut g)).collect();
        let mut top = BTreeMap::new();
        let mut sent = 0;
        while sent < 20_000 {
            if g.below(100) == 0 {
                refill(&fs);
            }
            if g.below(500) == 0 {
                r.mode = match r.mode {
                    RunMode::Inline => RunMode::Held,
                    RunMode::Held => RunMode::Inline,
                };
            }
            let p = &mut peers[g.below(4) as usize];
            if g.below(300) == 0 {
                // A size under 7 or over msize: the connection resets.
                let size = match g.below(2) {
                    0 => g.below(7) as u32,
                    _ => p.msize + 1 + g.below(1 << 20) as u32,
                };
                p.c.send_raw(r, &size.to_le_bytes());
                sent += 1;
            } else {
                let (frames, version) = random_frames(&mut g, &p.name, p.msize);
                if let Some(m) = version {
                    p.msize = m.min(p.msize).max(MIN_MSIZE);
                }
                for f in frames {
                    let at = match g.below(8) {
                        0 => g.below(f.len() as u64) as usize,
                        _ => f.len(),
                    };
                    p.c.send_raw(r, &f[..at]);
                    p.c.send_raw(r, &f[at..]);
                    sent += 1;
                }
            }
            if !r.held.is_empty() && g.below(4) == 0 {
                let i = g.below(r.held.len() as u64) as usize;
                r.run(i);
            }
            if g.below(40) == 0 {
                r.advance(MS * g.below(70) as u32);
            }
            if g.below(60) == 0 {
                let p = &mut peers[g.below(4) as usize];
                p.c.reading = !p.c.reading;
                p.c.sync(r);
            }
            for p in &mut peers {
                p.check();
                if p.c.g.was_reset {
                    *p = Peer::new(r, &fs, &caps, &mut g);
                }
            }
            check_sizes(r, &caps, &mut top);
        }
        // Everything runs, every deadline passes and every reply is read: nothing is left.
        for p in &mut peers {
            p.c.reading = true;
        }
        for _ in 0..20 {
            while !r.held.is_empty() {
                r.run(0);
            }
            r.advance(60 * MS);
            for p in &mut peers {
                p.c.sync(r);
                p.check();
            }
        }
        check_sizes(r, &caps, &mut top);
        for (_, s) in r.srv.sizes() {
            let left = (s.window, s.running, s.queued, s.gate, s.slot_bytes);
            assert_eq!(left, (0, 0, 0, (0, false, 0), 0), "{s:?}");
        }
        r.shutdown();
    }
}

#[cfg(test)]
mod snapshot_tests {
    use super::*;
    use crate::memfs::{MemFs, RmOptions};
    use crate::p9test::{Enc, P9Client, P9Rig, RunMode, opts, rread};

    const O_RDONLY: u32 = 0;
    const O_RDWR: u32 = 2;
    const ESTALE: u32 = 116;

    fn mem(files: &[(&str, &str)]) -> MemFs {
        let fs = MemFs::new();
        for (path, data) in files {
            fs.write_file(path, *data).unwrap();
        }
        fs
    }

    /// A rig serving `fs`, with a client attached (its root is fid 0).
    fn served(fs: &MemFs) -> (P9Rig, ExportId, P9Client) {
        let mut rig = P9Rig::new(RunMode::Inline);
        let (id, c) = rig.mount(Arc::new(fs.clone()), opts());
        (rig, id, c)
    }

    /// `saved` restored on a new host side over the same file system, its reopen job run.
    fn restored(fs: &MemFs, saved: &ExportSave) -> (P9Rig, ExportId) {
        P9Rig::restored(RunMode::Inline, Arc::new(fs.clone()), opts(), saved)
    }

    fn rm(fs: &MemFs, path: &str) {
        let all = RmOptions {
            recursive: true,
            force: false,
        };
        fs.rm(path, all).unwrap();
    }

    #[test]
    fn a_quiet_export_with_an_open_file_round_trips() {
        let fs = mem(&[("/f.txt", "0123456789abcdefghij")]);
        let (mut rig, id, mut c) = served(&fs);
        let fid = c.open(&mut rig, "/f.txt", O_RDONLY).unwrap();
        assert_eq!(c.read(&mut rig, fid, 0, 10).unwrap(), b"0123456789");
        assert_eq!(rig.srv.export_busy(id, &rig.w.host), None, "quiet");
        let saved = rig.save(id).expect("a quiet export saves");
        assert_eq!(saved.name, "fs1");
        assert_eq!(saved.msize, 131_072);
        assert_eq!(saved.conn.remote_port, c.g.local);
        let f = saved
            .fids
            .iter()
            .find(|f| f.fid == fid)
            .expect("the open fid");
        let how = f.open.map(|o| (o.read, o.write, o.append));
        assert_eq!(how, Some((true, false, false)));
        assert!(!f.orphan && !f.gone);

        let (mut rig2, id2) = restored(&fs, &saved);
        assert!(rig2.srv.connected(id2));
        assert_eq!(
            c.read(&mut rig2, fid, 10, 10).unwrap(),
            b"abcdefghij",
            "the same fid reads on at the guest's offset"
        );
        assert!(!c.g.was_reset, "the connection was kept");
        assert_eq!(
            rig2.save(id2),
            Ok(ExportSave {
                conn: rig2.save(id2).unwrap().conn,
                ..saved
            })
        );
        let (_, name) = rig2.add(Arc::new(MemFs::new()), opts());
        assert_eq!(name, "fs2", "names go on after the restored one");
        assert!(rig2.logs.lock().unwrap().is_empty(), "{:?}", rig2.logs);
    }

    #[test]
    fn a_file_deleted_on_the_host_answers_estale_after_the_restore() {
        let fs = mem(&[("/gone.txt", "g"), ("/keep.txt", "k"), ("/orphan.txt", "o")]);
        let (mut rig, id, mut c) = served(&fs);
        let gone = c.open(&mut rig, "/gone.txt", O_RDWR).unwrap();
        let keep = c.open(&mut rig, "/keep.txt", O_RDONLY).unwrap();
        let orphan = c.open(&mut rig, "/orphan.txt", O_RDWR).unwrap();
        let over = c.open(&mut rig, "/keep.txt", O_RDONLY).unwrap();
        // Unlinked by the guest while open: its handle still reads, but a restore cannot reopen it.
        c.unlinkat(&mut rig, 0, "orphan.txt", 0).unwrap();
        assert_eq!(c.read(&mut rig, orphan, 0, 1).unwrap(), b"o");
        // Replaced by the guest's rename: the same.
        fs.write_file("/new.txt", "n").unwrap();
        c.renameat(&mut rig, 0, "new.txt", 0, "keep.txt").unwrap();
        assert_eq!(c.read(&mut rig, over, 0, 1).unwrap(), b"k");
        let saved = rig.save(id).unwrap();
        for fid in [orphan, over] {
            let f = saved.fids.iter().find(|f| f.fid == fid).unwrap();
            assert!(f.orphan && f.gone && f.open.is_none(), "{f:?}");
        }

        rm(&fs, "/gone.txt");
        let (mut rig2, _) = restored(&fs, &saved);
        assert_eq!(
            c.read(&mut rig2, gone, 0, 1),
            Err(ESTALE),
            "deleted on the host"
        );
        assert_eq!(c.write(&mut rig2, gone, 0, b"x"), Err(ESTALE));
        assert_eq!(c.getattr(&mut rig2, gone).err(), Some(ESTALE));
        assert_eq!(c.fsync(&mut rig2, gone), Err(ESTALE));
        assert_eq!(
            c.read(&mut rig2, orphan, 0, 1),
            Err(ESTALE),
            "orphaned by the guest"
        );
        assert_eq!(c.getattr(&mut rig2, orphan).err(), Some(ESTALE));
        assert_eq!(
            c.read(&mut rig2, over, 0, 1),
            Err(ESTALE),
            "replaced by the guest"
        );
        assert_eq!(
            c.clunk(&mut rig2, gone),
            Ok(()),
            "a stale fid is still clunked"
        );
        // The other fid at /keep.txt was not orphaned by the rename: it reopens the new file,
        // which has another inode now, so it is stale too, as in Node.
        assert_eq!(c.read(&mut rig2, keep, 0, 8), Err(ESTALE));
        assert!(!fs.exists("/orphan.txt"));
    }

    #[test]
    fn a_file_replaced_on_the_host_reopens_by_path() {
        let fs = mem(&[("/r.txt", "old content"), ("/n.txt", "first")]);
        let (mut rig, id, mut c) = served(&fs);
        let r = c.open(&mut rig, "/r.txt", O_RDWR).unwrap();
        let n = c.open(&mut rig, "/n.txt", O_RDONLY).unwrap();
        let saved = rig.save(id).unwrap();
        // The same file with new bytes; and another file under a name (a new inode).
        fs.write_file("/r.txt", "new content").unwrap();
        rm(&fs, "/n.txt");
        fs.write_file("/n.txt", "another file").unwrap();

        let (mut rig2, _) = restored(&fs, &saved);
        assert_eq!(c.read(&mut rig2, r, 0, 64).unwrap(), b"new content");
        assert_eq!(
            c.write(&mut rig2, r, 11, b"!"),
            Ok(1),
            "reopened for writing"
        );
        assert_eq!(fs.read_file("/r.txt").unwrap(), b"new content!");
        assert_eq!(
            c.read(&mut rig2, n, 0, 64),
            Err(ESTALE),
            "another file under the name is not the one the guest had open"
        );
    }

    #[test]
    fn an_open_directory_listing_continues() {
        let fs = mem(&[
            ("/dir/a", "1"),
            ("/dir/b", "2"),
            ("/dir/c", "3"),
            ("/dir/d", "4"),
        ]);
        let (mut rig, id, mut c) = served(&fs);
        let dir = c.open(&mut rig, "/dir", O_RDONLY).unwrap();
        let first = c.readdir(&mut rig, dir, 0, 70).unwrap();
        assert_eq!(first.len(), 2, "part of the listing");
        let saved = rig.save(id).unwrap();
        let f = saved.fids.iter().find(|f| f.fid == dir).unwrap();
        assert_eq!(
            f.dir.as_ref().map(Vec::len),
            Some(6),
            "the listing a reader has open"
        );
        // The listing the guest is reading is the one it started: a new name waits for offset 0.
        fs.write_file("/dir/e", "5").unwrap();

        let (mut rig2, _) = restored(&fs, &saved);
        let at = first.last().unwrap().offset;
        let rest = c.readdir(&mut rig2, dir, at, 8192).unwrap();
        let names: Vec<String> = first.iter().chain(&rest).map(|e| e.name.clone()).collect();
        assert_eq!(names, [".", "..", "a", "b", "c", "d"]);
        assert_eq!(c.readdir_all(&mut rig2, dir, 8192).unwrap().len(), 7);
    }

    #[test]
    fn paths_that_went_stay_stale_after_the_restore() {
        let fs = mem(&[("/sw/f", "1"), ("/was/x", "2"), ("/stay/y", "3")]);
        let (mut rig, id, mut c) = served(&fs);
        let in_sw = c.walk(&mut rig, 0, &["sw", "f"]).unwrap().1.unwrap();
        let was = c.walk(&mut rig, 0, &["was"]).unwrap().1.unwrap();
        let stay = c.walk(&mut rig, 0, &["stay"]).unwrap().1.unwrap();
        // The guest removes a directory it holds a fid on, and makes it again.
        c.unlinkat(&mut rig, was, "x", 0).unwrap();
        c.unlinkat(&mut rig, 0, "was", 0x200).unwrap();
        c.mkdir(&mut rig, 0, "was").unwrap();
        assert_eq!(c.walk(&mut rig, was, &[] as &[&str]).err(), Some(ESTALE));
        let saved = rig.save(id).unwrap();
        assert!(saved.fids.iter().any(|f| f.fid == was && f.gone));
        // While suspended, a directory on a fid's path becomes a file on the host.
        rm(&fs, "/sw");
        fs.write_file("/sw", "a file now").unwrap();

        let (mut rig2, _) = restored(&fs, &saved);
        let none: &[&str] = &[];
        assert_eq!(
            c.walk(&mut rig2, was, none).err(),
            Some(ESTALE),
            "removed by the guest"
        );
        assert_eq!(c.mkdir(&mut rig2, was, "x").err(), Some(ESTALE));
        assert_eq!(
            c.walk(&mut rig2, in_sw, none).err(),
            Some(ESTALE),
            "no directory on its path"
        );
        assert_eq!(c.walk(&mut rig2, stay, &["y"]).unwrap().0.len(), 1);
    }

    #[test]
    fn requests_wait_for_the_reopen_and_a_late_one_leaves_its_fids_stale() {
        // A session saved with an open file and a directory fid; the guest as it was then.
        let saved_session = || {
            let fs = mem(&[("/f", "abc"), ("/d/g", "x")]);
            let (mut rig, id, mut c) = served(&fs);
            let f = c.open(&mut rig, "/f", O_RDONLY).unwrap();
            let d = c.walk(&mut rig, 0, &["d"]).unwrap().1.unwrap();
            let saved = rig.save(id).unwrap();
            let (rig2, id2) = P9Rig::restored(RunMode::Held, Arc::new(fs), opts(), &saved);
            (rig2, id2, c, f, d)
        };

        // A reopen that comes back: the request sent meanwhile waits for it.
        let (mut rig, id, mut c, f, _) = saved_session();
        assert_eq!(rig.held.len(), 1, "one reopen job");
        assert_eq!(
            rig.srv.export_busy(id, &rig.w.host).as_deref(),
            Some("a request in flight")
        );
        c.send(&mut rig, T_READ, Enc::new().u32(f).u64(1).u32(8), 7);
        assert!(
            c.replies(&mut rig).is_empty(),
            "nothing is read before the reopen"
        );
        rig.run(0);
        rig.run(0);
        let got = c.replies(&mut rig);
        assert_eq!(got.len(), 1);
        assert_eq!(rread(got[0].1.as_ref().unwrap()), b"bc");

        // One that does not answer within the request timeout: its fids lose their paths and
        // files, and its late result lets its file go.
        let (mut rig, _, mut c, f, d) = saved_session();
        c.send(&mut rig, T_READ, Enc::new().u32(f).u64(0).u32(8), 8);
        rig.advance(Duration::from_secs(29));
        assert!(c.replies(&mut rig).is_empty());
        rig.advance(Duration::from_secs(1));
        assert_eq!(c.replies(&mut rig)[0].1, Err(ESTALE));
        assert_eq!(c.walk(&mut rig, d, &["g"]).err(), Some(ESTALE));
        let before = rig.released.len();
        rig.run(0);
        let freed: usize = rig.released[before..].iter().map(|r| r.files.len()).sum();
        assert_eq!(freed, 1, "the late reopen's file went to the Closer");
        assert_eq!(c.read(&mut rig, f, 0, 8), Err(ESTALE));
    }

    #[test]
    fn a_busy_export_refuses_with_nodes_texts() {
        let fs = mem(&[("/f", "x")]);
        let mut rig = P9Rig::new(RunMode::Held);
        let (id, _) = rig.add(Arc::new(fs.clone()), opts());
        assert_eq!(
            rig.srv.export_busy(id, &rig.w.host).as_deref(),
            Some("not attached")
        );
        assert_eq!(rig.save(id), Err("not attached".to_string()));
        let mut c = rig.client();
        let name = "fs1";
        let attach = Enc::new().u32(0).u32(NOFID).str("root").str(name).u32(0);
        c.send(&mut rig, T_ATTACH, attach, 1);
        let busy = |rig: &P9Rig| rig.srv.export_busy(id, &rig.w.host);
        assert_eq!(busy(&rig).as_deref(), Some("a request in flight"));
        rig.run(0);
        assert_eq!(c.replies(&mut rig).len(), 1);
        assert_eq!(busy(&rig), None);
        // A reply that waits for the guest's credit is data on the way.
        c.reading = false;
        c.g.buf_alloc = 0;
        c.send(&mut rig, T_STATFS, Enc::new().u32(0), 2);
        rig.run(0);
        assert_eq!(
            busy(&rig).as_deref(),
            Some("its connection: data on the way")
        );
        c.end(&mut rig);
        assert_eq!(busy(&rig).as_deref(), Some("not attached"));
    }
}
