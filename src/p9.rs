// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The 9P2000.L server of js/core/9p.ts: its wire codec (Node's framing and qid numbers) and
//! `P9Server`, whose session state stays on the channel thread while backend calls run as jobs on
//! a mount's workers (design 5.7, M12, M13).

use std::any::Any;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::{Duration, Instant, SystemTime};

use crate::disk::Log;
use crate::fs::{Errno, FileKind, Fs, FsAttr, FsDirEntry, FsError, FsFile, FsOpenFlags, FsSetAttr};
use crate::vsockhost::{ConnId, ConnState, Event, Got, VsockCode, VsockError, VsockHost};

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
pub(crate) const NOFID: u32 = 0xffff_ffff;
pub(crate) const R_LERROR: u8 = 7;
const QT_DIR: u8 = 0x80;
const QT_SYMLINK: u8 = 0x02;

pub(crate) const T_STATFS: u8 = 8;
pub(crate) const R_STATFS: u8 = 9;
pub(crate) const T_LOPEN: u8 = 12;
pub(crate) const R_LOPEN: u8 = 13;
pub(crate) const T_LCREATE: u8 = 14;
pub(crate) const R_LCREATE: u8 = 15;
pub(crate) const T_SYMLINK: u8 = 16;
pub(crate) const R_SYMLINK: u8 = 17;
pub(crate) const T_MKNOD: u8 = 18;
pub(crate) const R_MKNOD: u8 = 19;
pub(crate) const T_RENAME: u8 = 20;
pub(crate) const R_RENAME: u8 = 21;
pub(crate) const T_READLINK: u8 = 22;
pub(crate) const R_READLINK: u8 = 23;
pub(crate) const T_GETATTR: u8 = 24;
pub(crate) const R_GETATTR: u8 = 25;
pub(crate) const T_SETATTR: u8 = 26;
pub(crate) const R_SETATTR: u8 = 27;
pub(crate) const T_XATTRWALK: u8 = 30;
pub(crate) const R_XATTRWALK: u8 = 31;
pub(crate) const T_XATTRCREATE: u8 = 32;
pub(crate) const R_XATTRCREATE: u8 = 33;
pub(crate) const T_READDIR: u8 = 40;
pub(crate) const R_READDIR: u8 = 41;
pub(crate) const T_FSYNC: u8 = 50;
pub(crate) const R_FSYNC: u8 = 51;
pub(crate) const T_LOCK: u8 = 52;
pub(crate) const R_LOCK: u8 = 53;
pub(crate) const T_GETLOCK: u8 = 54;
pub(crate) const R_GETLOCK: u8 = 55;
pub(crate) const T_LINK: u8 = 70;
pub(crate) const R_LINK: u8 = 71;
pub(crate) const T_MKDIR: u8 = 72;
pub(crate) const R_MKDIR: u8 = 73;
pub(crate) const T_RENAMEAT: u8 = 74;
pub(crate) const R_RENAMEAT: u8 = 75;
pub(crate) const T_UNLINKAT: u8 = 76;
pub(crate) const R_UNLINKAT: u8 = 77;
pub(crate) const T_VERSION: u8 = 100;
pub(crate) const R_VERSION: u8 = 101;
pub(crate) const T_AUTH: u8 = 102;
pub(crate) const R_AUTH: u8 = 103;
pub(crate) const T_ATTACH: u8 = 104;
pub(crate) const R_ATTACH: u8 = 105;
pub(crate) const T_FLUSH: u8 = 108;
pub(crate) const R_FLUSH: u8 = 109;
pub(crate) const T_WALK: u8 = 110;
pub(crate) const R_WALK: u8 = 111;
pub(crate) const T_READ: u8 = 116;
pub(crate) const R_READ: u8 = 117;
pub(crate) const T_WRITE: u8 = 118;
pub(crate) const R_WRITE: u8 = 119;
pub(crate) const T_CLUNK: u8 = 120;
pub(crate) const R_CLUNK: u8 = 121;
pub(crate) const T_REMOVE: u8 = 122;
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
pub(crate) fn inode(path: &str, ino: Option<u64>, dev: Option<u64>) -> u64 {
    match (ino, dev) {
        (Some(i), Some(d)) if d != 0 => (d << 40) ^ i,
        (Some(i), _) => i,
        (None, _) => {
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
    },
    Lopen {
        fid: u32,
        stamp: u64,
        path: String,
        flags: u32,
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
    /// Tremove: the fid's file goes first, then its path.
    Remove {
        file: Option<Arc<dyn FsFile>>,
        path: String,
        dir: bool,
    },
    Rename {
        from: String,
        to: String,
    },
    Readlink {
        path: String,
    },
    Getattr {
        path: String,
        file: Option<Arc<dyn FsFile>>,
    },
    Setattr {
        path: String,
        file: Option<Arc<dyn FsFile>>,
        set: SetFields,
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
    #[cfg(test)]
    Call(Box<dyn FnOnce() + Send>),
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
    },
    Walk {
        newfid: u32,
        path: String,
        kind: FileKind,
        qids: Vec<Qid>,
        whole: bool,
    },
    Open {
        fid: u32,
        stamp: u64,
        kind: FileKind,
        file: Option<Arc<dyn FsFile>>,
        qid: Qid,
    },
    Create {
        fid: u32,
        stamp: u64,
        path: String,
        file: Arc<dyn FsFile>,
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
    },
    Listed {
        fid: u32,
        stamp: u64,
        path: String,
        list: Vec<FsDirEntry>,
        offset: u64,
        count: u32,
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
                }
            }
            Work::Walk {
                newfid,
                mut path,
                mut kind,
                names,
                n,
            } => {
                let mut qids = Vec::new();
                for (i, name) in names.into_iter().enumerate() {
                    let step = name.and_then(|name| {
                        if kind != FileKind::Dir {
                            return Err(FsError::of(Errno::Enotdir));
                        }
                        let next = if name == ".." {
                            parent(&path).to_string()
                        } else {
                            check_name(&name)?;
                            join(&path, &name)
                        };
                        let a = fs.getattr(&next)?;
                        Ok((next, a))
                    });
                    match step {
                        Ok((next, a)) => {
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
                }
            }
            Work::Lopen {
                fid,
                stamp,
                path,
                flags,
            } => {
                let mut a = fs.getattr(&path)?;
                let mut file = None;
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
                }
                Outcome::Open {
                    fid,
                    stamp,
                    kind: a.kind,
                    file,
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
                let file = match fs.create(&path, mode & 0o7777) {
                    Ok(f) => Arc::from(f),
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
                        writable(fs.open(&path, how)?, true, &path)?
                    }
                    Err(e) => return Err(e),
                };
                let a = attr_of(&*file, fs, &path)?;
                Outcome::Create {
                    fid,
                    stamp,
                    qid: qid_of(&path, &a),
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
            Work::Remove { file, path, dir } => {
                drop(file);
                if path == "/" {
                    return Err(FsError::of(Errno::Ebusy));
                }
                let was = fs.getattr(&path)?;
                fs.remove(&path, dir)?;
                Outcome::Removed { path, was }
            }
            Work::Rename { from, to } => {
                let was = fs.getattr(&from)?;
                let over = fs.getattr(&to).ok();
                fs.rename(&from, &to)?;
                Outcome::Renamed {
                    from,
                    to,
                    was,
                    over,
                }
            }
            Work::Readlink { path } => {
                let mut w = Writer::new();
                w.str(&fs.readlink(&path)?);
                Outcome::Body(w)
            }
            Work::Getattr { path, file } => {
                let a = match file.filter(|f| f.caps().getattr) {
                    Some(f) => f.getattr()?,
                    None => fs.getattr(&path)?,
                };
                Outcome::Body(getattr_body(&path, &a))
            }
            Work::Setattr { path, file, set } => {
                let attr = set.attr()?;
                match file.filter(|f| f.caps().setattr) {
                    Some(f) => f.setattr(&attr)?,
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
            #[cfg(test)]
            Work::Call(f) => {
                f();
                Outcome::Body(Writer::new())
            }
        })
    }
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
        _ => return kind.to_string(),
    };
    name.to_string()
}

/// A panic's message.
pub(crate) fn panic_text(p: &(dyn Any + Send)) -> String {
    if let Some(s) = p.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = p.downcast_ref::<String>() {
        s.clone()
    } else {
        "a panic".to_string()
    }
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
    /// The listing a readdir at offset 0 took, with "." and "..".
    dir: Option<Vec<FsDirEntry>>,
}

/// A request handed out to a worker.
struct Running {
    /// Flushed: its result is dropped.
    dead: bool,
    /// It holds a window slot (until its reply is in vsock, or it is flushed).
    slot: bool,
}

struct Reply {
    bytes: Vec<u8>,
    slot: bool,
}

/// One guest connection to port 564 and, once it attached, its session.
struct Conn {
    asm: Assembler,
    msize: u32,
    export: Option<ExportId>,
    fids: HashMap<u32, Fid>,
    /// Parsed requests waiting for a window slot.
    queue: VecDeque<(u16, Vec<u8>)>,
    /// Requests holding a slot.
    window: usize,
    running: HashMap<u64, Running>,
    by_tag: HashMap<u16, u64>,
    /// Replies not yet wholly in vsock, and how much of the first went.
    out: VecDeque<Reply>,
    out_at: usize,
    /// A write failed: later replies are dropped.
    broken: bool,
    ended: bool,
}

impl Conn {
    fn new() -> Conn {
        Conn {
            asm: Assembler::new(MSIZE),
            msize: MSIZE,
            export: None,
            fids: HashMap::new(),
            queue: VecDeque::new(),
            window: 0,
            running: HashMap::new(),
            by_tag: HashMap::new(),
            out: VecDeque::new(),
            out_at: 0,
            broken: false,
            ended: false,
        }
    }

    fn fid(&self, n: u32) -> Result<&Fid, FsError> {
        self.fids
            .get(&n)
            .ok_or_else(|| FsError::new(Errno::Ebadf, format!("unknown fid {n}")))
    }

    fn take_fid(&mut self, n: u32) -> Result<Fid, FsError> {
        self.fids
            .remove(&n)
            .ok_or_else(|| FsError::new(Errno::Ebadf, format!("unknown fid {n}")))
    }

    /// A fid that must be a directory (names are made below it).
    fn dir(&self, n: u32) -> Result<&Fid, FsError> {
        let f = self.fid(n)?;
        if f.kind != FileKind::Dir {
            return Err(FsError::of(Errno::Enotdir));
        }
        Ok(f)
    }

    /// Tflush of a running request: its slot is free and its result will be dropped.
    fn flush(&mut self, tag: u16) {
        let Some(r) = self
            .by_tag
            .remove(&tag)
            .and_then(|seq| self.running.get_mut(&seq))
        else {
            return;
        };
        r.dead = true;
        if std::mem::take(&mut r.slot) {
            self.window = self.window.saturating_sub(1);
        }
    }

    /// Every fid's open file, the fids gone.
    fn drop_fids(&mut self) -> Vec<Arc<dyn FsFile>> {
        self.fids.drain().filter_map(|(_, f)| f.file).collect()
    }
}

/// What a request needs: a reply now, or a job.
enum Plan {
    Now(Writer),
    Work(Work),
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
        if !run.dead {
            self.send(cid, reply, run.slot);
        }
        self.drive(cid, host, now);
    }

    /// Runs the timers due at `now`; no request has a deadline yet.
    pub(crate) fn on_timer(&mut self, _host: &mut VsockHost, now: Instant) {
        self.now = Some(now);
    }

    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        None
    }

    pub(crate) fn take_jobs(&mut self) -> Vec<(ExportId, Job)> {
        std::mem::take(&mut self.jobs)
    }

    pub(crate) fn take_notes(&mut self) -> Vec<Note> {
        std::mem::take(&mut self.notes)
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
            moved |= self.start_queued(cid);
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

    /// Plans waiting requests while the window has room.
    fn start_queued(&mut self, cid: ConnId) -> bool {
        let mut moved = false;
        while let Some(c) = self.conns.get_mut(&cid) {
            if c.ended || c.export.is_none() || c.window >= WINDOW || c.running.len() >= MAX_JOBS {
                break;
            }
            let Some((tag, frame)) = c.queue.pop_front() else {
                break;
            };
            c.window += 1;
            moved = true;
            self.start(cid, tag, &frame);
        }
        moved
    }

    /// Plan: one request that holds a slot, answered now or handed out as a job.
    fn start(&mut self, cid: ConnId, tag: u16, frame: &[u8]) {
        let Some(c) = self.conns.get_mut(&cid) else {
            return;
        };
        let Some(e) = c.export.and_then(|id| self.exports.get(&id)) else {
            c.window = c.window.saturating_sub(1);
            return;
        };
        let kind = frame[4];
        let planned = plan(c, e, &mut self.notes, kind, &frame[HDR..]);
        let reply = match planned {
            Ok(Plan::Now(w)) => w.finish(kind.wrapping_add(1), tag),
            Ok(Plan::Work(work)) => {
                self.last_seq += 1;
                let seq = self.last_seq;
                c.running.insert(
                    seq,
                    Running {
                        dead: false,
                        slot: true,
                    },
                );
                c.by_tag.insert(tag, seq);
                let id = c.export.unwrap_or(ExportId(0));
                let job = Job {
                    export: id,
                    name: e.name.clone(),
                    conn: cid,
                    tag,
                    seq,
                    kind,
                    fs: e.fs.clone(),
                    work,
                };
                self.jobs.push((id, job));
                return;
            }
            Err(err) => {
                if err.reported() {
                    (self.log)(&format!("[9p] {}: {}: {err}", e.name, msg_name(kind)));
                }
                error_reply(tag, err.errno.linux())
            }
        };
        self.send(cid, reply, true);
    }

    /// Bytes from vsock into frames while the session takes them.
    fn read_in(&mut self, cid: ConnId, host: &mut VsockHost, now: Instant) -> bool {
        let mut moved = false;
        loop {
            let Some(c) = self.conns.get_mut(&cid) else {
                return moved;
            };
            if c.ended || c.queue.len() >= QUEUE || c.out.len() >= MAX_REPLIES {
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
            if let Some(old) = frame.get(HDR..HDR + 2) {
                let old = u16::from_le_bytes([old[0], old[1]]);
                match c.queue.iter().position(|(t, _)| *t == old) {
                    Some(i) => drop(c.queue.remove(i)),
                    None => c.flush(old),
                }
            }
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
        let mut gone = Vec::new();
        let mut w = Writer::new();
        match o {
            Outcome::Body(body) => w = body,
            Outcome::Attach { fid, qid } => {
                if live {
                    self.last_stamp += 1;
                    let root = Fid::new(self.last_stamp, "/".to_string(), FileKind::Dir);
                    gone.extend(c.fids.insert(fid, root).and_then(|f| f.file));
                }
                w.qid(&qid);
            }
            Outcome::Walk {
                newfid,
                path,
                kind,
                qids,
                whole,
            } => {
                if live && whole {
                    // A fid replaced here (newfid in use, or walked in place) lets its file go.
                    self.last_stamp += 1;
                    let f = Fid::new(self.last_stamp, path, kind);
                    gone.extend(c.fids.insert(newfid, f).and_then(|f| f.file));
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
                qid,
            } => {
                match c.fids.get_mut(&fid).filter(|f| live && f.stamp == stamp) {
                    Some(f) => {
                        if let Some(file) = file {
                            gone.extend(f.file.replace(file));
                        }
                        f.kind = kind;
                        f.dir = None;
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
                qid,
            } => {
                match c.fids.get_mut(&fid).filter(|f| live && f.stamp == stamp) {
                    Some(f) => {
                        gone.extend(f.file.replace(file));
                        f.path = path;
                        f.kind = FileKind::File;
                    }
                    None => gone.push(file),
                }
                w.qid(&qid).u32(0);
            }
            Outcome::Removed { .. } => {}
            Outcome::Renamed { from, to, .. } => {
                // The backend renamed it: fids follow, even when the request was flushed.
                for f in c.fids.values_mut() {
                    if under(&f.path, &from) {
                        f.path = format!("{to}{}", &f.path[from.len()..]);
                    }
                }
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
                if let Some(f) = c.fids.get_mut(&fid).filter(|f| f.stamp == stamp) {
                    f.dir = Some(all);
                }
            }
        }
        self.release(gone);
        w.finish(reply, tag)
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
        c.queue.clear();
        c.out.clear();
        c.out_at = 0;
        c.window = 0;
        c.by_tag.clear();
        for r in c.running.values_mut() {
            r.dead = true;
            r.slot = false;
        }
        let files = c.drop_fids();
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
    fn new(stamp: u64, path: String, kind: FileKind) -> Fid {
        Fid {
            stamp,
            path,
            kind,
            file: None,
            dir: None,
        }
    }
}

/// The files a result holds (an open or create whose fid is gone).
fn outcome_files(o: Result<Outcome, FsError>) -> Vec<Arc<dyn FsFile>> {
    match o {
        Ok(Outcome::Open { file: Some(f), .. } | Outcome::Create { file: f, .. }) => vec![f],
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
            Work::Attach { fid }
        }
        T_WALK => {
            let fid = r.u32()?;
            let newfid = r.u32()?;
            let n = r.u16()?;
            let f = c.fid(fid)?;
            let mut names = Vec::new();
            for _ in 0..n {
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
            }
        }
        T_CLUNK => match c.take_fid(r.u32()?)?.file {
            Some(file) => Work::Clunk { file },
            None => return empty(),
        },
        T_REMOVE => {
            let f = c.take_fid(r.u32()?)?;
            Work::Remove {
                dir: f.kind == FileKind::Dir,
                file: f.file,
                path: f.path,
            }
        }
        T_STATFS => {
            c.fid(r.u32()?)?;
            Work::Statfs
        }
        T_LOPEN => {
            let fid = r.u32()?;
            let f = c.fid(fid)?;
            Work::Lopen {
                fid,
                stamp: f.stamp,
                path: f.path.clone(),
                flags: r.u32()?,
            }
        }
        T_LCREATE => {
            let fid = r.u32()?;
            let d = c.dir(fid)?;
            let name = name(&mut r)?;
            let flags = r.u32()?;
            let mode = r.u32()?;
            check_name(&name)?;
            Work::Lcreate {
                fid,
                stamp: d.stamp,
                path: join(&d.path, &name),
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
            let (from, to) = if kind == T_RENAMEAT {
                let od = c.dir(r.u32()?)?.path.clone();
                let on = name(&mut r)?;
                let nd = c.dir(r.u32()?)?;
                let nn = name(&mut r)?;
                check_name(&on)?;
                check_name(&nn)?;
                (join(&od, &on), join(&nd.path, &nn))
            } else {
                let f = c.fid(r.u32()?)?.path.clone();
                let d = c.dir(r.u32()?)?;
                let name = name(&mut r)?;
                check_name(&name)?;
                (f, join(&d.path, &name))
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
            Work::Rename { from, to }
        }
        T_READLINK => Work::Readlink {
            path: c.fid(r.u32()?)?.path.clone(),
        },
        T_GETATTR => {
            let f = c.fid(r.u32()?)?;
            Work::Getattr {
                path: f.path.clone(),
                file: f.file.clone(),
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
            // No attribute named: nothing to do.
            if set.valid & 0x3f == 0 {
                return empty();
            }
            Work::Setattr {
                path: f.path.clone(),
                file: f.file.clone(),
                set,
            }
        }
        T_READDIR => {
            let fid = r.u32()?;
            let offset = r.u64()?;
            let count = r.u32()?;
            let f = c.fid(fid)?;
            if f.kind != FileKind::Dir {
                return Err(FsError::of(Errno::Enotdir));
            }
            match &f.dir {
                Some(list) if offset != 0 => {
                    return Ok(Plan::Now(readdir_body(
                        &f.path, list, offset, count, c.msize,
                    )));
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
            let Some(file) = &f.file else {
                return Err(not_open(f));
            };
            Work::Write {
                file: file.clone(),
                dir: f.kind == FileKind::Dir,
                offset,
                data,
            }
        }
        T_FSYNC => match &c.fid(r.u32()?)?.file {
            // A directory, or a fid not open: nothing to do on this side.
            None => return empty(),
            Some(file) => Work::Fsync { file: file.clone() },
        },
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
    use crate::fs::{Fs, FsDirEntry, FsError, FsFile, FsOpenFlags, FsStatFs};
    use crate::memfs::{ChangeKind, MemChange, MemFs};
    use crate::p9test::{Enc, P9Rig, RunMode, opts, rread};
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

    /// A file with only `read` (Node's `filesOnly` files); its drop counts as Node's `close`.
    struct TestFile {
        read: ReadFn,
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
                drops: None,
            }
        }

        fn counting(mut self, n: &Arc<AtomicUsize>) -> TestFile {
            self.drops = Some(n.clone());
            self
        }
    }

    impl FsFile for TestFile {
        fn read(&self, offset: u64, len: u32) -> Result<Vec<u8>, FsError> {
            (self.read)(offset, len)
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
}
