// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The 9P2000.L wire codec (Node's framing and qid numbers, js/core/9p.ts).

use crate::fs::{Errno, FileKind, FsAttr};
use std::collections::VecDeque;
use std::time::SystemTime;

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
