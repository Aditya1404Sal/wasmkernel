// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The kwblk request layer: `wasm_driver_block_info`, `_submit` and `_reap` over the disks.

use std::collections::HashMap;
use std::fmt::Display;
use std::sync::Arc;

use crate::disk::{Completions, Disk, F_DISCARD, F_RO, F_WRITE_ZEROES, ReadDone, SECTOR, Ticket};
use crate::mem::{Fault, GuestMem};
use crate::snapshot::DiskState;

pub const MAX_DISKS: usize = 16;
/// The bit of `wasm_host_irqs` that says a pending request can be reaped.
pub(crate) const IRQ_BLOCK: u32 = 1 << 3;

const OP_READ: u32 = 0;
const OP_WRITE: u32 = 1;
const OP_FLUSH: u32 = 2;
const OP_DISCARD: u32 = 3;
const OP_WRITE_ZEROES: u32 = 4;
const MAX_SEGS: u32 = 128;

// Linux errnos, as the kernel's errno_to_blk_status reads them.
const EIO: i32 = 5;
const EFAULT: i32 = 14;
const ENODEV: i32 = 19;
const EROFS: i32 = 30;
const EOPNOTSUPP: i32 = 95;

// struct kwblk_req: the status the host writes for a pending request, then the segments.
const REQ_STATUS: u64 = 28;
const REQ_SEGS: u64 = 32;

#[derive(Clone, Copy)]
#[repr(u32)]
enum Op {
    Read = OP_READ,
    Write = OP_WRITE,
    Flush = OP_FLUSH,
    Discard = OP_DISCARD,
    WriteZeroes = OP_WRITE_ZEROES,
}

/// A request that passed the checks; a read that answered `Later` waits as one.
struct Req {
    ptr: u64,
    dev: usize,
    op: Op,
    off: u64,
    bytes: u64,
    /// `(addr, len)` in guest memory, each inside it.
    segs: Vec<(u64, u64)>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct BlockStats {
    pub reads: u64,
    pub writes: u64,
    pub flushes: u64,
    pub discards: u64,
    pub asyncs: u64,
    pub bytes_read: u64,
    pub bytes_written: u64,
}

pub(crate) struct BlockHost {
    disks: Vec<Box<dyn Disk>>,
    done: Arc<Completions>,
    pending: HashMap<Ticket, Req>,
    next_ticket: u64,
    stats: BlockStats,
    /// A disk's first error is logged, later ones are not.
    logged: [bool; MAX_DISKS],
}

impl BlockHost {
    pub(crate) fn new(
        disks: Vec<Box<dyn Disk>>,
        done: Arc<Completions>,
    ) -> Result<BlockHost, String> {
        if disks.len() > MAX_DISKS {
            return Err(format!(
                "{} disks: the kernel takes at most {MAX_DISKS}",
                disks.len()
            ));
        }
        let persistent = (0..disks.len()).filter(|&i| disks[i].persistent());
        done.control().set_persistent(persistent.collect());
        Ok(BlockHost {
            disks,
            done,
            pending: HashMap::new(),
            next_ticket: 0,
            stats: BlockStats::default(),
            logged: [false; MAX_DISKS],
        })
    }

    /// Writes `struct kwblk_info` at `at`.
    pub(crate) fn info(&self, m: &mut GuestMem, dev: u32, at: u64) -> i32 {
        let Some(d) = self.disks.get(dev as usize) else {
            return -ENODEV;
        };
        let Ok(out) = m.get_mut(at, 16) else {
            return -EFAULT;
        };
        out[..8].copy_from_slice(&d.size().to_le_bytes());
        out[8..12].copy_from_slice(&d.flags().to_le_bytes());
        out[12..].copy_from_slice(&(SECTOR as u32).to_le_bytes());
        0
    }

    /// The status of a request done now (<= 0), or 1 when it waits for `reap`.
    pub(crate) fn submit(&mut self, m: &mut GuestMem, ptr: u64, log: &dyn Fn(&str)) -> i32 {
        let r = match self.check(m, ptr) {
            Ok(r) => r,
            Err(status) => return status,
        };
        let d = &mut self.disks[r.dev];
        let res = match r.op {
            Op::Read => {
                self.stats.reads += 1;
                self.stats.bytes_read += r.bytes;
                let t = Ticket(self.next_ticket);
                self.next_ticket += 1;
                let mut buf = vec![0; r.bytes as usize];
                match d.read(r.off, &mut buf, t, &self.done) {
                    Ok(ReadDone::Now) => Ok(moved(scatter(m, &r.segs, &buf))),
                    Ok(ReadDone::Later) => {
                        self.stats.asyncs += 1;
                        self.pending.insert(t, r);
                        return 1;
                    }
                    Err(e) => Err(e),
                }
            }
            Op::Write => {
                self.stats.writes += 1;
                self.stats.bytes_written += r.bytes;
                match gather(m, &r.segs, r.bytes) {
                    Ok(buf) => d.write(r.off, &buf).map(|()| 0),
                    Err(Fault) => Ok(-EIO),
                }
            }
            Op::Flush => {
                self.stats.flushes += 1;
                self.done.control().flush_issued(r.dev);
                d.flush().map(|()| {
                    self.done.control().flushed(r.dev);
                    0
                })
            }
            Op::Discard => {
                self.stats.discards += 1;
                if d.flags() & F_DISCARD == 0 {
                    return -EOPNOTSUPP;
                }
                d.discard(r.off, r.bytes).map(|()| 0)
            }
            Op::WriteZeroes => {
                if d.flags() & F_WRITE_ZEROES == 0 {
                    return -EOPNOTSUPP;
                }
                d.write_zeroes(r.off, r.bytes).map(|()| 0)
            }
        };
        res.unwrap_or_else(|e| self.failed(&r, &e, log))
    }

    /// The pointer of the next pending request that is done, its status at @28; 0 when none is.
    pub(crate) fn reap(&mut self, m: &mut GuestMem, log: &dyn Fn(&str)) -> u64 {
        while let Some((t, answer)) = self.done.take() {
            // A ticket answered twice has no request any more.
            let Some(r) = self.pending.remove(&t) else {
                continue;
            };
            let status = match answer {
                Err(why) => self.failed(&r, &why, log),
                Ok(()) => {
                    let mut buf = vec![0; r.bytes as usize];
                    match self.disks[r.dev].read(r.off, &mut buf, t, &self.done) {
                        Ok(ReadDone::Now) => moved(scatter(m, &r.segs, &buf)),
                        Ok(ReadDone::Later) => {
                            self.pending.insert(t, r);
                            continue;
                        }
                        Err(e) => self.failed(&r, &e, log),
                    }
                }
            };
            // The header was in memory at submit, and the memory never shrinks.
            let _ = m.write_u32(r.ptr + REQ_STATUS, status as u32);
            return r.ptr;
        }
        0
    }

    /// What a snapshot records about each disk, in order.
    pub(crate) fn states(&self) -> Vec<Result<DiskState, String>> {
        self.disks.iter().map(|d| d.snapshot_state()).collect()
    }

    /// Seals every disk in order; Err names the disk: "disk wdX: why".
    pub(crate) fn seal(&mut self) -> Result<Vec<DiskState>, String> {
        let mut sealed = Vec::with_capacity(self.disks.len());
        for (i, d) in self.disks.iter_mut().enumerate() {
            let state = d
                .snapshot_seal()
                .map_err(|why| format!("disk wd{}: {why}", char::from(b'a' + i as u8)))?;
            sealed.push(state);
        }
        Ok(sealed)
    }

    /// A request in flight, or done and not reaped.
    pub(crate) fn busy(&self) -> bool {
        !self.pending.is_empty() || self.done.any()
    }

    /// A pending request can be reaped.
    pub(crate) fn ready(&self) -> bool {
        !self.pending.is_empty() && self.done.any()
    }

    pub(crate) fn stats(&self) -> &BlockStats {
        &self.stats
    }

    /// No disks.
    pub(crate) fn is_empty(&self) -> bool {
        self.disks.is_empty()
    }

    /// Node's checks, in its order, then whole sectors (every offset and length a disk sees).
    fn check(&self, m: &GuestMem, ptr: u64) -> Result<Req, i32> {
        let eio = |Fault| -EIO;
        m.get(ptr, REQ_SEGS).map_err(eio)?;
        let dev = m.read_u32(ptr).map_err(eio)?;
        let op = m.read_u32(ptr + 4).map_err(eio)?;
        let sector = m.read_u64(ptr + 8).map_err(eio)?;
        let bytes = m.read_u64(ptr + 16).map_err(eio)?;
        let nr_segs = m.read_u32(ptr + 24).map_err(eio)?;
        let d = self.disks.get(dev as usize).ok_or(-ENODEV)?;
        let end = sector
            .checked_mul(SECTOR)
            .and_then(|o| o.checked_add(bytes));
        if op != OP_FLUSH && end.is_none_or(|e| e > d.size()) {
            return Err(-EIO);
        }
        if op == OP_WRITE && d.flags() & F_RO != 0 {
            return Err(-EROFS);
        }
        let op = match op {
            OP_READ => Op::Read,
            OP_WRITE => Op::Write,
            OP_FLUSH => Op::Flush,
            OP_DISCARD => Op::Discard,
            OP_WRITE_ZEROES => Op::WriteZeroes,
            _ => return Err(-EOPNOTSUPP),
        };
        let mut segs = Vec::new();
        if matches!(op, Op::Read | Op::Write) {
            if nr_segs > MAX_SEGS {
                return Err(-EIO);
            }
            let mut total = 0u64;
            for i in 0..u64::from(nr_segs) {
                let at = ptr + REQ_SEGS + 16 * i;
                let addr = m.read_u64(at).map_err(eio)?;
                let len = m.read_u64(at + 8).map_err(eio)?;
                m.get(addr, len).map_err(eio)?;
                total = total.checked_add(len).ok_or(-EIO)?;
                segs.push((addr, len));
            }
            // Segments may overlap: the host buffer stays within the memory's size.
            if total != bytes || bytes > m.len() {
                return Err(-EIO);
            }
        }
        if bytes % SECTOR != 0 {
            return Err(-EIO);
        }
        Ok(Req {
            ptr,
            dev: dev as usize,
            op,
            // Only a FLUSH gets here with an offset past u64, and it uses none.
            off: sector.wrapping_mul(SECTOR),
            bytes,
            segs,
        })
    }

    /// A disk error: -EIO, and the disk's first one is logged.
    fn failed(&mut self, r: &Req, why: &dyn Display, log: &dyn Fn(&str)) -> i32 {
        if !std::mem::replace(&mut self.logged[r.dev], true) {
            let name = char::from(b'a' + r.dev as u8);
            let (op, off, bytes) = (r.op as u32, r.off, r.bytes);
            log(&format!(
                "[host] block: wd{name} op {op} @{off}+{bytes}: {why}"
            ));
        }
        -EIO
    }
}

fn gather(m: &GuestMem, segs: &[(u64, u64)], bytes: u64) -> Result<Vec<u8>, Fault> {
    let mut buf = Vec::with_capacity(bytes as usize);
    for &(addr, len) in segs {
        buf.extend_from_slice(m.get(addr, len)?);
    }
    Ok(buf)
}

/// One segment at a time: segments may overlap in guest memory.
fn scatter(m: &mut GuestMem, segs: &[(u64, u64)], buf: &[u8]) -> Result<(), Fault> {
    let mut rest = buf;
    for &(addr, len) in segs {
        let (now, later) = rest.split_at_checked(len as usize).ok_or(Fault)?;
        m.get_mut(addr, len)?.copy_from_slice(now);
        rest = later;
    }
    Ok(())
}

/// The status of data that moved, or did not because a segment left the memory.
fn moved(r: Result<(), Fault>) -> i32 {
    r.map_or(-EIO, |()| 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::console::{Control, SyncEnd, Wake};
    use crate::disk::F_FLUSH;
    use std::cell::RefCell;
    use std::io;
    use std::sync::Mutex;
    use std::time::Duration;

    /// What `req` puts at @28: a done-now request leaves it.
    const UNSET: u32 = 0x5a5a_5a5a;

    /// A disk in memory; `later` is how often each read answers `Later` before it is done.
    #[derive(Default)]
    struct Mem {
        bytes: Vec<u8>,
        flags: u32,
        later: usize,
        /// Every request fails; a read after its `Later` answers.
        fail: bool,
        persistent: bool,
        /// Refuses snapshots, as a disk that has no support does.
        nosnap: bool,
        /// The ticket of every read, in order.
        asked: Arc<Mutex<Vec<Ticket>>>,
    }

    impl Mem {
        fn new(size: usize, flags: u32) -> Mem {
            Mem {
                bytes: (0..size).map(|i| (i * 7 + (i >> 9)) as u8).collect(),
                flags,
                ..Mem::default()
            }
        }
    }

    impl Disk for Mem {
        fn size(&self) -> u64 {
            self.bytes.len() as u64
        }
        fn flags(&self) -> u32 {
            self.flags
        }
        fn persistent(&self) -> bool {
            self.persistent
        }
        fn read(
            &mut self,
            off: u64,
            buf: &mut [u8],
            t: Ticket,
            _done: &Arc<Completions>,
        ) -> io::Result<ReadDone> {
            let mut asked = self.asked.lock().unwrap();
            let before = asked.iter().filter(|&&a| a == t).count();
            asked.push(t);
            if before < self.later {
                return Ok(ReadDone::Later);
            }
            self.result()?;
            let off = off as usize;
            buf.copy_from_slice(&self.bytes[off..off + buf.len()]);
            Ok(ReadDone::Now)
        }
        fn write(&mut self, off: u64, data: &[u8]) -> io::Result<()> {
            self.result()?;
            let off = off as usize;
            self.bytes[off..off + data.len()].copy_from_slice(data);
            Ok(())
        }
        fn flush(&mut self) -> io::Result<()> {
            self.result()
        }
        fn discard(&mut self, off: u64, len: u64) -> io::Result<()> {
            self.write_zeroes(off, len)
        }
        fn write_zeroes(&mut self, off: u64, len: u64) -> io::Result<()> {
            self.result()?;
            self.bytes[off as usize..(off + len) as usize].fill(0);
            Ok(())
        }
        fn snapshot_state(&self) -> Result<DiskState, String> {
            match self.nosnap {
                true => Err("it keeps its writes to itself".into()),
                false => Ok(DiskState {
                    name: "mem".into(),
                    identity: "mem".into(),
                    generation: 0,
                    stamp: None,
                }),
            }
        }
        fn snapshot_seal(&mut self) -> Result<DiskState, String> {
            self.snapshot_state()
        }
    }

    impl Mem {
        fn result(&self) -> io::Result<()> {
            match self.fail {
                true => Err(io::Error::other("boom")),
                false => Ok(()),
            }
        }
    }

    fn host(disks: Vec<Mem>) -> (BlockHost, Arc<Control>, Arc<Completions>) {
        let control = Control::new();
        let done = Completions::new(control.clone());
        let disks = disks
            .into_iter()
            .map(|d| Box::new(d) as Box<dyn Disk>)
            .collect();
        (BlockHost::new(disks, done.clone()).unwrap(), control, done)
    }

    fn quiet(_: &str) {}

    /// Writes a `struct kwblk_req` at `at`, with `UNSET` as its status.
    fn req(
        m: &mut GuestMem,
        at: u64,
        dev: u32,
        op: u32,
        sector: u64,
        bytes: u64,
        segs: &[(u64, u64)],
    ) {
        m.write_u32(at, dev).unwrap();
        m.write_u32(at + 4, op).unwrap();
        m.write_u64(at + 8, sector).unwrap();
        m.write_u64(at + 16, bytes).unwrap();
        m.write_u32(at + 24, segs.len() as u32).unwrap();
        m.write_u32(at + 28, UNSET).unwrap();
        for (i, &(a, l)) in segs.iter().enumerate() {
            let s = at + 32 + 16 * i as u64;
            m.write_u64(s, a).unwrap();
            m.write_u64(s + 8, l).unwrap();
        }
    }

    fn status(m: &GuestMem, at: u64) -> i32 {
        m.read_u32(at + 28).unwrap() as i32
    }

    #[test]
    fn info_describes_disks_and_ends_with_enodev() {
        let (h, ..) = host(vec![Mem::new(1 << 20, F_RO), Mem::new(2 << 20, F_FLUSH)]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        assert_eq!(h.info(&mut m, 0, 0x100), 0);
        assert_eq!(m.read_u64(0x100), Ok(1_048_576));
        assert_eq!(m.read_u32(0x108), Ok(1));
        assert_eq!(m.read_u32(0x10c), Ok(512));
        assert_eq!(h.info(&mut m, 1, 0x200), 0);
        assert_eq!(m.read_u64(0x200), Ok(2_097_152));
        assert_eq!(m.read_u32(0x208), Ok(F_FLUSH));
        assert_eq!(h.info(&mut m, 2, 0x300), -19);
        assert_eq!(h.info(&mut m, 0, 65_530), -14);
        assert!(!h.is_empty());
    }

    #[test]
    fn submit_checks_like_node() {
        let (mut h, ..) = host(vec![Mem::new(1 << 20, F_RO), Mem::new(2 << 20, F_FLUSH)]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        let (s512, s1k, none): (&[_], &[_], &[_]) = (&[(0x8000, 512)], &[(0x8000, 1024)], &[]);
        let short = &[(0x8000, 2048), (0x9000, 1024)];
        let (s1000, outside) = (&[(0x8000, 1000)], &[(65_000, 4096)]);
        // Overlapping segments that add up to more than the memory.
        let over = &[(0, 65_536), (0, 65_536)];
        // Zero-length segments: without the limit this read would succeed.
        let segs129 = vec![(0x8000, 0); 129];
        type Row<'a> = (&'a str, u32, u32, u64, u64, &'a [(u64, u64)], i32);
        let rows: &[Row] = &[
            ("unknown disk", 5, OP_READ, 0, 512, s512, -19),
            ("past the end", 0, OP_READ, 2047, 1024, s1k, -5),
            ("sector overflow", 0, OP_READ, u64::MAX, 512, s512, -5),
            ("write on ro", 0, OP_WRITE, 0, 512, s512, -30),
            ("unknown op", 0, 9, 0, 512, none, -95),
            ("129 segments", 1, OP_READ, 0, 0, &segs129, -5),
            ("short segments", 1, OP_READ, 0, 4096, short, -5),
            ("not whole sectors", 1, OP_READ, 0, 1000, s1000, -5),
            ("segment outside", 1, OP_READ, 0, 4096, outside, -5),
            ("over the memory", 1, OP_READ, 0, 1 << 17, over, -5),
            ("no discard", 1, OP_DISCARD, 0, 4096, none, -95),
            ("no write zeroes", 1, OP_WRITE_ZEROES, 0, 4096, none, -95),
            ("flush on ro", 0, OP_FLUSH, 0, 0, none, 0),
        ];
        for &(what, dev, op, sector, bytes, segs, want) in rows {
            req(&mut m, 0x100, dev, op, sector, bytes, segs);
            assert_eq!(h.submit(&mut m, 0x100, &quiet), want, "{what}");
            assert_eq!(
                m.read_u32(0x100 + 28),
                Ok(UNSET),
                "{what}: no status at @28"
            );
        }
        assert_eq!(
            h.submit(&mut m, 65_520, &quiet),
            -5,
            "header outside memory"
        );
        let want = BlockStats {
            flushes: 1,
            discards: 1,
            ..BlockStats::default()
        };
        assert_eq!(*h.stats(), want);
    }

    #[test]
    fn done_now_requests_move_the_right_bytes() {
        let disk = Mem::new(1 << 20, F_FLUSH);
        let want = disk.bytes.clone();
        let (mut h, ..) = host(vec![disk]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        let data: Vec<u8> = (0..4096).map(|i| (i % 251) as u8 ^ 0x5a).collect();
        m.get_mut(0x4000, 512)
            .unwrap()
            .copy_from_slice(&data[..512]);
        m.get_mut(0x5000, 1024)
            .unwrap()
            .copy_from_slice(&data[512..1536]);
        m.get_mut(0x6000, 2560)
            .unwrap()
            .copy_from_slice(&data[1536..]);
        let w = [(0x4000, 512), (0x5000, 1024), (0x6000, 2560)];
        req(&mut m, 0x100, 0, OP_WRITE, 8, 4096, &w);
        assert_eq!(h.submit(&mut m, 0x100, &quiet), 0);
        assert_eq!(m.read_u32(0x100 + 28), Ok(UNSET));
        req(
            &mut m,
            0x1000,
            0,
            OP_READ,
            8,
            4096,
            &[(0x8000, 2048), (0xa000, 2048)],
        );
        assert_eq!(h.submit(&mut m, 0x1000, &quiet), 0);
        assert_eq!(m.read_u32(0x1000 + 28), Ok(UNSET));
        assert_eq!(m.get(0x8000, 2048).unwrap(), &data[..2048]);
        assert_eq!(m.get(0xa000, 2048).unwrap(), &data[2048..]);
        // The last sector, against the disk's own bytes.
        req(&mut m, 0x2000, 0, OP_READ, 2047, 512, &[(0xc000, 512)]);
        assert_eq!(h.submit(&mut m, 0x2000, &quiet), 0);
        assert_eq!(m.get(0xc000, 512).unwrap(), &want[1_048_064..]);
        let s = h.stats();
        assert_eq!(
            (s.reads, s.bytes_read, s.writes, s.bytes_written),
            (2, 4608, 1, 4096)
        );
    }

    #[test]
    fn discard_and_write_zeroes_reach_the_disk() {
        let disk = Mem::new(1 << 20, F_FLUSH | F_DISCARD | F_WRITE_ZEROES);
        let want = disk.bytes.clone();
        let (mut h, ..) = host(vec![disk]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        req(&mut m, 0x100, 0, OP_DISCARD, 2, 1024, &[]);
        assert_eq!(h.submit(&mut m, 0x100, &quiet), 0);
        req(&mut m, 0x100, 0, OP_WRITE_ZEROES, 6, 512, &[]);
        assert_eq!(h.submit(&mut m, 0x100, &quiet), 0);
        req(&mut m, 0x100, 0, OP_READ, 0, 4096, &[(0x4000, 4096)]);
        assert_eq!(h.submit(&mut m, 0x100, &quiet), 0);
        let got = m.get(0x4000, 4096).unwrap();
        for (i, (&g, &w)) in got.iter().zip(&want).enumerate() {
            let zero = (1024..2048).contains(&i) || (3072..3584).contains(&i);
            assert_eq!(g, if zero { 0 } else { w }, "byte {i}");
        }
        assert_eq!(h.stats().discards, 1);
    }

    #[test]
    fn a_disk_error_is_eio_and_logged_once_per_disk() {
        let fail = || Mem {
            fail: true,
            ..Mem::new(1 << 20, F_FLUSH)
        };
        let (mut h, ..) = host(vec![fail(), fail()]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        let lines = RefCell::new(Vec::new());
        let log = |s: &str| lines.borrow_mut().push(s.to_string());
        req(&mut m, 0x1000, 0, OP_READ, 0, 4096, &[(0x4000, 4096)]);
        assert_eq!(h.submit(&mut m, 0x1000, &log), -5);
        assert_eq!(h.submit(&mut m, 0x1000, &log), -5);
        req(&mut m, 0x2000, 1, OP_READ, 1, 4096, &[(0x4000, 4096)]);
        assert_eq!(h.submit(&mut m, 0x2000, &log), -5);
        assert_eq!(m.read_u32(0x1000 + 28), Ok(UNSET));
        assert_eq!(
            lines.into_inner(),
            [
                "[host] block: wda op 0 @0+4096: boom",
                "[host] block: wdb op 0 @512+4096: boom"
            ]
        );
    }

    #[test]
    fn a_failed_write_flush_or_discard_is_eio_and_logged() {
        let fail = |flags| Mem {
            fail: true,
            ..Mem::new(1 << 20, flags)
        };
        let all = F_FLUSH | F_DISCARD | F_WRITE_ZEROES;
        let flushed = Mem {
            persistent: true,
            ..fail(all)
        };
        let (mut h, control, _) = host(vec![fail(all), flushed, fail(all), fail(all)]);
        // A reported sync around the failed FLUSH: that flush started, so it holds the sync.
        control.set_sync_reports(true);
        let c = control.clone();
        let sync = std::thread::spawn(move || c.sync(Duration::from_secs(5)));
        assert_eq!(control.wait_idle(Some(Duration::from_secs(5))), Wake::Sync);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        let lines = RefCell::new(Vec::new());
        let log = |s: &str| lines.borrow_mut().push(s.to_string());
        let ops = [OP_WRITE, OP_FLUSH, OP_DISCARD, OP_WRITE_ZEROES];
        for (dev, op) in ops.into_iter().enumerate() {
            let (bytes, segs): (u64, &[_]) = match op {
                OP_WRITE => (4096, &[(0x4000, 4096)]),
                OP_FLUSH => (0, &[]),
                _ => (4096, &[]),
            };
            req(&mut m, 0x1000, dev as u32, op, 8, bytes, segs);
            if op == OP_FLUSH {
                control.sync_began();
            }
            assert_eq!(h.submit(&mut m, 0x1000, &log), -5, "op {op}");
            if op == OP_FLUSH {
                control.sync_ended();
            }
            assert_eq!(m.read_u32(0x1000 + 28), Ok(UNSET), "op {op}");
        }
        // The failed flush holds the sync, so only the stop ends it; broken wiring answers `Ok`.
        control.stop(crate::console::Exit {
            code: 0,
            reason: "the test ends".into(),
        });
        assert_eq!(sync.join().unwrap(), Err(SyncEnd::Stopped));
        assert_eq!(
            lines.into_inner(),
            [
                "[host] block: wda op 1 @4096+4096: boom",
                "[host] block: wdb op 2 @4096+0: boom",
                "[host] block: wdc op 3 @4096+4096: boom",
                "[host] block: wdd op 4 @4096+4096: boom"
            ]
        );
        let s = h.stats();
        assert_eq!((s.writes, s.flushes, s.discards), (1, 1, 1));
    }

    #[test]
    fn a_retry_that_fails_gets_eio_at_28() {
        let disk = Mem {
            later: 1,
            fail: true,
            ..Mem::new(1 << 20, F_FLUSH)
        };
        let asked = disk.asked.clone();
        let (mut h, _, done) = host(vec![disk]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        req(&mut m, 0x1000, 0, OP_READ, 0, 1024, &[(0x4000, 1024)]);
        assert_eq!(h.submit(&mut m, 0x1000, &quiet), 1);
        let t = asked.lock().unwrap()[0];
        done.ready(t);
        let lines = RefCell::new(Vec::new());
        let log = |s: &str| lines.borrow_mut().push(s.to_string());
        assert_eq!(h.reap(&mut m, &log), 0x1000);
        assert_eq!(status(&m, 0x1000), -5);
        assert!(m.get(0x4000, 1024).unwrap().iter().all(|&x| x == 0));
        assert!(!h.ready() && h.pending.is_empty());
        assert_eq!(h.reap(&mut m, &log), 0);
        assert_eq!(lines.into_inner(), ["[host] block: wda op 0 @0+1024: boom"]);
    }

    #[test]
    fn pending_requests_complete_in_ready_order() {
        let disk = Mem {
            later: 1,
            ..Mem::new(1 << 20, F_FLUSH)
        };
        let (asked, want) = (disk.asked.clone(), disk.bytes.clone());
        let (mut h, control, done) = host(vec![disk]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        req(&mut m, 0x1000, 0, OP_READ, 0, 1024, &[(0x4000, 1024)]);
        req(
            &mut m,
            0x2000,
            0,
            OP_READ,
            8,
            2048,
            &[(0x5000, 512), (0x6000, 1536)],
        );
        assert_eq!(h.submit(&mut m, 0x1000, &quiet), 1);
        assert_eq!(h.submit(&mut m, 0x2000, &quiet), 1);
        let (ta, tb) = {
            let a = asked.lock().unwrap();
            (a[0], a[1])
        };
        assert!(!h.ready());
        assert_eq!(h.reap(&mut m, &quiet), 0, "nothing is ready");
        done.ready(tb);
        assert!(h.ready());
        // The answer ends the wait, which would otherwise be a Timeout.
        assert_eq!(
            control.wait_idle(Some(Duration::from_secs(20))),
            Wake::Block
        );
        assert_eq!(h.reap(&mut m, &quiet), 0x2000);
        assert_eq!(m.get(0x5000, 512).unwrap(), &want[4096..4608]);
        assert_eq!(m.get(0x6000, 1536).unwrap(), &want[4608..6144]);
        assert_eq!(status(&m, 0x2000), 0);
        assert_eq!(h.reap(&mut m, &quiet), 0);
        // A is untouched until it is reaped.
        assert_eq!(m.read_u32(0x1000 + 28), Ok(UNSET));
        assert!(m.get(0x4000, 1024).unwrap().iter().all(|&x| x == 0));
        done.ready(ta);
        assert_eq!(h.reap(&mut m, &quiet), 0x1000);
        assert_eq!(m.get(0x4000, 1024).unwrap(), &want[..1024]);
        assert_eq!(status(&m, 0x1000), 0);
        assert_eq!(h.stats().asyncs, 2);
        assert!(!h.ready());
    }

    #[test]
    fn a_failed_pending_request_gets_eio_at_28() {
        let disk = Mem {
            later: 1,
            ..Mem::new(1 << 20, F_FLUSH)
        };
        let asked = disk.asked.clone();
        let (mut h, _, done) = host(vec![disk]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        req(&mut m, 0x1000, 0, OP_READ, 0, 1024, &[(0x4000, 1024)]);
        assert_eq!(h.submit(&mut m, 0x1000, &quiet), 1);
        let t = asked.lock().unwrap()[0];
        done.fail(t, "x".into());
        let lines = RefCell::new(Vec::new());
        let log = |s: &str| lines.borrow_mut().push(s.to_string());
        assert_eq!(h.reap(&mut m, &log), 0x1000);
        assert_eq!(status(&m, 0x1000), -5);
        assert!(m.get(0x4000, 1024).unwrap().iter().all(|&x| x == 0));
        assert_eq!(h.reap(&mut m, &log), 0);
        assert_eq!(lines.into_inner(), ["[host] block: wda op 0 @0+1024: x"]);
    }

    #[test]
    fn a_retry_that_is_later_again_stays_pending() {
        let disk = Mem {
            later: 2,
            ..Mem::new(1 << 20, F_FLUSH)
        };
        let (asked, want) = (disk.asked.clone(), disk.bytes.clone());
        let (mut h, _, done) = host(vec![disk]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        req(&mut m, 0x1000, 0, OP_READ, 2, 1024, &[(0x4000, 1024)]);
        assert_eq!(h.submit(&mut m, 0x1000, &quiet), 1);
        let t = asked.lock().unwrap()[0];
        done.ready(t);
        assert_eq!(h.reap(&mut m, &quiet), 0);
        assert!(h.pending.contains_key(&t));
        assert_eq!(m.read_u32(0x1000 + 28), Ok(UNSET));
        done.ready(t);
        assert_eq!(h.reap(&mut m, &quiet), 0x1000);
        assert_eq!(status(&m, 0x1000), 0);
        assert_eq!(m.get(0x4000, 1024).unwrap(), &want[1024..2048]);
        assert_eq!(h.stats().asyncs, 1);
    }

    #[test]
    fn a_flush_that_succeeds_answers_a_sync() {
        let persistent = |fail| Mem {
            persistent: true,
            fail,
            ..Mem::new(4096, F_FLUSH)
        };
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        let mut flush = |h: &mut BlockHost, dev| {
            req(&mut m, 0x100, dev, OP_FLUSH, 0, 0, &[]);
            h.submit(&mut m, 0x100, &quiet)
        };
        let raised = |control: &Control| {
            assert_eq!(control.wait_idle(Some(Duration::from_secs(5))), Wake::Sync);
            assert_eq!(control.take_sync_irq(), Some(true));
        };
        // Disk 1 is not persistent: the sync waits for disk 0 alone.
        let (mut h, control, _) = host(vec![persistent(false), Mem::new(4096, F_FLUSH)]);
        let c = control.clone();
        let sync = std::thread::spawn(move || c.sync(Duration::from_secs(5)));
        raised(&control);
        assert_eq!(flush(&mut h, 1), 0);
        std::thread::sleep(Duration::from_millis(100));
        assert!(!sync.is_finished(), "a flush of disk 1 answered it");
        assert_eq!(flush(&mut h, 0), 0);
        assert!(sync.join().unwrap().is_ok());
        // A flush that fails is no answer.
        let (mut h, control, _) = host(vec![persistent(true)]);
        let c = control.clone();
        let sync = std::thread::spawn(move || c.sync(Duration::from_millis(300)));
        raised(&control);
        assert_eq!(flush(&mut h, 0), -5);
        assert_eq!(sync.join().unwrap(), Err(SyncEnd::Timeout));
        assert_eq!(h.stats().flushes, 1);
    }

    #[test]
    fn more_than_16_disks_are_refused() {
        let disks = |n| {
            (0..n)
                .map(|_| Box::new(Mem::new(512, F_FLUSH)) as Box<dyn Disk>)
                .collect()
        };
        let done = Completions::new(Control::new());
        assert!(BlockHost::new(disks(16), done.clone()).is_ok());
        let Err(e) = BlockHost::new(disks(17), done) else {
            panic!("17 disks were taken");
        };
        assert!(e.contains("16"), "{e}");
    }

    #[test]
    fn busy_is_true_while_a_read_is_pending_or_done_unreaped() {
        let mut slow = Mem::new(4096, F_FLUSH);
        slow.later = 1;
        let (mut h, _, done) = host(vec![slow]);
        let mut b = vec![0u8; 64 << 10];
        let mut m = GuestMem::new(&mut b);
        assert!(!h.busy());
        req(&mut m, 0x1000, 0, OP_READ, 0, 512, &[(0x8000, 512)]);
        assert_eq!(h.submit(&mut m, 0x1000, &quiet), 1);
        assert!(h.busy(), "in flight");
        done.ready(Ticket(0));
        assert!(h.busy(), "done and not reaped");
        assert_eq!(h.reap(&mut m, &quiet), 0x1000);
        assert!(!h.busy());
    }

    #[test]
    fn seal_names_the_failing_disk() {
        let refuses = Mem {
            nosnap: true,
            ..Mem::new(512, F_FLUSH)
        };
        let (mut h, ..) = host(vec![Mem::new(512, F_FLUSH), refuses]);
        let states = h.states();
        assert!(states[0].is_ok());
        assert_eq!(states[1], Err("it keeps its writes to itself".into()));
        assert_eq!(
            h.seal(),
            Err("disk wdb: it keeps its writes to itself".into())
        );
        let (mut ok, ..) = host(vec![Mem::new(512, F_FLUSH), Mem::new(512, F_FLUSH)]);
        assert_eq!(ok.seal().unwrap().len(), 2);
    }
}
