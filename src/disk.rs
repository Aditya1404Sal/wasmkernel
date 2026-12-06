// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The disks behind kwblk: the interface, the answers that come later, and file disks.

use std::collections::{HashMap, VecDeque};
use std::fmt::Display;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use crate::console::Control;
use crate::snapshot::DiskState;
use crate::tmpfile::{Temp, suffixed};

pub(crate) const SECTOR: u64 = 512;
pub(crate) const F_RO: u32 = 1;
pub(crate) const F_FLUSH: u32 = 2;
pub(crate) const F_DISCARD: u32 = 4;
pub(crate) const F_WRITE_ZEROES: u32 = 8;

/// A disk's way to the host's log from its own threads.
pub(crate) type Log = Arc<dyn Fn(&str) + Send + Sync>;

/// Names a read that answered `Later`, for its answer through `Completions`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Ticket(pub u64);

// Not `Read`: it would shadow std::io::Read.
#[derive(Debug, PartialEq)]
pub(crate) enum ReadDone {
    Now,
    Later,
}

/// A kwblk disk: offsets and lengths are whole sectors inside `size()`; only a read may end later.
pub(crate) trait Disk: Send {
    /// Bytes, a multiple of 512.
    fn size(&self) -> u64;
    fn flags(&self) -> u32;
    /// Its flushes outlive the process ({sync}).
    fn persistent(&self) -> bool {
        false
    }
    /// Now: `buf` holds the bytes. Later: `buf` is unspecified, and the disk answers `t` once,
    /// with `done.ready(t)` (a retry of the read can finish now) or `done.fail(t, why)`; the
    /// retry may never come (an overlay may answer it from memory). The disk never calls
    /// `ready` or `fail` while it holds a lock that `read` takes.
    fn read(
        &mut self,
        off: u64,
        buf: &mut [u8],
        t: Ticket,
        done: &Arc<Completions>,
    ) -> io::Result<ReadDone>;
    fn write(&mut self, off: u64, data: &[u8]) -> io::Result<()>;
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
    fn discard(&mut self, _off: u64, _len: u64) -> io::Result<()> {
        Err(io::ErrorKind::Unsupported.into())
    }
    fn write_zeroes(&mut self, _off: u64, _len: u64) -> io::Result<()> {
        Err(io::ErrorKind::Unsupported.into())
    }
    /// Which disk this is and its write generation now (Node's `snapshotState`).
    #[allow(dead_code)] // used by the snapshot wiring
    fn snapshot_state(&self) -> Result<DiskState, String> {
        Err("it does not support snapshots".into())
    }
    /// Makes the content durable at a snapshot's consistent point; the next write starts a
    /// new generation (Node's `snapshotSeal`).
    #[allow(dead_code)] // used by the snapshot wiring
    fn snapshot_seal(&mut self) -> Result<DiskState, String> {
        Err("it does not support snapshots".into())
    }
    /// What an overlay over this disk records as its base: Node's `DiskBase.identity`.
    #[allow(dead_code)] // used by the snapshot wiring
    fn base_identity(&self) -> Option<String> {
        None
    }
}

/// The answers to reads that said `Later`, from any thread; the CPU thread takes them in order.
pub(crate) struct Completions {
    queue: Mutex<VecDeque<(Ticket, Result<(), String>)>>,
    control: Arc<Control>,
}

impl Completions {
    pub(crate) fn new(control: Arc<Control>) -> Arc<Completions> {
        Arc::new(Completions {
            queue: Mutex::new(VecDeque::new()),
            control,
        })
    }

    /// The machine's control, which the answers wake.
    pub(crate) fn control(&self) -> &Control {
        &self.control
    }

    fn lock(&self) -> MutexGuard<'_, VecDeque<(Ticket, Result<(), String>)>> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn push(&self, t: Ticket, r: Result<(), String>) {
        self.lock().push_back((t, r));
        self.control.wake_block();
    }

    pub(crate) fn ready(&self, t: Ticket) {
        self.push(t, Ok(()));
    }

    pub(crate) fn fail(&self, t: Ticket, why: String) {
        self.push(t, Err(why));
    }

    /// The oldest answer.
    pub(crate) fn take(&self) -> Option<(Ticket, Result<(), String>)> {
        self.lock().pop_front()
    }

    pub(crate) fn any(&self) -> bool {
        !self.lock().is_empty()
    }
}

/// Positioned I/O, so tests can wrap a file.
pub(crate) trait Pio: Send {
    fn read_at(&self, b: &mut [u8], off: u64) -> io::Result<usize>;
    fn write_at(&self, b: &[u8], off: u64) -> io::Result<usize>;
    fn sync_data(&self) -> io::Result<()>;
    fn len(&self) -> io::Result<u64>;
    /// `size=<bytes> mtime=<ns>`: changes when anything writes the file.
    #[allow(dead_code)] // used by the snapshot wiring
    fn stamp(&self) -> io::Result<String>;
}

impl Pio for File {
    fn read_at(&self, b: &mut [u8], off: u64) -> io::Result<usize> {
        FileExt::read_at(self, b, off)
    }
    fn write_at(&self, b: &[u8], off: u64) -> io::Result<usize> {
        FileExt::write_at(self, b, off)
    }
    // std: F_FULLFSYNC on Apple targets, fdatasync on Linux.
    fn sync_data(&self) -> io::Result<()> {
        File::sync_data(self)
    }
    fn len(&self) -> io::Result<u64> {
        Ok(self.metadata()?.len())
    }
    fn stamp(&self) -> io::Result<String> {
        use std::os::unix::fs::MetadataExt;
        let m = self.metadata()?;
        let ns = i128::from(m.mtime()) * 1_000_000_000 + i128::from(m.mtime_nsec());
        Ok(format!("size={} mtime={ns}", m.len()))
    }
}

/// 16 random bytes as 32 lowercase hex digits.
#[allow(dead_code)] // used by the snapshot wiring
fn new_uid() -> Result<String, String> {
    let mut b = [0u8; 16];
    // SAFETY: `b` is valid for writes of its 16 bytes, under getentropy's 256.
    if unsafe { libc::getentropy(b.as_mut_ptr().cast(), b.len()) } != 0 {
        return Err(format!(
            "no random bytes for its id: {}",
            io::Error::last_os_error()
        ));
    }
    Ok(b.iter().map(|x| format!("{x:02x}")).collect())
}

/// The largest `gen` of a `.kwsnap`: Node's safe integers.
const MAX_GEN: u64 = (1 << 53) - 1;

/// A writable image's `P.kwsnap` (js/node/disk.ts): its uid and write generation, if it has one.
fn read_sidecar(image: &Path) -> io::Result<Option<(String, u64)>> {
    let side = suffixed(image, ".kwsnap");
    let unreadable = |why: &dyn Display| {
        io::Error::other(format!("its {} is unreadable ({why})", side.display()))
    };
    let text = match fs::read_to_string(&side) {
        Ok(t) => t,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(unreadable(&e)),
    };
    let v: serde_json::Value = serde_json::from_str(&text).map_err(|e| unreadable(&e))?;
    let uid = v.get("uid").and_then(serde_json::Value::as_str);
    let generation = v.get("gen").and_then(serde_json::Value::as_u64);
    match (uid, generation.filter(|&g| g <= MAX_GEN)) {
        (Some(uid), Some(g)) => Ok(Some((uid.to_string(), g))),
        _ => Err(unreadable(&"not a string uid and a gen from 0 to 2^53-1")),
    }
}

/// Replaces `P.kwsnap` through a temporary file, then syncs P's folder so the new name is on
/// disk before the data it covers.
fn write_sidecar(image: &Path, uid: &str, generation: u64) -> io::Result<()> {
    let side = suffixed(image, ".kwsnap");
    let text = format!(
        "{{\"uid\":{},\"gen\":{generation}}}\n",
        serde_json::Value::from(uid)
    );
    let mut tmp = Temp::new(&side, ".tmp-", 0o666)?;
    tmp.file().write_all(text.as_bytes())?;
    tmp.file().sync_data()?;
    tmp.rename(&side)?;
    let folder = image.parent().filter(|d| !d.as_os_str().is_empty());
    File::open(folder.unwrap_or(Path::new(".")))?.sync_all()
}

/// A disk image file, read and written in place (Node's FileDisk).
pub(crate) struct FileDisk<F: Pio = File> {
    io: F,
    size: u64,
    read_only: bool,
    /// The image file; its `.kwsnap` is beside it.
    path: PathBuf,
    /// The write generation, and the uid of the image's `.kwsnap` when it has one.
    generation: u64,
    uid: Option<String>,
    /// No write since the open: the next one starts a generation.
    sealed: bool,
}

impl FileDisk {
    pub(crate) fn open(path: &Path, read_only: bool) -> Result<FileDisk, String> {
        OpenOptions::new()
            .read(true)
            .write(!read_only)
            .open(path)
            .and_then(|f| FileDisk::with_io(f, path.to_path_buf(), read_only))
            .map_err(|e| format!("cannot open the disk {}: {e}", path.display()))
    }
}

impl<F: Pio> FileDisk<F> {
    pub(crate) fn with_io(io: F, path: PathBuf, read_only: bool) -> io::Result<Self> {
        let size = io.len()? / SECTOR * SECTOR;
        let side = if read_only {
            None
        } else {
            read_sidecar(&path)?
        };
        let (uid, generation) = side.map_or((None, 0), |(u, g)| (Some(u), g));
        Ok(FileDisk {
            io,
            size,
            read_only,
            path,
            generation,
            uid,
            sealed: true,
        })
    }
}

impl<F: Pio> Disk for FileDisk<F> {
    fn size(&self) -> u64 {
        self.size
    }

    fn flags(&self) -> u32 {
        if self.read_only {
            F_RO | F_FLUSH
        } else {
            F_FLUSH
        }
    }

    fn persistent(&self) -> bool {
        !self.read_only
    }

    fn read(
        &mut self,
        off: u64,
        buf: &mut [u8],
        _t: Ticket,
        _done: &Arc<Completions>,
    ) -> io::Result<ReadDone> {
        let mut at = 0;
        while at < buf.len() {
            match self.io.read_at(&mut buf[at..], off + at as u64) {
                // Past the end: a file made shorter since the open reads as zeros.
                Ok(0) => {
                    buf[at..].fill(0);
                    break;
                }
                Ok(n) => at += n,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) => return Err(e),
            }
        }
        Ok(ReadDone::Now)
    }

    fn write(&mut self, off: u64, data: &[u8]) -> io::Result<()> {
        if self.sealed {
            // A new generation, stored before the data it covers; a failure keeps the old one.
            if let Some(uid) = &self.uid {
                write_sidecar(&self.path, uid, self.generation + 1)?;
            }
            self.generation += 1;
            self.sealed = false;
        }
        let mut at = 0;
        while at < data.len() {
            match self.io.write_at(&data[at..], off + at as u64) {
                Ok(0) => {
                    return Err(io::Error::new(
                        io::ErrorKind::WriteZero,
                        "the file took no bytes",
                    ));
                }
                Ok(n) => at += n,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.io.sync_data()
    }

    fn snapshot_state(&self) -> Result<DiskState, String> {
        let stamp = self
            .io
            .stamp()
            .map_err(|e| format!("cannot stat its file: {e}"))?;
        let name = self.path.display().to_string();
        Ok(if self.read_only {
            DiskState {
                name,
                identity: format!("file-ro size={}", self.size),
                generation: 0,
                stamp: Some(stamp),
            }
        } else {
            let uid = self.uid.as_deref().unwrap_or("-");
            DiskState {
                name,
                identity: format!("file uid={uid} size={}", self.size),
                generation: self.generation,
                stamp: Some(stamp),
            }
        })
    }

    /// Syncs the image and stores the generation in the sidecar (made now if needed).
    fn snapshot_seal(&mut self) -> Result<DiskState, String> {
        if !self.read_only {
            self.io
                .sync_data()
                .map_err(|e| format!("cannot sync its file: {e}"))?;
            let uid = match &self.uid {
                Some(u) => u.clone(),
                None => new_uid()?,
            };
            write_sidecar(&self.path, &uid, self.generation)
                .map_err(|e| format!("cannot write its {}.kwsnap: {e}", self.path.display()))?;
            self.uid = Some(uid);
            self.sealed = true;
        }
        self.snapshot_state()
    }

    fn base_identity(&self) -> Option<String> {
        let stamp = self.io.stamp().ok()?;
        Some(format!("{} {stamp}", self.path.display()))
    }
}

const BLOCK: u64 = 4096;
const PER_BLOCK: u64 = BLOCK / SECTOR;

/// One 4 KiB block of an overlay: `mask` bit i says sector i is in the overlay, and no
/// buffer means those sectors are zeros.
struct Block {
    buf: Option<Box<[u8; BLOCK as usize]>>,
    mask: u8,
}

/// Writes kept in memory over a read-only base; the base is never written and never read for a
/// write, so every write is done now (CowDisk of js/core without a store).
pub(crate) struct Overlay {
    base: Box<dyn Disk>,
    blocks: HashMap<u64, Block>,
}

impl Overlay {
    pub(crate) fn new(base: Box<dyn Disk>) -> Overlay {
        Overlay {
            base,
            blocks: HashMap::new(),
        }
    }

    /// Bytes of block data held.
    #[allow(dead_code)] // read by the tests
    pub(crate) fn memory(&self) -> u64 {
        self.blocks.values().filter(|b| b.buf.is_some()).count() as u64 * BLOCK
    }

    /// Calls `f(block number, first sector in it, sector count, byte offset into the range)`
    /// for each block that the range touches.
    fn each(off: u64, len: u64, mut f: impl FnMut(u64, u64, u64, usize)) {
        let (first, end) = (off / SECTOR, (off + len) / SECTOR);
        let mut s = first;
        while s < end {
            let n = (PER_BLOCK - s % PER_BLOCK).min(end - s);
            f(
                s / PER_BLOCK,
                s % PER_BLOCK,
                n,
                ((s - first) * SECTOR) as usize,
            );
            s += n;
        }
    }

    fn bits(first: u64, n: u64) -> u8 {
        (((1u16 << n) - 1) << first) as u8
    }

    fn put(&mut self, off: u64, len: u64, data: Option<&[u8]>) {
        Self::each(off, len, |b, first, n, at| {
            let bits = Self::bits(first, n);
            let (lo, hi) = ((first * SECTOR) as usize, ((first + n) * SECTOR) as usize);
            let whole = bits == 0xff;
            if data.is_none() && whole {
                self.blocks.insert(
                    b,
                    Block {
                        buf: None,
                        mask: 0xff,
                    },
                );
                return;
            }
            let blk = self.blocks.entry(b).or_insert(Block { buf: None, mask: 0 });
            let buf = blk.buf.get_or_insert_with(|| Box::new([0; BLOCK as usize]));
            match data {
                Some(d) => buf[lo..hi].copy_from_slice(&d[at..at + (hi - lo)]),
                None => buf[lo..hi].fill(0),
            }
            blk.mask |= bits;
        });
    }
}

impl Disk for Overlay {
    fn size(&self) -> u64 {
        self.base.size()
    }

    fn flags(&self) -> u32 {
        F_FLUSH | F_DISCARD | F_WRITE_ZEROES
    }

    fn read(
        &mut self,
        off: u64,
        buf: &mut [u8],
        t: Ticket,
        done: &Arc<Completions>,
    ) -> io::Result<ReadDone> {
        // The base is read only for sectors the overlay does not hold.
        let mut covered = true;
        Self::each(off, buf.len() as u64, |b, first, n, _| {
            let mask = self.blocks.get(&b).map_or(0, |blk| blk.mask);
            covered &= mask & Self::bits(first, n) == Self::bits(first, n);
        });
        if !covered && self.base.read(off, buf, t, done)? == ReadDone::Later {
            return Ok(ReadDone::Later);
        }
        Self::each(off, buf.len() as u64, |b, first, n, at| {
            let Some(blk) = self.blocks.get(&b) else {
                return;
            };
            for i in first..first + n {
                if blk.mask >> i & 1 == 0 {
                    continue;
                }
                let dst = &mut buf[at + ((i - first) * SECTOR) as usize..][..SECTOR as usize];
                match &blk.buf {
                    Some(src) => {
                        dst.copy_from_slice(&src[(i * SECTOR) as usize..][..SECTOR as usize])
                    }
                    None => dst.fill(0),
                }
            }
        });
        Ok(ReadDone::Now)
    }

    fn write(&mut self, off: u64, data: &[u8]) -> io::Result<()> {
        self.put(off, data.len() as u64, Some(data));
        Ok(())
    }

    fn discard(&mut self, off: u64, len: u64) -> io::Result<()> {
        self.write_zeroes(off, len)
    }

    fn write_zeroes(&mut self, off: u64, len: u64) -> io::Result<()> {
        self.put(off, len, None);
        Ok(())
    }

    fn snapshot_state(&self) -> Result<DiskState, String> {
        let base = self.base.base_identity();
        let name = base.as_deref().unwrap_or("an in-memory disk");
        if !self.blocks.is_empty() {
            return Err(format!(
                "{name} keeps its writes in memory only, and a snapshot does not save them"
            ));
        }
        let base = base.ok_or("its base image has no identity to check on restore")?;
        Ok(DiskState {
            name: base.clone(),
            identity: format!("base {base}"),
            generation: 0,
            stamp: None,
        })
    }

    fn snapshot_seal(&mut self) -> Result<DiskState, String> {
        self.snapshot_state()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TempDir;
    use std::cell::Cell;
    use std::fs;

    fn done() -> Arc<Completions> {
        Completions::new(Control::new())
    }

    fn image(dir: &TempDir, name: &str, bytes: &[u8]) -> PathBuf {
        let p = dir.0.join(name);
        fs::write(&p, bytes).unwrap();
        p
    }

    fn pattern(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i * 7 + 1) as u8).collect()
    }

    /// A file that moves at most `max` bytes per call and counts its syncs.
    struct Short {
        f: File,
        max: usize,
        syncs: Cell<u32>,
    }

    impl Short {
        fn new(p: &PathBuf, max: usize) -> Short {
            let f = OpenOptions::new().read(true).write(true).open(p).unwrap();
            Short {
                f,
                max,
                syncs: Cell::new(0),
            }
        }
    }

    impl Pio for Short {
        fn read_at(&self, b: &mut [u8], off: u64) -> io::Result<usize> {
            let n = b.len().min(self.max);
            Pio::read_at(&self.f, &mut b[..n], off)
        }
        fn write_at(&self, b: &[u8], off: u64) -> io::Result<usize> {
            Pio::write_at(&self.f, &b[..b.len().min(self.max)], off)
        }
        fn sync_data(&self) -> io::Result<()> {
            self.syncs.set(self.syncs.get() + 1);
            Pio::sync_data(&self.f)
        }
        fn len(&self) -> io::Result<u64> {
            Pio::len(&self.f)
        }
        fn stamp(&self) -> io::Result<String> {
            Pio::stamp(&self.f)
        }
    }

    #[test]
    fn file_disk_size_is_rounded_down_and_flags_are_nodes() {
        let dir = TempDir::new();
        let p = image(&dir, "a.img", &[1; 1000]);
        let mut d = FileDisk::open(&p, false).unwrap();
        assert_eq!((d.size(), d.flags(), d.persistent()), (512, F_FLUSH, true));
        let e = d.discard(0, 512).unwrap_err();
        assert_eq!(e.kind(), io::ErrorKind::Unsupported);
        let mut ro = FileDisk::open(&p, true).unwrap();
        assert_eq!(
            (ro.size(), ro.flags(), ro.persistent()),
            (512, F_RO | F_FLUSH, false)
        );
        assert!(ro.write(0, &[9; 512]).is_err(), "opened read-only");
        assert_eq!(fs::read(&p).unwrap(), [1; 1000]);
    }

    #[test]
    fn short_reads_and_writes_are_looped() {
        let dir = TempDir::new();
        let p = image(&dir, "s.img", &[0; 8192]);
        let mut d = FileDisk::with_io(Short::new(&p, 509), p.clone(), false).unwrap();
        let data = pattern(4096);
        d.write(512, &data).unwrap();
        let mut back = vec![0; 4096];
        let r = d.read(512, &mut back, Ticket(0), &done()).unwrap();
        assert_eq!(r, ReadDone::Now);
        assert_eq!(back, data);
        assert_eq!(fs::read(&p).unwrap()[512..4608], data[..]);
    }

    #[test]
    fn a_write_that_makes_no_progress_fails() {
        let dir = TempDir::new();
        let p = image(&dir, "z.img", &[0; 4096]);
        let mut d = FileDisk::with_io(Short::new(&p, 0), p.clone(), false).unwrap();
        let e = d.write(0, &[1; 512]).unwrap_err();
        assert_eq!(e.kind(), io::ErrorKind::WriteZero);
    }

    #[test]
    fn a_file_truncated_while_open_reads_zeros() {
        let dir = TempDir::new();
        let data = pattern(2048);
        let p = image(&dir, "t.img", &data);
        let mut d = FileDisk::open(&p, false).unwrap();
        let other = OpenOptions::new().write(true).open(&p).unwrap();
        other.set_len(1024).unwrap();
        let mut buf = vec![0xee; 2048];
        let r = d.read(0, &mut buf, Ticket(0), &done()).unwrap();
        assert_eq!(r, ReadDone::Now);
        assert_eq!(buf[..1024], data[..1024]);
        assert!(buf[1024..].iter().all(|&b| b == 0));
    }

    #[test]
    fn flush_syncs_the_file() {
        let dir = TempDir::new();
        let p = image(&dir, "f.img", &[0; 4096]);
        let mut d = FileDisk::with_io(Short::new(&p, usize::MAX), p.clone(), false).unwrap();
        d.flush().unwrap();
        assert_eq!(d.io.syncs.get(), 1);
    }

    /// P.kwsnap, read back as JSON.
    fn sidecar(p: &Path) -> serde_json::Value {
        let text = fs::read_to_string(format!("{}.kwsnap", p.display())).unwrap();
        serde_json::from_str(&text).unwrap()
    }

    fn with_sidecar(dir: &TempDir, json: &str) -> PathBuf {
        let p = image(dir, "d.img", &[0; 4096]);
        fs::write(dir.0.join("d.img.kwsnap"), json).unwrap();
        p
    }

    #[test]
    fn the_first_write_bumps_the_sidecar() {
        let dir = TempDir::new();
        let p = with_sidecar(&dir, r#"{"uid":"ab","gen":3}"#);
        let mut d = FileDisk::open(&p, false).unwrap();
        d.read(0, &mut [0; 512], Ticket(0), &done()).unwrap();
        assert_eq!(sidecar(&p)["gen"], 3);
        d.write(0, &[1; 512]).unwrap();
        let text = fs::read_to_string(dir.0.join("d.img.kwsnap")).unwrap();
        assert_eq!(text, "{\"uid\":\"ab\",\"gen\":4}\n");
        d.write(512, &[2; 512]).unwrap();
        assert_eq!(sidecar(&p)["gen"], 4);
        drop(d);
        let mut d = FileDisk::open(&p, false).unwrap();
        d.write(0, &[3; 512]).unwrap();
        assert_eq!(sidecar(&p), serde_json::json!({"uid": "ab", "gen": 5}));
        assert!(crate::kwsparse::tests::tmp_files(&dir.0).is_empty());
    }

    #[test]
    fn writes_create_no_sidecar() {
        let dir = TempDir::new();
        let p = image(&dir, "d.img", &[0; 4096]);
        let mut d = FileDisk::open(&p, false).unwrap();
        d.write(0, &[1; 512]).unwrap();
        assert!(!dir.0.join("d.img.kwsnap").exists());
        assert_eq!(
            fs::read_dir(&dir.0).unwrap().count(),
            2,
            "d.img and cache only"
        );
    }

    #[test]
    fn an_unreadable_sidecar_is_an_error() {
        for json in [
            "junk",
            r#"{"uid":1,"gen":2}"#,
            r#"{"uid":"a","gen":-1}"#,
            r#"{"uid":"a","gen":9007199254740992}"#,
            r#"{"uid":"a"}"#,
            "[]",
        ] {
            let dir = TempDir::new();
            let p = with_sidecar(&dir, json);
            let Err(e) = FileDisk::open(&p, false) else {
                panic!("{json}: opened");
            };
            let want = format!(
                "cannot open the disk {}: its {}.kwsnap is unreadable (",
                p.display(),
                p.display()
            );
            assert!(e.starts_with(&want) && e.ends_with(')'), "{json}: {e}");
        }
        let dir = TempDir::new();
        let p = with_sidecar(&dir, r#"{"uid":"a","gen":9007199254740991}"#);
        assert!(
            FileDisk::open(&p, false).is_ok(),
            "2^53 - 1 is a generation"
        );
    }

    #[test]
    fn a_failed_sidecar_write_fails_the_write() {
        let dir = TempDir::new();
        let p = with_sidecar(&dir, r#"{"uid":"ab","gen":3}"#);
        let mut d = FileDisk::open(&p, false).unwrap();
        let Some(closed) = crate::testdir::NoWrites::new(&dir.0) else {
            return;
        };
        assert!(d.write(0, &[1; 512]).is_err());
        assert_eq!(fs::read(&p).unwrap(), [0; 4096]);
        assert_eq!(sidecar(&p)["gen"], 3);
        drop(closed);
        assert!(crate::kwsparse::tests::tmp_files(&dir.0).is_empty());
        d.write(0, &[1; 512]).unwrap();
        assert_eq!(sidecar(&p)["gen"], 4);
        assert_eq!(fs::read(&p).unwrap()[..512], [1; 512]);
    }

    #[test]
    fn a_read_only_disk_ignores_its_sidecar() {
        let dir = TempDir::new();
        let p = with_sidecar(&dir, "junk");
        let mut d = FileDisk::open(&p, true).unwrap();
        d.read(0, &mut [0; 512], Ticket(0), &done()).unwrap();
        drop(d);
        let side = fs::read_to_string(dir.0.join("d.img.kwsnap")).unwrap();
        assert_eq!(side, "junk");
    }

    #[test]
    fn a_missing_file_names_its_path() {
        for read_only in [false, true] {
            let Err(e) = FileDisk::open(Path::new("/nonexistent/x.img"), read_only) else {
                panic!("a missing file opened");
            };
            assert!(
                e.starts_with("cannot open the disk /nonexistent/x.img: "),
                "{e}"
            );
        }
    }

    /// A read-only file disk of `n` bytes, byte i = i * 7.
    fn base(dir: &TempDir, n: usize) -> (PathBuf, Vec<u8>) {
        let bytes: Vec<u8> = (0..n).map(|i| (i * 7) as u8).collect();
        (image(dir, "base.img", &bytes), bytes)
    }

    fn overlay(p: &Path) -> Overlay {
        Overlay::new(Box::new(FileDisk::open(p, true).unwrap()))
    }

    fn read(d: &mut Overlay, off: u64, n: usize) -> Vec<u8> {
        let mut buf = vec![0xee; n];
        let r = d.read(off, &mut buf, Ticket(0), &done()).unwrap();
        assert_eq!(r, ReadDone::Now);
        buf
    }

    #[test]
    fn the_overlay_reads_the_base_until_written() {
        let dir = TempDir::new();
        let (p, bytes) = base(&dir, 65536);
        let mut d = overlay(&p);
        assert_eq!(d.size(), 65536);
        assert_eq!(read(&mut d, 4096, 8192), bytes[4096..12288]);
    }

    #[test]
    fn writes_stay_in_memory() {
        let dir = TempDir::new();
        let (p, bytes) = base(&dir, 65536);
        let mut d = overlay(&p);
        d.write(8192, &[1; 4096]).unwrap();
        assert_eq!(read(&mut d, 8192, 4096), [1; 4096]);
        assert_eq!(read(&mut d, 4096, 4096), bytes[4096..8192]);
        assert_eq!(fs::read(&p).unwrap(), bytes);
        assert_eq!(d.memory(), 4096);
    }

    #[test]
    fn a_partial_write_merges_with_the_base() {
        let dir = TempDir::new();
        let (p, bytes) = base(&dir, 65536);
        let mut d = overlay(&p);
        d.write(4096 + 1024, &[9; 512]).unwrap();
        let mut want = bytes[4096..8192].to_vec();
        want[1024..1536].fill(9);
        assert_eq!(read(&mut d, 4096, 4096), want);
        assert_eq!(d.memory(), 4096);
        // A write across a block boundary sets the bits of both blocks.
        d.write(4096 - 512, &[5; 1024]).unwrap();
        let mut want = bytes[4096 - 512..4096 + 512].to_vec();
        want.fill(5);
        assert_eq!(read(&mut d, 4096 - 512, 1024), want);
        assert_eq!(d.memory(), 8192);
    }

    #[test]
    fn discard_and_write_zeroes_read_as_zeros() {
        let dir = TempDir::new();
        let (p, bytes) = base(&dir, 65536);
        let mut d = overlay(&p);
        d.write_zeroes(4096, 8192).unwrap();
        d.discard(512, 1024).unwrap();
        let mut want = bytes[..16384].to_vec();
        want[512..1536].fill(0);
        want[4096..12288].fill(0);
        assert_eq!(read(&mut d, 0, 16384), want);
        // The two whole blocks hold no buffer; the partial one does.
        assert_eq!(d.memory(), 4096);
        // A zeroed block written again holds a buffer, and its other sectors stay zeros.
        d.write(4096, &[3; 512]).unwrap();
        let got = read(&mut d, 4096, 4096);
        assert_eq!(got[..512], [3; 512]);
        assert!(got[512..].iter().all(|&b| b == 0));
        assert_eq!(d.memory(), 8192);
    }

    #[test]
    fn overlay_flags() {
        let dir = TempDir::new();
        let (p, _) = base(&dir, 4096);
        let mut d = overlay(&p);
        assert_eq!((d.flags(), d.persistent()), (14, false));
        d.flush().unwrap();
    }

    /// A base that counts its reads.
    struct Counting(FileDisk, Arc<std::sync::atomic::AtomicU32>);

    impl Disk for Counting {
        fn size(&self) -> u64 {
            self.0.size()
        }
        fn flags(&self) -> u32 {
            self.0.flags()
        }
        fn read(
            &mut self,
            off: u64,
            buf: &mut [u8],
            t: Ticket,
            done: &Arc<Completions>,
        ) -> io::Result<ReadDone> {
            self.1.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            self.0.read(off, buf, t, done)
        }
        fn write(&mut self, off: u64, data: &[u8]) -> io::Result<()> {
            self.0.write(off, data)
        }
    }

    #[test]
    fn a_read_the_overlay_covers_makes_no_base_read() {
        let dir = TempDir::new();
        let (p, bytes) = base(&dir, 65536);
        let n = Arc::new(std::sync::atomic::AtomicU32::new(0));
        let mut d = Overlay::new(Box::new(Counting(
            FileDisk::open(&p, true).unwrap(),
            n.clone(),
        )));
        let reads = || n.load(std::sync::atomic::Ordering::Relaxed);
        d.write(8192, &[1; 8192]).unwrap();
        d.write_zeroes(16384, 4096).unwrap();
        assert_eq!(read(&mut d, 8192, 8192), [1; 8192]);
        assert_eq!(read(&mut d, 16384, 4096), [0; 4096]);
        assert_eq!(reads(), 0);
        // One written and one unwritten sector: one base read of the whole range.
        d.write(1024, &[2; 512]).unwrap();
        let got = read(&mut d, 1024, 1024);
        assert_eq!(got[..512], [2; 512]);
        assert_eq!(got[512..], bytes[1536..2048]);
        assert_eq!(reads(), 1);
    }

    /// A base whose next read answers `Later` (buffer untouched); the retry answers `Now`.
    struct LaterOnce(FileDisk, bool);

    impl Disk for LaterOnce {
        fn size(&self) -> u64 {
            self.0.size()
        }
        fn flags(&self) -> u32 {
            self.0.flags()
        }
        fn read(
            &mut self,
            off: u64,
            buf: &mut [u8],
            t: Ticket,
            done: &Arc<Completions>,
        ) -> io::Result<ReadDone> {
            if std::mem::take(&mut self.1) {
                return Ok(ReadDone::Later);
            }
            self.0.read(off, buf, t, done)
        }
        fn write(&mut self, off: u64, data: &[u8]) -> io::Result<()> {
            self.0.write(off, data)
        }
    }

    #[test]
    fn a_later_base_answers_later_and_the_retry_has_the_writes_laid_over() {
        let dir = TempDir::new();
        let (p, bytes) = base(&dir, 65536);
        let mut d = Overlay::new(Box::new(LaterOnce(FileDisk::open(&p, true).unwrap(), true)));
        d.write(1024, &[7; 512]).unwrap();
        let mut buf = vec![0xee; 2048];
        let (t, c) = (Ticket(3), done());
        assert_eq!(d.read(0, &mut buf, t, &c).unwrap(), ReadDone::Later);
        // A write between the two calls shows in the retry.
        d.write(1536, &[8; 512]).unwrap();
        let mut buf = vec![0xee; 2048];
        assert_eq!(d.read(0, &mut buf, t, &c).unwrap(), ReadDone::Now);
        let mut want = bytes[..2048].to_vec();
        want[1024..1536].fill(7);
        want[1536..].fill(8);
        assert_eq!(buf, want);
    }

    #[test]
    fn a_write_across_three_blocks_keeps_each_byte_in_place() {
        let dir = TempDir::new();
        let (p, bytes) = base(&dir, 65536);
        let mut d = overlay(&p);
        let data: Vec<u8> = (0..8192).map(|i| (i * 13 + i / 256 + 5) as u8).collect();
        d.write(4096 - 1024, &data).unwrap();
        assert_eq!(read(&mut d, 4096 - 1024, 8192), data);
        let mut want = bytes[..16384].to_vec();
        want[3072..11264].copy_from_slice(&data);
        assert_eq!(read(&mut d, 0, 16384), want);
        assert_eq!(d.memory(), 12288);
    }

    #[test]
    fn zeroing_written_data_reads_zeros() {
        let dir = TempDir::new();
        let (p, bytes) = base(&dir, 65536);
        let mut d = overlay(&p);
        let data: Vec<u8> = (0..16384).map(|i| (i * 13 + i / 256 + 5) as u8).collect();
        d.write(0, &data).unwrap();
        // A whole written block, then part of another one.
        d.discard(4096, 4096).unwrap();
        d.write_zeroes(8192 + 512, 1024).unwrap();
        let mut want = data.clone();
        want[4096..8192].fill(0);
        want[8192 + 512..8192 + 1536].fill(0);
        assert_eq!(read(&mut d, 0, 16384), want);
        assert_eq!(read(&mut d, 16384, 4096), bytes[16384..20480]);
        assert_eq!(d.memory(), 12288);
    }

    /// Node's `identities.json`.
    fn nodes() -> serde_json::Value {
        serde_json::from_str(include_str!("snapshot/fixtures/identities.json")).unwrap()
    }

    /// `want` (a row of `identities.json`) with `<DIR>` the folder, equal to `got` but for the
    /// mtime digits that stand for `<NS>`.
    fn same_as_node(got: &DiskState, want: &serde_json::Value, dir: &TempDir) {
        let text = |k: &str| {
            want[k]
                .as_str()
                .map(|t| t.replace("<DIR>", &dir.0.display().to_string()))
        };
        let shaped = |got: &str, want: &str| {
            let (pre, post) = want.split_once("<NS>").unwrap_or((want, ""));
            let mid = got.strip_prefix(pre).and_then(|g| g.strip_suffix(post));
            if want.contains("<NS>") {
                mid.is_some_and(|m| !m.is_empty() && m.bytes().all(|b| b.is_ascii_digit()))
            } else {
                got == want
            }
        };
        assert!(shaped(&got.name, &text("name").unwrap()), "{}", got.name);
        assert!(
            shaped(&got.identity, &text("identity").unwrap()),
            "{} is not {}",
            got.identity,
            want["identity"]
        );
        assert_eq!(got.generation, want["gen"].as_u64().unwrap());
        match (&got.stamp, text("stamp")) {
            (Some(g), Some(w)) => assert!(shaped(g, &w), "{g} is not {w}"),
            (None, None) => {}
            (g, w) => panic!("stamp {g:?} is not {w:?}"),
        }
    }

    /// The disk Task 0 made: 1 MiB of zeros, a sidecar with Node's uid and generation 3.
    fn nodes_file(dir: &TempDir) -> PathBuf {
        let p = image(dir, "d.img", &vec![0; 1 << 20]);
        let uid = nodes()["fileDiskWritable"]["opened"]["identity"]
            .as_str()
            .unwrap()
            .split(' ')
            .nth(1)
            .unwrap()
            .trim_start_matches("uid=")
            .to_string();
        fs::write(
            dir.0.join("d.img.kwsnap"),
            format!("{{\"uid\":\"{uid}\",\"gen\":3}}\n"),
        )
        .unwrap();
        p
    }

    #[test]
    fn identities_equal_nodes() {
        let (dir, n) = (TempDir::new(), nodes());
        let p = nodes_file(&dir);
        let mut d = FileDisk::open(&p, false).unwrap();
        let w = &n["fileDiskWritable"];
        same_as_node(&d.snapshot_state().unwrap(), &w["opened"], &dir);
        same_as_node(&d.snapshot_seal().unwrap(), &w["sealed"], &dir);
        d.write(0, &[1; 512]).unwrap();
        same_as_node(&d.snapshot_state().unwrap(), &w["after one write"], &dir);
        same_as_node(&d.snapshot_seal().unwrap(), &w["sealed again"], &dir);
        assert_eq!(sidecar(&p), n["sidecarAfter"]);
        let st = d.snapshot_state().unwrap();
        let (_, mtime) = st.stamp.as_ref().unwrap().split_once(" mtime=").unwrap();
        assert!(!mtime.is_empty() && mtime.bytes().all(|b| b.is_ascii_digit()));
        assert!(st.stamp.unwrap().starts_with("size=1048576 mtime="));
        let ro = FileDisk::open(&p, true).unwrap();
        same_as_node(&ro.snapshot_state().unwrap(), &n["fileDiskReadOnly"], &dir);
        let ov = Overlay::new(Box::new(ro));
        same_as_node(&ov.snapshot_state().unwrap(), &n["overlayUnwritten"], &dir);
    }

    #[test]
    fn a_seal_makes_a_uid_and_the_next_write_starts_a_generation() {
        let dir = TempDir::new();
        let p = image(&dir, "d.img", &[0; 4096]);
        let mut d = FileDisk::open(&p, false).unwrap();
        assert!(
            d.snapshot_state()
                .unwrap()
                .identity
                .starts_with("file uid=- ")
        );
        let s = d.snapshot_seal().unwrap();
        let uid = s.identity.strip_prefix("file uid=").unwrap();
        let uid = uid.split(' ').next().unwrap();
        assert!(uid.len() == 32 && uid.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        assert_eq!(s.generation, 0);
        assert_eq!(sidecar(&p), serde_json::json!({"uid": uid, "gen": 0}));
        // The next write stores its generation before the data.
        drop(d);
        let mut d = FileDisk::with_io(Short::new(&p, 0), p.clone(), false).unwrap();
        assert!(d.write(0, &[1; 512]).is_err());
        assert_eq!(sidecar(&p), serde_json::json!({"uid": uid, "gen": 1}));
        assert_eq!(fs::read(&p).unwrap(), [0; 4096]);
    }

    #[test]
    fn a_touched_image_is_changed_by_another_program() {
        let dir = TempDir::new();
        let p = image(&dir, "d.img", &[0; 4096]);
        let d = FileDisk::open(&p, true).unwrap();
        let saved = d.snapshot_state().unwrap();
        let f = OpenOptions::new().write(true).open(&p).unwrap();
        let later =
            fs::metadata(&p).unwrap().modified().unwrap() + std::time::Duration::from_secs(1);
        f.set_modified(later).unwrap();
        let now = d.snapshot_state().unwrap();
        assert_ne!(now.stamp, saved.stamp);
        let why = crate::snapshot::disk_mismatch(&[saved], &[Ok(now)]).unwrap();
        assert!(
            why.contains(") was changed by another program after the snapshot ("),
            "{why}"
        );
    }

    /// A disk with no identity, as a base.
    struct Bare;

    impl Disk for Bare {
        fn size(&self) -> u64 {
            4096
        }
        fn flags(&self) -> u32 {
            F_RO
        }
        fn read(
            &mut self,
            _: u64,
            buf: &mut [u8],
            _: Ticket,
            _: &Arc<Completions>,
        ) -> io::Result<ReadDone> {
            buf.fill(0);
            Ok(ReadDone::Now)
        }
        fn write(&mut self, _: u64, _: &[u8]) -> io::Result<()> {
            Err(io::ErrorKind::Unsupported.into())
        }
    }

    #[test]
    fn a_written_overlay_refuses_with_nodes_text() {
        let dir = TempDir::new();
        let p = image(&dir, "d.img", &[0; 4096]);
        let mut ov = Overlay::new(Box::new(FileDisk::open(&p, true).unwrap()));
        let base = ov.snapshot_state().unwrap().name;
        ov.write(0, &[1; 512]).unwrap();
        assert_eq!(
            ov.snapshot_state(),
            Err(format!(
                "{base} keeps its writes in memory only, and a snapshot does not save them"
            ))
        );
        assert_eq!(ov.snapshot_seal(), ov.snapshot_state());
    }

    #[test]
    fn an_overlay_over_a_base_without_identity_refuses() {
        let ov = Overlay::new(Box::new(Bare));
        assert_eq!(
            ov.snapshot_state(),
            Err("its base image has no identity to check on restore".into())
        );
    }
}
