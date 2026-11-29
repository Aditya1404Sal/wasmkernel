// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The disks behind kwblk: the interface, the answers that come later, and file disks.

use std::collections::VecDeque;
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use crate::console::Control;

pub(crate) const SECTOR: u64 = 512;
pub(crate) const F_RO: u32 = 1;
pub(crate) const F_FLUSH: u32 = 2;
pub(crate) const F_DISCARD: u32 = 4;
pub(crate) const F_WRITE_ZEROES: u32 = 8;

#[allow(dead_code)] // for disks that log from their own threads; none does yet
pub(crate) type Log = Arc<dyn Fn(&str) + Send + Sync>;

/// Names a read that answered `Later`, for its answer through `Completions`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Ticket(pub u64);

// Not `Read`: it would shadow std::io::Read.
#[derive(Debug, PartialEq)]
pub(crate) enum ReadDone {
    Now,
    #[allow(dead_code)] // file disks always answer Now
    Later,
}

/// A kwblk disk: offsets and lengths are whole sectors inside `size()`; only a read may end later.
pub(crate) trait Disk: Send {
    /// Bytes, a multiple of 512.
    fn size(&self) -> u64;
    fn flags(&self) -> u32;
    /// Its flushes outlive the process ({sync}).
    #[allow(dead_code)] // read by {sync}, which this host does not have yet
    fn persistent(&self) -> bool {
        false
    }
    /// Later: the disk calls `done.ready(t)` when a retry can finish now, or `done.fail(t, why)`.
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

    fn lock(&self) -> MutexGuard<'_, VecDeque<(Ticket, Result<(), String>)>> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn push(&self, t: Ticket, r: Result<(), String>) {
        self.lock().push_back((t, r));
        self.control.wake_block();
    }

    #[allow(dead_code)] // called by disks that answer Later
    pub(crate) fn ready(&self, t: Ticket) {
        self.push(t, Ok(()));
    }

    #[allow(dead_code)] // called by disks that answer Later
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
}

/// A disk image file, read and written in place (Node's FileDisk).
pub(crate) struct FileDisk<F: Pio = File> {
    io: F,
    size: u64,
    read_only: bool,
    #[allow(dead_code)] // the image's name; nothing reads it yet
    path: PathBuf,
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
        Ok(FileDisk {
            io,
            size,
            read_only,
            path,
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
}
