// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! One WASI program (preview 1 and 0): its file and socket calls are requests to the guest's
//! kwwasi, the rest are answered here, as `js/core/wasi-program.ts` does.

use std::borrow::Cow;
use std::cell::UnsafeCell;
use std::collections::BTreeMap;
use std::fmt;
use std::marker::PhantomData;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::time::{Duration, Instant};

use wasmtime::{
    Caller, Config, Engine, ExternType, FuncType, Linker, Memory, MemoryType, Module, SharedMemory,
    Store, Trap, UpdateDeadline, Val, ValType,
};

use crate::mem::{Fault, GuestMem};

pub(crate) const WASI_PROTOCOL_VERSION: u32 = 3;
pub(crate) const OP_START: u32 = 1;
pub(crate) const OP_REPLY: u32 = 2;
pub(crate) const OP_EXIT: u32 = 3;
pub(crate) const OP_MODULE: u32 = 4;
pub(crate) const OP_DATA: u32 = 5;
pub(crate) const OP_END: u32 = 6;
pub(crate) const OP_THREAD: u32 = 7;
pub(crate) const R_READ: u32 = 16;
pub(crate) const R_PREAD: u32 = 17;
pub(crate) const R_WRITE: u32 = 18;
pub(crate) const R_PWRITE: u32 = 19;
pub(crate) const R_SEEK: u32 = 20;
pub(crate) const R_CLOSE: u32 = 21;
pub(crate) const R_FSTAT: u32 = 22;
pub(crate) const R_FDSTAT: u32 = 23;
pub(crate) const R_SETFL: u32 = 24;
pub(crate) const R_OPENAT: u32 = 25;
pub(crate) const R_STATAT: u32 = 26;
pub(crate) const R_READDIR: u32 = 27;
pub(crate) const R_MKDIRAT: u32 = 28;
pub(crate) const R_UNLINKAT: u32 = 29;
pub(crate) const R_RENAMEAT: u32 = 30;
pub(crate) const R_READLINKAT: u32 = 31;
pub(crate) const R_SYMLINKAT: u32 = 32;
pub(crate) const R_FTRUNCATE: u32 = 33;
pub(crate) const R_FSYNC: u32 = 34;
pub(crate) const R_UTIMENS: u32 = 35;
pub(crate) const R_LINKAT: u32 = 36;
pub(crate) const R_POLL: u32 = 37;
pub(crate) const R_RENUMBER: u32 = 38;
pub(crate) const R_ACCEPT: u32 = 39;
pub(crate) const R_RECV: u32 = 40;
pub(crate) const R_SEND: u32 = 41;
pub(crate) const R_SHUTDOWN: u32 = 42;
pub(crate) const R_SPAWN: u32 = 43;
pub(crate) const R_ALLOCATE: u32 = 44;
/// The most one read or write asks of kwwasi.
pub(crate) const MAX_IO: usize = 1 << 20;

/// kwwasi's REPLY: the Linux errno (0 for none) and the result.
pub(crate) struct Reply {
    pub err: u32,
    pub data: Vec<u8>,
}

/// The program was killed (its connection ended).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Killed;

impl fmt::Display for Killed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the program was killed")
    }
}

impl std::error::Error for Killed {}

/// The program's way to kwwasi.
pub(crate) trait Link: Send {
    /// One request (the payload is `req` then `tail`) and its reply.
    fn call(&mut self, op: u32, req: &[u8], tail: &[&[u8]]) -> Result<Reply, Killed>;
    /// Sleeps `d`; ends early on a kill.
    fn sleep(&mut self, d: Duration) -> Result<(), Killed>;
    fn log(&self, line: &str);
}

/// A WASI errno (the ones this file makes itself).
const EBADF: i32 = 8;
const EFAULT: i32 = crate::mem::EFAULT;
const EINVAL: i32 = 28;
const EIO: i32 = 29;
const ENAMETOOLONG: i32 = 37;
const ENOENT: i32 = 44;
const ENOSYS: i32 = 52;

/// Iovecs or subscriptions in one call (Linux's UIO_MAXIOV).
const MAX_ENTRIES: u32 = 1024;
/// The longest path a request carries (kwwasi's MAX_FRAME).
const MAX_PATH: u64 = 64 << 20;
const CLOCK_BEST: Duration = Duration::from_secs(10);

// Linux open and at flags (asm-generic), as they cross the connection.
const O_WRONLY: u32 = 0x1;
const O_RDWR: u32 = 0x2;
const O_CREAT: u32 = 0x40;
const O_EXCL: u32 = 0x80;
const O_TRUNC: u32 = 0x200;
const O_APPEND: u32 = 0x400;
const O_NONBLOCK: u32 = 0x800;
const O_DSYNC: u32 = 0x1000;
const O_SYNC: u32 = 0x10_1000;
const O_DIRECTORY: u32 = 0x1_0000;
const O_NOFOLLOW: u32 = 0x2_0000;
const AT_SYMLINK_NOFOLLOW: u32 = 0x100;
const AT_REMOVEDIR: u32 = 0x200;
const AT_SYMLINK_FOLLOW: u32 = 0x400;

const RIGHTS_ALL: u64 = (1 << 30) - 1;
const RIGHT_FD_READ: u64 = 1 << 1;
const RIGHT_FD_SEEK: u64 = 1 << 2;
const RIGHT_FD_TELL: u64 = 1 << 5;
const RIGHT_FD_WRITE: u64 = 1 << 6;
/// fd_read, fd_fdstat_set_flags, fd_write, fd_filestat_get, poll_fd_readwrite, sock_shutdown, sock_accept.
const RIGHTS_SOCKET: u64 =
    (1 << 1) | (1 << 3) | (1 << 6) | (1 << 21) | (1 << 27) | (1 << 28) | (1 << 29);
const FT_UNKNOWN: u8 = 0;
const FT_BLOCK: u8 = 1;
const FT_CHAR: u8 = 2;
const FT_DIR: u8 = 3;
const FT_REG: u8 = 4;
const FT_SOCK_DGRAM: u8 = 5;
const FT_SOCK: u8 = 6;
const FT_LINK: u8 = 7;

pub(crate) const WASI_MODULES: [&str; 2] = ["wasi_snapshot_preview1", "wasi_unstable"];

/// Linux errno (asm-generic) to WASI errno, sorted by Linux's; Node's LINUX_TO_WASI.
const LINUX_TO_WASI: &[(u32, u16)] = &[
    (1, 63),
    (2, 44),
    (3, 71),
    (4, 27),
    (5, 29),
    (6, 60),
    (7, 1),
    (8, 45),
    (9, 8),
    (10, 12),
    (11, 6),
    (12, 48),
    (13, 2),
    (14, 21),
    (16, 10),
    (17, 20),
    (18, 75),
    (19, 43),
    (20, 54),
    (21, 31),
    (22, 28),
    (23, 41),
    (24, 33),
    (25, 59),
    (26, 74),
    (27, 22),
    (28, 51),
    (29, 70),
    (30, 69),
    (31, 34),
    (32, 64),
    (33, 18),
    (34, 68),
    (35, 16),
    (36, 37),
    (37, 46),
    (38, 52),
    (39, 55),
    (40, 32),
    (42, 49),
    (43, 24),
    (61, 29),
    (67, 47),
    (71, 65),
    (72, 36),
    (74, 9),
    (75, 61),
    (84, 25),
    (88, 57),
    (89, 17),
    (90, 35),
    (91, 67),
    (92, 50),
    (93, 66),
    (94, 58),
    (95, 58),
    (97, 5),
    (98, 3),
    (99, 4),
    (100, 38),
    (101, 40),
    (102, 39),
    (103, 13),
    (104, 15),
    (105, 42),
    (106, 30),
    (107, 53),
    (110, 73),
    (111, 14),
    (112, 23),
    (113, 23),
    (114, 7),
    (115, 26),
    (116, 72),
    (122, 19),
    (125, 11),
    (130, 62),
    (131, 56),
];

/// A Linux errno as WASI's; EIO for one with no counterpart.
pub(crate) fn wasi_errno(linux: u32) -> u16 {
    LINUX_TO_WASI
        .binary_search_by_key(&linux, |e| e.0)
        .map_or(EIO as u16, |i| LINUX_TO_WASI[i].1)
}

/// The most a reply to `req` (op `op`) may carry.
pub(crate) fn reply_limit(op: u32, req: &[u8]) -> usize {
    let word = |at: usize| {
        req.get(at..at + 4)
            .map_or(0, |b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as usize)
    };
    match op {
        R_READ | R_PREAD | R_RECV | R_READDIR => word(4) + 64,
        // The request carries no length: a link target is at most PATH_MAX.
        R_READLINKAT => 4096 + 64,
        R_POLL => 64 + 32 * word(4),
        _ => 4096,
    }
}

/// The host's monotonic clock (ns from this process's origin) at `at`.
pub(crate) fn host_ns(at: Instant) -> i128 {
    static ORIGIN: OnceLock<Instant> = OnceLock::new();
    let origin = *ORIGIN.get_or_init(Instant::now);
    if at >= origin {
        at.duration_since(origin).as_nanos() as i128
    } else {
        -(origin.duration_since(at).as_nanos() as i128)
    }
}

/// The guest's monotonic and realtime clocks as offsets (ns) from the host's monotonic clock.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ProgramClock {
    pub mono: i128,
    pub real: i128,
}

/// kwwasi read the guest's clocks just before START, so they lag by the delivery; the largest
/// offset seen within 10 s is the nearest (Node's programClock).
pub(crate) fn program_clock(
    best: &mut Option<(i128, Instant)>,
    real_ns: u64,
    mono_ns: u64,
    host: Instant,
) -> ProgramClock {
    let sample = i128::from(mono_ns) - host_ns(host);
    let mut offset = sample;
    match *best {
        Some((o, at)) if host.saturating_duration_since(at) < CLOCK_BEST && o > sample => {
            offset = o
        }
        _ => *best = Some((sample, host)),
    }
    ProgramClock {
        mono: offset,
        real: offset + i128::from(real_ns) - i128::from(mono_ns),
    }
}

/// What START brings (each wasi-threads thread gets the same).
#[derive(Clone)]
pub(crate) struct ProgramStart {
    pub name: String,
    pub args: Vec<Vec<u8>>,
    pub env: Vec<Vec<u8>>,
    pub preopens: Vec<(u32, Vec<u8>)>,
    pub clock: ProgramClock,
}

/// A program's Store data.
pub(crate) struct ProgState {
    link: Box<dyn Link>,
    args: Vec<Vec<u8>>,
    env: Vec<Vec<u8>>,
    preopens: BTreeMap<u32, Vec<u8>>,
    clock: ProgramClock,
    memory: Option<Memory>,
    /// A wasi-threads program's env.memory, and its threads' CPU time (clock 2).
    shared: Option<SharedMemory>,
    cpu: Option<Arc<ProgramCpu>>,
    /// This thread's CPU time when its run began: clocks 2 and 3 count from it (Node's `cpu0`).
    cpu0: u64,
    kill: Arc<AtomicBool>,
}

impl ProgState {
    pub(crate) fn new(
        link: Box<dyn Link>,
        start: ProgramStart,
        kill: Arc<AtomicBool>,
    ) -> ProgState {
        ProgState {
            link,
            args: start.args,
            env: start.env,
            preopens: start.preopens.into_iter().collect(),
            clock: start.clock,
            memory: None,
            shared: None,
            cpu: None,
            cpu0: 0,
            kill,
        }
    }

    /// A thread of a wasi-threads program: `memory` is its env.memory.
    pub(crate) fn with_shared(mut self, memory: SharedMemory, cpu: Arc<ProgramCpu>) -> ProgState {
        self.shared = Some(memory);
        self.cpu = Some(cpu);
        self
    }

    /// One request; the reply's result, or its errno as WASI's.
    fn ask(&mut self, op: u32, req: Enc, tail: &[&[u8]]) -> Res<Vec<u8>> {
        let r = self.link.call(op, &req.0, tail)?;
        if r.err != 0 {
            return Err(Fail::Errno(i32::from(wasi_errno(r.err))));
        }
        Ok(r.data)
    }

    /// This thread's CPU time since its run began.
    fn thread_cpu(&self) -> Option<u64> {
        thread_cpu_ns().map(|t| t.saturating_sub(self.cpu0))
    }

    /// Clock `id` in ns; None for one WASI does not define.
    fn now(&self, id: u32) -> Option<u64> {
        let host = host_ns(Instant::now());
        let clamp = |v: i128| u64::try_from(v).unwrap_or(0);
        match id {
            0 => Some(clamp(host + self.clock.real)),
            1 => Some(clamp(host + self.clock.mono)),
            2 => match &self.cpu {
                Some(cpu) => Some(cpu.total()),
                None => self.thread_cpu(),
            },
            3 => self.thread_cpu(),
            _ => None,
        }
    }
}

/// How a program ended.
#[derive(Debug, PartialEq)]
pub(crate) enum Ending {
    Exit(u32),
    /// A wasi-threads thread's `wasi_thread_start` returned; the program goes on.
    Returned,
    Trap(String),
    Killed,
    /// It never ran: instantiation failed (Node's EXIT 126 with this text).
    Refused(String),
}

/// `proc_exit`, as the error that ends the call stack.
#[derive(Debug)]
struct ProcExit(u32);

impl fmt::Display for ProcExit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "proc_exit({})", self.0)
    }
}

impl std::error::Error for ProcExit {}

/// Why a call ended without a result: a WASI errno, or the program was killed.
enum Fail {
    Errno(i32),
    Killed,
}

impl From<Fault> for Fail {
    fn from(_: Fault) -> Fail {
        Fail::Errno(EFAULT)
    }
}

impl From<Killed> for Fail {
    fn from(_: Killed) -> Fail {
        Fail::Killed
    }
}

type Res<T = ()> = Result<T, Fail>;

fn fail<T>(errno: i32) -> Res<T> {
    Err(Fail::Errno(errno))
}

/// The calling thread's CPU time in ns.
fn thread_cpu_ns() -> Option<u64> {
    clock_ns(libc::CLOCK_THREAD_CPUTIME_ID)
}

/// Clock `id` in ns.
fn clock_ns(id: libc::clockid_t) -> Option<u64> {
    let mut ts = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: `ts` is a valid timespec for clock_gettime to fill.
    let rc = unsafe { libc::clock_gettime(id, &mut ts) };
    if rc != 0 {
        return None;
    }
    Some(ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64)
}

/// A thread's CPU clock, which the program's other threads read while it lives.
#[derive(Clone, Copy)]
struct ThreadClock(
    #[cfg(target_os = "macos")] libc::mach_port_t,
    #[cfg(not(target_os = "macos"))] libc::clockid_t,
);

impl ThreadClock {
    /// The calling thread's.
    #[cfg(target_os = "macos")]
    fn current() -> Option<ThreadClock> {
        // SAFETY: pthread_self names the calling thread, which is alive; the port is its own.
        let port = unsafe { libc::pthread_mach_thread_np(libc::pthread_self()) };
        (port != 0).then_some(ThreadClock(port))
    }

    #[cfg(not(target_os = "macos"))]
    fn current() -> Option<ThreadClock> {
        let mut id: libc::clockid_t = 0;
        // SAFETY: pthread_self names the calling thread, which is alive; `id` is a valid place.
        let rc = unsafe { libc::pthread_getcpuclockid(libc::pthread_self(), &mut id) };
        (rc == 0).then_some(ThreadClock(id))
    }

    /// The thread's CPU time in ns (user and system); only while it lives.
    #[cfg(target_os = "macos")]
    fn ns(self) -> Option<u64> {
        let zero = libc::time_value_t {
            seconds: 0,
            microseconds: 0,
        };
        let mut info = libc::thread_basic_info {
            user_time: zero,
            system_time: zero,
            cpu_usage: 0,
            policy: 0,
            run_state: 0,
            flags: 0,
            suspend_count: 0,
            sleep_time: 0,
        };
        let mut count = libc::THREAD_BASIC_INFO_COUNT;
        // SAFETY: `info` holds THREAD_BASIC_INFO_COUNT words, as `count` says; the port is a live thread's.
        let rc = unsafe {
            libc::thread_info(
                self.0,
                libc::THREAD_BASIC_INFO as libc::thread_flavor_t,
                (&raw mut info).cast(),
                &mut count,
            )
        };
        if rc != 0 {
            return None;
        }
        let us = |t: libc::time_value_t| {
            u64::try_from(t.seconds).unwrap_or(0) * 1_000_000
                + u64::try_from(t.microseconds).unwrap_or(0)
        };
        Some((us(info.user_time) + us(info.system_time)) * 1000)
    }

    #[cfg(not(target_os = "macos"))]
    fn ns(self) -> Option<u64> {
        clock_ns(self.0)
    }
}

#[derive(Default)]
struct CpuState {
    /// Each live member: its id, its thread's clock, and that clock when it joined.
    live: Vec<(u64, ThreadClock, u64)>,
    ended: u64,
    next: u64,
    last: u64,
}

/// A threaded program's CPU time (clock 2): its live threads' clocks and the time of those that
/// ended. A waiting thread adds nothing.
#[derive(Default)]
pub(crate) struct ProgramCpu(Mutex<CpuState>);

impl ProgramCpu {
    fn state(&self) -> std::sync::MutexGuard<'_, CpuState> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Counts the calling thread from now until the member is dropped (on this thread).
    pub(crate) fn join(self: &Arc<Self>) -> CpuMember {
        let mut g = self.state();
        g.next += 1;
        let id = g.next;
        if let Some(c) = ThreadClock::current() {
            g.live.push((id, c, c.ns().unwrap_or(0)));
        }
        CpuMember {
            cpu: self.clone(),
            id,
            _here: PhantomData,
        }
    }

    /// The sum, never less than one read before.
    fn total(&self) -> u64 {
        let mut g = self.state();
        let live: u64 = g
            .live
            .iter()
            .filter_map(|(_, c, base)| c.ns().map(|t| t.saturating_sub(*base)))
            .sum();
        g.last = g.last.max(g.ended + live);
        g.last
    }
}

/// A thread's place in its program's CPU time; dropped on that thread, it keeps its total.
pub(crate) struct CpuMember {
    cpu: Arc<ProgramCpu>,
    id: u64,
    _here: PhantomData<*const ()>,
}

impl Drop for CpuMember {
    fn drop(&mut self) {
        let mut g = self.cpu.state();
        if let Some(i) = g.live.iter().position(|e| e.0 == self.id) {
            let (_, c, base) = g.live.remove(i);
            g.ended += c.ns().unwrap_or(0).saturating_sub(base);
        }
    }
}

/// A program's memory as an import sees it: its own, in place, or a shared one, by copies (the
/// program's other threads may write it at any time).
enum PMem<'a> {
    Own(GuestMem<'a>),
    Shared(SharedMemory),
}

/// The bytes of a shared memory at `addr`; a Fault outside its current size.
fn shared_cells(m: &SharedMemory, addr: u64, len: u64) -> Result<&[UnsafeCell<u8>], Fault> {
    let d = m.data();
    let end = addr.checked_add(len).ok_or(Fault)?;
    if end > d.len() as u64 {
        return Err(Fault);
    }
    Ok(&d[addr as usize..end as usize])
}

/// A copy of shared bytes.
fn copy_out(cells: &[UnsafeCell<u8>]) -> Vec<u8> {
    let mut v = vec![0u8; cells.len()];
    // SAFETY: `cells` is in the shared memory, mapped for its life; a write by the program's own
    // threads meanwhile changes only the copied bytes (wasmtime's wiggle copies shared memory alike).
    unsafe {
        std::ptr::copy_nonoverlapping(UnsafeCell::raw_get(cells.as_ptr()), v.as_mut_ptr(), v.len())
    };
    v
}

/// Writes `src` over shared bytes of its length.
fn copy_in(cells: &[UnsafeCell<u8>], src: &[u8]) {
    let n = cells.len().min(src.len());
    // SAFETY: as copy_out's; `n` bytes are within both.
    unsafe { std::ptr::copy_nonoverlapping(src.as_ptr(), UnsafeCell::raw_get(cells.as_ptr()), n) };
}

impl PMem<'_> {
    fn check(&self, addr: u64, len: u64) -> Result<(), Fault> {
        match self {
            PMem::Own(g) => g.get(addr, len).map(|_| ()),
            PMem::Shared(m) => shared_cells(m, addr, len).map(|_| ()),
        }
    }

    fn read(&self, addr: u64, len: u64) -> Result<Cow<'_, [u8]>, Fault> {
        match self {
            PMem::Own(g) => Ok(Cow::Borrowed(g.get(addr, len)?)),
            PMem::Shared(m) => Ok(Cow::Owned(copy_out(shared_cells(m, addr, len)?))),
        }
    }

    fn write(&mut self, addr: u64, b: &[u8]) -> Result<(), Fault> {
        match self {
            PMem::Own(g) => g.get_mut(addr, b.len() as u64)?.copy_from_slice(b),
            PMem::Shared(m) => copy_in(shared_cells(m, addr, b.len() as u64)?, b),
        }
        Ok(())
    }

    fn read_u32(&self, addr: u64) -> Result<u32, Fault> {
        let b = self.read(addr, 4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn read_u64(&self, addr: u64) -> Result<u64, Fault> {
        let b = self.read(addr, 8)?;
        Ok(u64::from_le_bytes(b[..8].try_into().unwrap_or([0; 8])))
    }

    fn write_u32(&mut self, addr: u64, v: u32) -> Result<(), Fault> {
        self.write(addr, &v.to_le_bytes())
    }

    fn write_u64(&mut self, addr: u64, v: u64) -> Result<(), Fault> {
        self.write(addr, &v.to_le_bytes())
    }
}

/// Little-endian request builder (Node's Enc without the frame header).
struct Enc(Vec<u8>);

impl Enc {
    fn new() -> Enc {
        Enc(Vec::new())
    }
    fn u32(mut self, v: u32) -> Enc {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    fn u64(mut self, v: u64) -> Enc {
        self.0.extend_from_slice(&v.to_le_bytes());
        self
    }
    fn bytes(mut self, b: &[u8]) -> Enc {
        self.0.extend_from_slice(b);
        self
    }
    fn str(self, b: &[u8]) -> Enc {
        self.u32(b.len() as u32).bytes(b)
    }
}

fn data_u32(d: &[u8]) -> Res<u32> {
    d.get(..4)
        .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
        .ok_or(Fail::Errno(EIO))
}

fn data_u64(d: &[u8]) -> Res<u64> {
    d.get(..8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap_or([0; 8])))
        .ok_or(Fail::Errno(EIO))
}

fn path(m: &PMem, ptr: u32, len: u32) -> Res<Vec<u8>> {
    if u64::from(len) > MAX_PATH {
        return fail(ENAMETOOLONG);
    }
    Ok(m.read(ptr.into(), len.into())?.into_owned())
}

/// The (pointer, length) of each iovec, every buffer checked.
fn iovecs(m: &PMem, iovs: u32, n: u32) -> Res<Vec<(u32, u32)>> {
    if n > MAX_ENTRIES {
        return fail(EINVAL);
    }
    let mut list = Vec::with_capacity(n as usize);
    for i in 0..u64::from(n) {
        let at = u64::from(iovs) + 8 * i;
        let (p, l) = (m.read_u32(at)?, m.read_u32(at + 4)?);
        if l > 0 {
            m.check(p.into(), l.into())?;
        }
        list.push((p, l));
    }
    Ok(list)
}

/// Spreads `data` over the iovecs; the bytes placed.
fn scatter(m: &mut PMem, iovs: &[(u32, u32)], data: &[u8]) -> Res<u32> {
    let mut at = 0;
    for &(p, l) in iovs {
        if at >= data.len() {
            break;
        }
        let take = (l as usize).min(data.len() - at);
        m.write(p.into(), &data[at..at + take])?;
        at += take;
    }
    Ok(at as u32)
}

fn file_type(mode: u32) -> u8 {
    match mode & 0o170000 {
        0o060000 => FT_BLOCK,
        0o020000 => FT_CHAR,
        0o040000 => FT_DIR,
        0o100000 => FT_REG,
        0o140000 => FT_SOCK,
        0o120000 => FT_LINK,
        _ => FT_UNKNOWN,
    }
}

fn read(
    m: &mut PMem,
    st: &mut ProgState,
    (fd, iovs, n, nread): (u32, u32, u32, u32),
    offset: Option<u64>,
) -> Res {
    let v = iovecs(m, iovs, n)?;
    m.check(nread.into(), 4)?;
    let room = v.iter().map(|x| x.1 as usize).sum::<usize>().min(MAX_IO);
    let mut req = Enc::new().u32(fd).u32(room as u32);
    let mut op = R_READ;
    if let Some(o) = offset {
        req = req.u64(o);
        op = R_PREAD;
    }
    let data = st.ask(op, req, &[])?;
    let placed = scatter(m, &v, &data)?;
    Ok(m.write_u32(nread.into(), placed)?)
}

/// sock_recv: riflags 1 RECV_PEEK, 2 RECV_WAITALL; roflags 1 RECV_DATA_TRUNCATED.
fn recv(m: &mut PMem, st: &mut ProgState, a: [u32; 6]) -> Res {
    let [fd, iovs, n, riflags, nread, roflags] = a;
    if riflags & !3 != 0 {
        return fail(EINVAL);
    }
    let v = iovecs(m, iovs, n)?;
    m.check(nread.into(), 4)?;
    m.check(roflags.into(), 2)?;
    let room = v.iter().map(|x| x.1 as usize).sum::<usize>().min(MAX_IO);
    let data = st.ask(
        R_RECV,
        Enc::new().u32(fd).u32(room as u32).u32(riflags),
        &[],
    )?;
    let flags = data_u32(&data)?;
    let placed = scatter(m, &v, &data[4..])?;
    m.write_u32(nread.into(), placed)?;
    m.write(roflags.into(), &((flags & 1) as u16).to_le_bytes())?;
    Ok(())
}

/// fd_write, fd_pwrite (`offset`) and sock_send (`send`, siflags 0).
fn write(
    m: &mut PMem,
    st: &mut ProgState,
    (fd, iovs, n, nwritten): (u32, u32, u32, u32),
    offset: Option<u64>,
    send: bool,
) -> Res {
    let v = iovecs(m, iovs, n)?;
    m.check(nwritten.into(), 4)?;
    let mut req = Enc::new().u32(fd);
    if let Some(o) = offset {
        req = req.u64(o);
    }
    if send {
        req = req.u32(0);
    }
    let op = if send {
        R_SEND
    } else if offset.is_some() {
        R_PWRITE
    } else {
        R_WRITE
    };
    let data = {
        let mut total = 0usize;
        let mut bufs: Vec<Cow<[u8]>> = Vec::new();
        for &(p, l) in &v {
            let take = (l as usize).min(MAX_IO - total);
            bufs.push(m.read(p.into(), take as u64)?);
            total += take;
            if total >= MAX_IO {
                break;
            }
        }
        let tail: Vec<&[u8]> = bufs.iter().map(|b| &**b).collect();
        st.ask(op, req, &tail)?
    };
    let written = data_u32(&data)?;
    Ok(m.write_u32(nwritten.into(), written)?)
}

/// A filestat from a Linux stat reply: preview 1's 64 bytes (u64 nlink), or preview 0's 56
/// (a u32 nlink at 20, the rest 8 bytes earlier).
fn put_filestat(m: &mut PMem, out: u32, data: &[u8], p0: bool) -> Res {
    if data.len() < 60 {
        return fail(EIO);
    }
    let q = |i: usize| data[i * 8..i * 8 + 8].to_vec();
    let mode = data_u32(&data[56..])?;
    let mut b = vec![0u8; if p0 { 56 } else { 64 }];
    b[..8].copy_from_slice(&q(0));
    b[8..16].copy_from_slice(&q(1));
    b[16] = file_type(mode);
    let mut at = 24;
    if p0 {
        let nlink = u64::from_le_bytes(q(2).try_into().unwrap_or([0; 8]));
        b[20..24].copy_from_slice(&(nlink.min(u64::from(u32::MAX)) as u32).to_le_bytes());
    } else {
        b[24..32].copy_from_slice(&q(2));
        at = 32;
    }
    for (i, src) in [3, 4, 5, 6].into_iter().enumerate() {
        b[at + 8 * i..at + 8 * i + 8].copy_from_slice(&q(src));
    }
    m.write(out.into(), &b)?;
    Ok(())
}

fn stat(m: &mut PMem, st: &mut ProgState, op: u32, req: Enc, out: u32, p0: bool) -> Res {
    m.check(out.into(), if p0 { 56 } else { 64 })?;
    let data = st.ask(op, req, &[])?;
    put_filestat(m, out, &data, p0)
}

fn simple(st: &mut ProgState, op: u32, req: Enc) -> Res {
    st.ask(op, req, &[]).map(|_| ())
}

/// A request whose result is a u32 or u64 to store at `out`.
fn scalar(m: &mut PMem, st: &mut ProgState, op: u32, req: Enc, out: u32, wide: bool) -> Res {
    m.check(out.into(), if wide { 8 } else { 4 })?;
    let data = st.ask(op, req, &[])?;
    if wide {
        m.write_u64(out.into(), data_u64(&data)?)?;
    } else {
        m.write_u32(out.into(), data_u32(&data)?)?;
    }
    Ok(())
}

/// A request whose result is bytes for the program's buffer (at most `len`; `used` gets the count).
fn into_buf(
    m: &mut PMem,
    st: &mut ProgState,
    op: u32,
    req: Enc,
    (buf, len, used): (u32, u32, u32),
) -> Res {
    m.check(buf.into(), len.into())?;
    m.check(used.into(), 4)?;
    let data = st.ask(op, req, &[])?;
    let n = (len as usize).min(data.len());
    m.write(buf.into(), &data[..n])?;
    Ok(m.write_u32(used.into(), n as u32)?)
}

/// fstflags: 1 ATIM, 2 ATIM_NOW, 4 MTIM, 8 MTIM_NOW; the times are -1 for now, -2 to omit.
fn times(atim: u64, mtim: u64, flags: u32) -> (u64, u64) {
    let pick = |now: u32, set: u32, v: u64| {
        if flags & now != 0 {
            -1i64 as u64
        } else if flags & set != 0 {
            v
        } else {
            -2i64 as u64
        }
    };
    (pick(2, 1, atim), pick(8, 4, mtim))
}

fn fd_seek(m: &mut PMem, st: &mut ProgState, fd: u32, off: u64, whence: u32, out: u32) -> Res {
    if whence > 2 {
        return fail(EINVAL);
    }
    scalar(
        m,
        st,
        R_SEEK,
        Enc::new().u32(fd).u32(whence).u64(off),
        out,
        true,
    )
}

fn fd_close(st: &mut ProgState, fd: u32) -> Res {
    simple(st, R_CLOSE, Enc::new().u32(fd))?;
    st.preopens.remove(&fd);
    Ok(())
}

fn fd_renumber(st: &mut ProgState, from: u32, to: u32) -> Res {
    simple(st, R_RENUMBER, Enc::new().u32(from).u32(to))?;
    if from != to {
        let p = st.preopens.remove(&from);
        st.preopens.remove(&to);
        if let Some(p) = p {
            st.preopens.insert(to, p);
        }
    }
    Ok(())
}

fn fd_fdstat_get(m: &mut PMem, st: &mut ProgState, fd: u32, out: u32) -> Res {
    m.check(out.into(), 24)?;
    let d = st.ask(R_FDSTAT, Enc::new().u32(fd), &[])?;
    let (mode, fl, tty, sotype) = (
        data_u32(&d)?,
        data_u32(d.get(4..).unwrap_or(&[]))?,
        data_u32(d.get(8..).unwrap_or(&[]))?,
        data_u32(d.get(12..).unwrap_or(&[]))?,
    );
    let mut flags = 0u16;
    if fl & O_APPEND != 0 {
        flags |= 1;
    }
    if fl & O_DSYNC != 0 {
        flags |= 2;
    }
    if fl & O_NONBLOCK != 0 {
        flags |= 4;
    }
    if fl & O_SYNC == O_SYNC {
        flags |= 16;
    }
    let ty = file_type(mode);
    let sock = ty == FT_SOCK;
    // isatty() in wasi-libc: a character device without seek and tell rights.
    let base = if sock {
        RIGHTS_SOCKET
    } else if tty != 0 {
        RIGHTS_ALL & !(RIGHT_FD_SEEK | RIGHT_FD_TELL)
    } else {
        RIGHTS_ALL
    };
    let mut b = [0u8; 24];
    b[0] = if sock && sotype == 2 {
        FT_SOCK_DGRAM
    } else {
        ty
    };
    b[2..4].copy_from_slice(&flags.to_le_bytes());
    b[8..16].copy_from_slice(&base.to_le_bytes());
    b[16..24].copy_from_slice(&(if sock { RIGHTS_SOCKET } else { RIGHTS_ALL }).to_le_bytes());
    m.write(out.into(), &b)?;
    Ok(())
}

/// fdflags: 1 APPEND, 2 DSYNC, 4 NONBLOCK, 8 RSYNC, 16 SYNC.
fn fd_fdstat_set_flags(st: &mut ProgState, fd: u32, flags: u32) -> Res {
    if flags & !31 != 0 {
        return fail(EINVAL);
    }
    let fl = (if flags & 1 != 0 { O_APPEND } else { 0 })
        | (if flags & 4 != 0 { O_NONBLOCK } else { 0 })
        | (if flags & 24 != 0 {
            O_SYNC
        } else if flags & 2 != 0 {
            O_DSYNC
        } else {
            0
        });
    simple(st, R_SETFL, Enc::new().u32(fd).u32(fl))
}

#[allow(clippy::too_many_arguments)]
fn path_open(
    m: &mut PMem,
    st: &mut ProgState,
    a: [u32; 5],
    base: u64,
    fdflags: u32,
    out: u32,
) -> Res {
    let [dirfd, lookup, ptr, plen, oflags] = a;
    let mut fl = 0;
    if oflags & 2 != 0 {
        fl |= O_DIRECTORY;
    } else if base & RIGHT_FD_WRITE != 0 {
        fl |= if base & RIGHT_FD_READ != 0 {
            O_RDWR
        } else {
            O_WRONLY
        };
    }
    for (bit, flag) in [(1, O_CREAT), (4, O_EXCL), (8, O_TRUNC)] {
        if oflags & bit != 0 {
            fl |= flag;
        }
    }
    if fdflags & 1 != 0 {
        fl |= O_APPEND;
    }
    if fdflags & 2 != 0 {
        fl |= O_DSYNC;
    }
    if fdflags & 4 != 0 {
        fl |= O_NONBLOCK;
    }
    if fdflags & 24 != 0 {
        fl |= O_SYNC;
    }
    if lookup & 1 == 0 {
        fl |= O_NOFOLLOW;
    }
    let p = path(m, ptr, plen)?;
    scalar(
        m,
        st,
        R_OPENAT,
        Enc::new().u32(dirfd).u32(fl).bytes(&p),
        out,
        false,
    )
}

fn nofollow(lookup: u32) -> u32 {
    if lookup & 1 != 0 {
        0
    } else {
        AT_SYMLINK_NOFOLLOW
    }
}

fn path_filestat_set_times(
    m: &mut PMem,
    st: &mut ProgState,
    (fd, lookup, ptr, plen): (u32, u32, u32, u32),
    (atim, mtim, flags): (u64, u64, u32),
) -> Res {
    let (a, mt) = times(atim, mtim, flags);
    let p = path(m, ptr, plen)?;
    if p.is_empty() {
        return fail(ENOENT);
    }
    simple(
        st,
        R_UTIMENS,
        Enc::new()
            .u32(fd)
            .u32(nofollow(lookup))
            .u64(a)
            .u64(mt)
            .bytes(&p),
    )
}

fn path_rename(m: &mut PMem, st: &mut ProgState, a: [u32; 6]) -> Res {
    let [fd, old, olen, nfd, new, nlen] = a;
    let (o, n) = (path(m, old, olen)?, path(m, new, nlen)?);
    simple(st, R_RENAMEAT, Enc::new().u32(fd).u32(nfd).str(&o).str(&n))
}

fn path_link(m: &mut PMem, st: &mut ProgState, a: [u32; 7]) -> Res {
    let [fd, lookup, old, olen, nfd, new, nlen] = a;
    let (o, n) = (path(m, old, olen)?, path(m, new, nlen)?);
    let follow = if lookup & 1 != 0 {
        AT_SYMLINK_FOLLOW
    } else {
        0
    };
    simple(
        st,
        R_LINKAT,
        Enc::new().u32(fd).u32(nfd).u32(follow).str(&o).str(&n),
    )
}

fn path_symlink(m: &mut PMem, st: &mut ProgState, a: [u32; 5]) -> Res {
    let [old, olen, fd, new, nlen] = a;
    let (o, n) = (path(m, old, olen)?, path(m, new, nlen)?);
    simple(st, R_SYMLINKAT, Enc::new().u32(fd).str(&o).str(&n))
}

/// One subscription of poll_oneoff.
struct Sub {
    userdata: u64,
    tag: u8,
    fd: u32,
    /// A clock's timeout (ns, relative).
    timeout: Option<u64>,
}

/// One event: userdata, error, type, flags.
struct Event(u64, u16, u8, u16);

/// poll_oneoff. Subscriptions are 48 bytes in preview 1; preview 0's are 56, its clock
/// subscription starting with a u64 `identifier` (so id, timeout and flags are 8 bytes later).
fn poll(m: &mut PMem, st: &mut ProgState, a: [u32; 4], p0: bool) -> Res {
    let [inp, outp, nsubs, nev] = a;
    if nsubs == 0 || nsubs > MAX_ENTRIES {
        return fail(EINVAL);
    }
    let (size, clock) = if p0 { (56u64, 24u64) } else { (48, 16) };
    m.check(inp.into(), u64::from(nsubs) * size)?;
    m.check(outp.into(), u64::from(nsubs) * 32)?;
    m.check(nev.into(), 4)?;
    let mut subs = Vec::new();
    let mut events: Vec<Event> = Vec::new();
    for i in 0..u64::from(nsubs) {
        let p = u64::from(inp) + i * size;
        let tag = m.read(p + 8, 1)?[0];
        let userdata = m.read_u64(p)?;
        let mut sub = Sub {
            userdata,
            tag,
            fd: 0,
            timeout: None,
        };
        if tag == 0 {
            // An absolute time (flags 1) is on the same clocks as clock_time_get.
            let id = m.read_u32(p + clock)?;
            let mut t = m.read_u64(p + clock + 8)?;
            let f = m.read(p + clock + 24, 2)?;
            let flags = u16::from_le_bytes([f[0], f[1]]);
            let Some(now) = st.now(id) else {
                events.push(Event(userdata, EINVAL as u16, tag, 0));
                continue;
            };
            if flags & 1 != 0 {
                t = t.saturating_sub(now);
            }
            sub.timeout = Some(t);
        } else {
            sub.fd = m.read_u32(p + 16)?;
        }
        subs.push(sub);
    }
    // An unknown clock: its event now, nothing waited for.
    if !events.is_empty() {
        subs.clear();
    }
    let min = subs.iter().filter_map(|s| s.timeout).min();
    let fd_subs: Vec<&Sub> = subs.iter().filter(|s| s.tag != 0).collect();
    if !fd_subs.is_empty() {
        let ms = min.map_or(u32::MAX, |ns| {
            ns.div_ceil(1_000_000).min(u64::from(u32::MAX) - 1) as u32
        });
        let mut req = Enc::new().u32(ms).u32(fd_subs.len() as u32);
        for s in &fd_subs {
            // POLLIN, POLLOUT.
            req = req.u32(s.fd).u32(if s.tag == 1 { 1 } else { 4 });
        }
        let data = st.ask(R_POLL, req, &[])?;
        if data.len() < 4 * fd_subs.len() {
            return fail(EIO);
        }
        for (i, s) in fd_subs.iter().enumerate() {
            let revents = data_u32(&data[i * 4..])?;
            if revents & 0x8 != 0 {
                events.push(Event(s.userdata, EIO as u16, s.tag, 0));
            } else if revents & 0x20 != 0 {
                events.push(Event(s.userdata, EBADF as u16, s.tag, 0));
            } else if revents != 0 {
                events.push(Event(s.userdata, 0, s.tag, u16::from(revents & 0x10 != 0)));
            }
        }
    } else if let Some(ns) = min.filter(|&ns| ns > 0) {
        st.link.sleep(Duration::from_nanos(ns))?;
    }
    if events.is_empty() {
        for s in subs.iter().filter(|s| s.tag == 0 && s.timeout <= min) {
            events.push(Event(s.userdata, 0, 0, 0));
        }
    }
    for (i, Event(userdata, error, ty, flags)) in events.iter().enumerate() {
        let mut b = [0u8; 32];
        b[..8].copy_from_slice(&userdata.to_le_bytes());
        b[8..10].copy_from_slice(&error.to_le_bytes());
        b[10] = *ty;
        b[24..26].copy_from_slice(&flags.to_le_bytes());
        m.write(u64::from(outp) + 32 * i as u64, &b)?;
    }
    Ok(m.write_u32(nev.into(), events.len() as u32)?)
}

fn sizes(m: &mut PMem, list: &[Vec<u8>], count: u32, size: u32) -> Res {
    m.check(count.into(), 4)?;
    m.check(size.into(), 4)?;
    m.write_u32(count.into(), list.len() as u32)?;
    let total: usize = list.iter().map(|s| s.len() + 1).sum();
    Ok(m.write_u32(size.into(), total as u32)?)
}

fn strings(m: &mut PMem, list: &[Vec<u8>], ptrs: u32, buf: u32) -> Res {
    let total: u64 = list.iter().map(|s| s.len() as u64 + 1).sum();
    m.check(buf.into(), total)?;
    let mut dst = Vec::with_capacity(total as usize);
    for s in list {
        dst.extend_from_slice(s);
        dst.push(0);
    }
    m.write(buf.into(), &dst)?;
    let mut at = u64::from(buf);
    for (i, s) in list.iter().enumerate() {
        m.write_u32(u64::from(ptrs) + 4 * i as u64, at as u32)?;
        at += s.len() as u64 + 1;
    }
    Ok(())
}

fn fd_prestat_get(m: &mut PMem, st: &ProgState, fd: u32, out: u32) -> Res {
    let Some(name) = st.preopens.get(&fd) else {
        return fail(EBADF);
    };
    m.check(out.into(), 8)?;
    // Tag 0: a directory.
    m.write_u32(out.into(), 0)?;
    Ok(m.write_u32(u64::from(out) + 4, name.len() as u32)?)
}

fn fd_prestat_dir_name(m: &mut PMem, st: &ProgState, fd: u32, buf: u32, len: u32) -> Res {
    let Some(name) = st.preopens.get(&fd) else {
        return fail(EBADF);
    };
    let n = name.len().min(len as usize);
    m.write(buf.into(), &name[..n])?;
    Ok(())
}

fn clock_res_get(m: &mut PMem, id: u32, out: u32) -> Res {
    if id > 3 {
        return fail(EINVAL);
    }
    Ok(m.write_u64(out.into(), 1)?)
}

fn clock_time_get(m: &mut PMem, st: &ProgState, id: u32, out: u32) -> Res {
    let Some(t) = st.now(id) else {
        return fail(EINVAL);
    };
    Ok(m.write_u64(out.into(), t)?)
}

fn random(m: &mut PMem, buf: u32, len: u32) -> Res {
    let e = match m {
        PMem::Own(g) => crate::wasi::random_get(g, buf, len),
        PMem::Shared(_) => {
            m.check(buf.into(), len.into())?;
            // In pieces, so a large ask never takes a copy of the whole memory.
            let mut piece = vec![0u8; 64 << 10];
            let mut at = 0u32;
            let mut e = 0;
            while at < len && e == 0 {
                let n = (len - at).min(piece.len() as u32);
                e = crate::wasi::random_get(&mut GuestMem::new(&mut piece), 0, n);
                m.write(u64::from(buf) + u64::from(at), &piece[..n as usize])?;
                at += n;
            }
            e
        }
    };
    match e {
        0 => Ok(()),
        e => fail(e),
    }
}

/// The program is killed: its next call into the host ends it.
fn alive(st: &ProgState) -> wasmtime::Result<()> {
    if st.kill.load(Ordering::Acquire) {
        return Err(wasmtime::Error::new(Killed));
    }
    Ok(())
}

/// The shared entry of every import that touches memory: checks the kill flag, then gives the
/// program's memory (bounds-checked) and its state.
fn enter<'a>(c: &'a mut Caller<'_, ProgState>) -> wasmtime::Result<(PMem<'a>, &'a mut ProgState)> {
    alive(c.data())?;
    if let Some(m) = c.data().shared.clone() {
        return Ok((PMem::Shared(m), c.data_mut()));
    }
    let Some(mem) = c.data().memory else {
        return Err(wasmtime::Error::msg("the program exports no memory"));
    };
    let (bytes, st) = mem.data_and_store_mut(c);
    Ok((PMem::Own(GuestMem::new(bytes)), st))
}

/// A call's result as the import's i32: 0, an errno, or the program's end.
fn finish(r: Res) -> wasmtime::Result<i32> {
    match r {
        Ok(()) => Ok(0),
        Err(Fail::Errno(e)) => Ok(e),
        Err(Fail::Killed) => Err(wasmtime::Error::new(Killed)),
    }
}

macro_rules! imp {
    ($l:expr, $ns:expr, $name:expr, |$m:ident, $st:ident $(, $a:ident: $t:ty)*| $body:expr) => {{
        $l.func_wrap(
            $ns,
            $name,
            move |mut c: Caller<'_, ProgState> $(, $a: $t)*| -> wasmtime::Result<i32> {
                #[allow(unused_mut, unused_variables)]
                let (mut $m, $st) = enter(&mut c)?;
                #[allow(clippy::redundant_closure_call)]
                let r = (|| -> Res { $body })();
                finish(r)
            },
        )?;
    }};
}

/// Every import this file answers (sock_accept is preview 1's only).
const KNOWN: &[&str] = &[
    "fd_read",
    "fd_pread",
    "fd_write",
    "fd_pwrite",
    "fd_seek",
    "fd_tell",
    "fd_close",
    "fd_renumber",
    "fd_filestat_get",
    "fd_fdstat_get",
    "fd_fdstat_set_flags",
    "fd_allocate",
    "fd_filestat_set_size",
    "fd_filestat_set_times",
    "fd_sync",
    "fd_datasync",
    "fd_readdir",
    "path_open",
    "path_filestat_get",
    "path_filestat_set_times",
    "path_create_directory",
    "path_remove_directory",
    "path_unlink_file",
    "path_rename",
    "path_link",
    "path_symlink",
    "path_readlink",
    "poll_oneoff",
    "sock_accept",
    "sock_recv",
    "sock_send",
    "sock_shutdown",
    "args_sizes_get",
    "args_get",
    "environ_sizes_get",
    "environ_get",
    "fd_prestat_get",
    "fd_prestat_dir_name",
    "fd_advise",
    "fd_fdstat_set_rights",
    "clock_res_get",
    "clock_time_get",
    "random_get",
    "sched_yield",
    "proc_raise",
    "proc_exit",
];

fn is_known(ns: &str, name: &str) -> bool {
    KNOWN.contains(&name) && !(ns == "wasi_unstable" && name == "sock_accept")
}

/// Defines `ns.name` as Node does; false for a name it does not know.
#[rustfmt::skip]
fn define_known(l: &mut Linker<ProgState>, ns: &str, name: &str) -> wasmtime::Result<bool> {
    if !is_known(ns, name) {
        return Ok(false);
    }
    let p0 = ns == "wasi_unstable";
    match name {
        "fd_read" => imp!(l, ns, name, |m, st, fd: u32, iovs: u32, n: u32, nr: u32| read(&mut m, st, (fd, iovs, n, nr), None)),
        "fd_pread" => imp!(l, ns, name, |m, st, fd: u32, iovs: u32, n: u32, off: u64, nr: u32| read(&mut m, st, (fd, iovs, n, nr), Some(off))),
        "fd_write" => imp!(l, ns, name, |m, st, fd: u32, iovs: u32, n: u32, nw: u32| write(&mut m, st, (fd, iovs, n, nw), None, false)),
        "fd_pwrite" => imp!(l, ns, name, |m, st, fd: u32, iovs: u32, n: u32, off: u64, nw: u32| write(&mut m, st, (fd, iovs, n, nw), Some(off), false)),
        // Linux's whence: SET 0, CUR 1, END 2; preview 0's are CUR 0, END 1, SET 2.
        "fd_seek" => imp!(l, ns, name, |m, st, fd: u32, off: u64, whence: u32, out: u32| {
            let w = if p0 { [1, 2, 0].get(whence as usize).copied().unwrap_or(3) } else { whence };
            fd_seek(&mut m, st, fd, off, w, out)
        }),
        "fd_tell" => imp!(l, ns, name, |m, st, fd: u32, out: u32| scalar(&mut m, st, R_SEEK, Enc::new().u32(fd).u32(1).u64(0), out, true)),
        "fd_close" => imp!(l, ns, name, |m, st, fd: u32| fd_close(st, fd)),
        "fd_renumber" => imp!(l, ns, name, |m, st, from: u32, to: u32| fd_renumber(st, from, to)),
        "fd_filestat_get" => imp!(l, ns, name, |m, st, fd: u32, out: u32| stat(&mut m, st, R_FSTAT, Enc::new().u32(fd), out, p0)),
        "fd_fdstat_get" => imp!(l, ns, name, |m, st, fd: u32, out: u32| fd_fdstat_get(&mut m, st, fd, out)),
        "fd_fdstat_set_flags" => imp!(l, ns, name, |m, st, fd: u32, flags: u32| fd_fdstat_set_flags(st, fd, flags)),
        "fd_allocate" => imp!(l, ns, name, |m, st, fd: u32, off: u64, len: u64| simple(st, R_ALLOCATE, Enc::new().u32(fd).u64(off).u64(len))),
        "fd_filestat_set_size" => imp!(l, ns, name, |m, st, fd: u32, size: u64| simple(st, R_FTRUNCATE, Enc::new().u32(fd).u64(size))),
        "fd_filestat_set_times" => imp!(l, ns, name, |m, st, fd: u32, atim: u64, mtim: u64, flags: u32| {
            let (a, mt) = times(atim, mtim, flags);
            simple(st, R_UTIMENS, Enc::new().u32(fd).u32(0).u64(a).u64(mt))
        }),
        "fd_sync" => imp!(l, ns, name, |m, st, fd: u32| simple(st, R_FSYNC, Enc::new().u32(fd).u32(0))),
        "fd_datasync" => imp!(l, ns, name, |m, st, fd: u32| simple(st, R_FSYNC, Enc::new().u32(fd).u32(1))),
        "fd_readdir" => imp!(l, ns, name, |m, st, fd: u32, buf: u32, len: u32, cookie: u64, used: u32|
            into_buf(&mut m, st, R_READDIR, Enc::new().u32(fd).u32(len).u64(cookie), (buf, len, used))),
        "path_open" => imp!(l, ns, name, |m, st, dirfd: u32, lookup: u32, ptr: u32, plen: u32, oflags: u32, base: u64, _inh: u64, fdflags: u32, out: u32|
            path_open(&mut m, st, [dirfd, lookup, ptr, plen, oflags], base, fdflags, out)),
        "path_filestat_get" => imp!(l, ns, name, |m, st, fd: u32, lookup: u32, ptr: u32, plen: u32, out: u32| {
            let p = path(&m, ptr, plen)?;
            stat(&mut m, st, R_STATAT, Enc::new().u32(fd).u32(nofollow(lookup)).bytes(&p), out, p0)
        }),
        "path_filestat_set_times" => imp!(l, ns, name, |m, st, fd: u32, lookup: u32, ptr: u32, plen: u32, atim: u64, mtim: u64, flags: u32|
            path_filestat_set_times(&mut m, st, (fd, lookup, ptr, plen), (atim, mtim, flags))),
        "path_create_directory" => imp!(l, ns, name, |m, st, fd: u32, ptr: u32, plen: u32| {
            let p = path(&m, ptr, plen)?;
            simple(st, R_MKDIRAT, Enc::new().u32(fd).bytes(&p))
        }),
        "path_remove_directory" => imp!(l, ns, name, |m, st, fd: u32, ptr: u32, plen: u32| {
            let p = path(&m, ptr, plen)?;
            simple(st, R_UNLINKAT, Enc::new().u32(fd).u32(AT_REMOVEDIR).bytes(&p))
        }),
        "path_unlink_file" => imp!(l, ns, name, |m, st, fd: u32, ptr: u32, plen: u32| {
            let p = path(&m, ptr, plen)?;
            simple(st, R_UNLINKAT, Enc::new().u32(fd).u32(0).bytes(&p))
        }),
        "path_rename" => imp!(l, ns, name, |m, st, a: u32, b: u32, c2: u32, d: u32, e: u32, f: u32| path_rename(&mut m, st, [a, b, c2, d, e, f])),
        "path_link" => imp!(l, ns, name, |m, st, a: u32, b: u32, c2: u32, d: u32, e: u32, f: u32, g: u32| path_link(&mut m, st, [a, b, c2, d, e, f, g])),
        "path_symlink" => imp!(l, ns, name, |m, st, a: u32, b: u32, c2: u32, d: u32, e: u32| path_symlink(&mut m, st, [a, b, c2, d, e])),
        "path_readlink" => imp!(l, ns, name, |m, st, fd: u32, ptr: u32, plen: u32, buf: u32, blen: u32, used: u32| {
            let p = path(&m, ptr, plen)?;
            into_buf(&mut m, st, R_READLINKAT, Enc::new().u32(fd).bytes(&p), (buf, blen, used))
        }),
        "poll_oneoff" => imp!(l, ns, name, |m, st, a: u32, b: u32, c2: u32, d: u32| poll(&mut m, st, [a, b, c2, d], p0)),
        // Sockets the program has (kwwasi's). fdflags: only NONBLOCK (4).
        "sock_accept" => imp!(l, ns, name, |m, st, fd: u32, flags: u32, out: u32| {
            if flags & !4 != 0 {
                return fail(EINVAL);
            }
            scalar(&mut m, st, R_ACCEPT, Enc::new().u32(fd).u32(if flags & 4 != 0 { O_NONBLOCK } else { 0 }), out, false)
        }),
        "sock_recv" => imp!(l, ns, name, |m, st, a: u32, b: u32, c2: u32, d: u32, e: u32, f: u32| recv(&mut m, st, [a, b, c2, d, e, f])),
        "sock_send" => imp!(l, ns, name, |m, st, fd: u32, iovs: u32, n: u32, _si: u32, nw: u32| write(&mut m, st, (fd, iovs, n, nw), None, true)),
        // sdflags: 1 RD, 2 WR.
        "sock_shutdown" => imp!(l, ns, name, |m, st, fd: u32, how: u32| {
            if !(1..=3).contains(&how) {
                return fail(EINVAL);
            }
            simple(st, R_SHUTDOWN, Enc::new().u32(fd).u32(how))
        }),
        "args_sizes_get" => imp!(l, ns, name, |m, st, c2: u32, s: u32| sizes(&mut m, &st.args, c2, s)),
        "args_get" => imp!(l, ns, name, |m, st, p: u32, b: u32| strings(&mut m, &st.args, p, b)),
        "environ_sizes_get" => imp!(l, ns, name, |m, st, c2: u32, s: u32| sizes(&mut m, &st.env, c2, s)),
        "environ_get" => imp!(l, ns, name, |m, st, p: u32, b: u32| strings(&mut m, &st.env, p, b)),
        "fd_prestat_get" => imp!(l, ns, name, |m, st, fd: u32, out: u32| fd_prestat_get(&mut m, st, fd, out)),
        "fd_prestat_dir_name" => imp!(l, ns, name, |m, st, fd: u32, buf: u32, len: u32| fd_prestat_dir_name(&mut m, st, fd, buf, len)),
        "fd_advise" => imp!(l, ns, name, |m, st, _fd: u32, _o: u64, _l: u64, _a: u32| Ok(())),
        "fd_fdstat_set_rights" => imp!(l, ns, name, |m, st, _fd: u32, _b: u64, _i: u64| Ok(())),
        "clock_res_get" => imp!(l, ns, name, |m, st, id: u32, out: u32| clock_res_get(&mut m, id, out)),
        "clock_time_get" => imp!(l, ns, name, |m, st, id: u32, _prec: u64, out: u32| clock_time_get(&mut m, st, id, out)),
        "random_get" => imp!(l, ns, name, |m, st, buf: u32, len: u32| random(&mut m, buf, len)),
        "sched_yield" => imp!(l, ns, name, |m, st| Ok(())),
        "proc_raise" => imp!(l, ns, name, |m, st, _sig: u32| fail(ENOSYS)),
        "proc_exit" => {
            l.func_wrap(ns, name, |c: Caller<'_, ProgState>, code: u32| -> wasmtime::Result<()> {
                alive(c.data())?;
                Err(wasmtime::Error::new(ProcExit(code)))
            })?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}

/// A name Node lacks: a function of the import's own type that answers ENOSYS.
fn define_unknown(
    l: &mut Linker<ProgState>,
    ns: &str,
    name: &str,
    ty: FuncType,
) -> wasmtime::Result<()> {
    let results = ty.results().len();
    let i32_result = results == 1 && ty.results().all(|t| matches!(t, ValType::I32));
    l.func_new(ns, name, ty, move |c, _params, out| {
        alive(c.data())?;
        match (results, i32_result) {
            (0, _) => Ok(()),
            (_, true) => {
                out[0] = Val::I32(ENOSYS);
                Ok(())
            }
            _ => Err(wasmtime::Error::msg(
                "an import that is not implemented has a type that cannot answer ENOSYS",
            )),
        }
    })?;
    Ok(())
}

/// wasi-threads' thread-spawn: SPAWN, whose reply is the new thread's tid; an errno is minus
/// its WASI number, as Node's.
fn define_spawn(l: &mut Linker<ProgState>) -> wasmtime::Result<()> {
    l.func_wrap(
        "wasi",
        "thread-spawn",
        |mut c: Caller<'_, ProgState>, arg: i32| -> wasmtime::Result<i32> {
            alive(c.data())?;
            let r = c.data_mut().link.call(R_SPAWN, &arg.to_le_bytes(), &[])?;
            if r.err != 0 {
                return Ok(-i32::from(wasi_errno(r.err)));
            }
            Ok(data_u32(&r.data).map_or(-5, |t| t as i32))
        },
    )?;
    Ok(())
}

/// A second Engine for programs: epoch interruption lets a kill end one in the middle of a
/// computation; wasm threads validate, and with `threads` memories can be shared.
pub(crate) fn program_engine(threads: bool) -> wasmtime::Result<Engine> {
    let mut cfg = Config::new();
    cfg.max_wasm_stack(1 << 20)
        .cranelift_opt_level(wasmtime::OptLevel::Speed)
        .native_unwind_info(false)
        .epoch_interruption(true)
        .wasm_threads(true)
        .shared_memory(threads);
    Engine::new(&cfg)
}

/// The imports `module` takes from the WASI namespaces, each as Node defines it.
pub(crate) fn linker(engine: &Engine, module: &Module) -> wasmtime::Result<Linker<ProgState>> {
    let mut l = Linker::new(engine);
    l.allow_shadowing(true);
    for imp in module.imports() {
        let ns = imp.module();
        let ExternType::Func(ty) = imp.ty() else {
            continue;
        };
        if ns == "wasi" && imp.name() == "thread-spawn" {
            define_spawn(&mut l)?;
            continue;
        }
        if !WASI_MODULES.contains(&ns) {
            continue;
        }
        if !define_known(&mut l, ns, imp.name())? {
            define_unknown(&mut l, ns, imp.name(), ty)?;
        }
    }
    Ok(l)
}

/// V8's words for the traps a row can see; wasmtime's own text for the rest.
pub(crate) fn trap_text(e: &wasmtime::Error) -> String {
    let words = match e.downcast_ref::<Trap>() {
        Some(Trap::UnreachableCodeReached) => "unreachable",
        Some(Trap::MemoryOutOfBounds) => "memory access out of bounds",
        Some(Trap::IntegerDivisionByZero) => "divide by zero",
        Some(Trap::IntegerOverflow) => "divide result unrepresentable",
        Some(Trap::BadConversionToInteger) => "float unrepresentable in integer range",
        Some(Trap::IndirectCallToNull | Trap::BadSignature) => {
            "null function or function signature mismatch"
        }
        Some(Trap::StackOverflow) => "Maximum call stack size exceeded",
        _ => return e.root_cause().to_string(),
    };
    words.to_string()
}

/// How a call that ended in `e` ends the program.
fn ending_of(e: &wasmtime::Error, killed: bool) -> Ending {
    if let Some(p) = e.downcast_ref::<ProcExit>() {
        return Ending::Exit(p.0);
    }
    if e.downcast_ref::<Killed>().is_some()
        || (killed && matches!(e.downcast_ref::<Trap>(), Some(Trap::Interrupt)))
    {
        return Ending::Killed;
    }
    Ending::Trap(trap_text(e))
}

/// What a thread of a program runs.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Entry {
    Start,
    /// A wasi-threads thread: `wasi_thread_start(tid, start argument)`.
    Thread(u32, u32),
}

/// Instantiates the module and runs `_start` to its end on this thread.
pub(crate) fn run_program(
    engine: &Engine,
    module: &Module,
    linker: &Linker<ProgState>,
    st: ProgState,
) -> Ending {
    run_entry(engine, module, linker, st, Entry::Start)
}

/// The env.memory a module imports when it is not shared.
fn own_memory_import(module: &Module) -> Option<MemoryType> {
    module.imports().find_map(|i| match i.ty() {
        ExternType::Memory(t) if i.module() == "env" && i.name() == "memory" && !t.is_shared() => {
            Some(t)
        }
        _ => None,
    })
}

/// Instantiates the module (on the program's env.memory when it imports one) and runs `entry`.
pub(crate) fn run_entry(
    engine: &Engine,
    module: &Module,
    linker: &Linker<ProgState>,
    mut st: ProgState,
    entry: Entry,
) -> Ending {
    st.cpu0 = thread_cpu_ns().unwrap_or(0);
    let mut store = Store::new(engine, st);
    store.set_epoch_deadline(1);
    store.epoch_deadline_callback(|c| {
        if c.data().kill.load(Ordering::Acquire) {
            return Err(wasmtime::Error::new(Killed));
        }
        Ok(UpdateDeadline::Continue(1))
    });
    for imp in module.imports() {
        let ns = imp.module();
        if matches!(entry, Entry::Start)
            && WASI_MODULES.contains(&ns)
            && matches!(imp.ty(), ExternType::Func(_))
            && !is_known(ns, imp.name())
        {
            store.data().link.log(&format!(
                "[wasi] {ns}.{} is not implemented (ENOSYS)",
                imp.name()
            ));
        }
    }
    let killed = |store: &Store<ProgState>| store.data().kill.load(Ordering::Acquire);
    let with_memory;
    let linker = match (store.data().shared.clone(), own_memory_import(module)) {
        (Some(m), _) => {
            let mut l = linker.clone();
            if let Err(e) = l.define(&store, "env", "memory", m) {
                return Ending::Refused(e.root_cause().to_string());
            }
            with_memory = l;
            &with_memory
        }
        // An env.memory that is not shared is the program's own, made from the import's limits.
        (None, Some(ty)) => {
            let made = Memory::new(&mut store, ty);
            let mut l = linker.clone();
            let m = match made.and_then(|m| l.define(&store, "env", "memory", m).map(|_| m)) {
                Ok(m) => m,
                Err(e) => {
                    return Ending::Refused(format!("cannot make its memory: {}", e.root_cause()));
                }
            };
            store.data_mut().memory = Some(m);
            with_memory = l;
            &with_memory
        }
        (None, None) => linker,
    };
    let instance = match linker.instantiate(&mut store, module) {
        Ok(i) => i,
        Err(e) => {
            // A start function may end the program too; anything else never ran.
            return match ending_of(&e, killed(&store)) {
                Ending::Trap(_) if e.downcast_ref::<Trap>().is_none() => {
                    Ending::Refused(e.root_cause().to_string())
                }
                other => other,
            };
        }
    };
    if killed(&store) {
        return Ending::Killed;
    }
    if store.data().memory.is_none() && store.data().shared.is_none() {
        match instance.get_memory(&mut store, "memory") {
            Some(m) => store.data_mut().memory = Some(m),
            None => return Ending::Refused("exports no memory".into()),
        }
    }
    let called = match entry {
        Entry::Start => instance
            .get_typed_func::<(), ()>(&mut store, "_start")
            .map(|f| f.call(&mut store, ()).map(|()| Ending::Exit(0))),
        Entry::Thread(tid, arg) => instance
            .get_typed_func::<(i32, i32), ()>(&mut store, "wasi_thread_start")
            .map(|f| {
                f.call(&mut store, (tid as i32, arg as i32))
                    .map(|()| Ending::Returned)
            }),
    };
    match called {
        Ok(Ok(ending)) => ending,
        Ok(Err(e)) => ending_of(&e, killed(&store)),
        Err(e) => Ending::Refused(e.root_cause().to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vsocktest::Rng;
    use std::sync::Mutex;
    use std::sync::atomic::Ordering;

    type Script = Box<dyn FnMut(u32, &[u8]) -> Result<Reply, Killed> + Send>;

    #[derive(Default)]
    struct Rec {
        calls: Vec<(u32, Vec<u8>)>,
        sleeps: Vec<Duration>,
        logs: Vec<String>,
    }

    struct FakeLink {
        rec: Arc<Mutex<Rec>>,
        script: Script,
    }

    impl Link for FakeLink {
        fn call(&mut self, op: u32, req: &[u8], tail: &[&[u8]]) -> Result<Reply, Killed> {
            let mut all = req.to_vec();
            for t in tail {
                all.extend_from_slice(t);
            }
            self.rec.lock().unwrap().calls.push((op, all.clone()));
            (self.script)(op, &all)
        }
        fn sleep(&mut self, d: Duration) -> Result<(), Killed> {
            self.rec.lock().unwrap().sleeps.push(d);
            Ok(())
        }
        fn log(&self, line: &str) {
            self.rec.lock().unwrap().logs.push(line.to_string());
        }
    }

    fn stat_bytes() -> Vec<u8> {
        let mut b = Vec::new();
        for v in [1u64, 2, 3, 4, 5, 6, 7] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        b.extend_from_slice(&0o100644u32.to_le_bytes());
        b
    }

    /// WRITE answers with its byte count, FSTAT with a stat, SEEK with a position.
    fn echo(op: u32, req: &[u8]) -> Result<Reply, Killed> {
        let data = match op {
            R_WRITE => ((req.len() - 4) as u32).to_le_bytes().to_vec(),
            R_FSTAT => stat_bytes(),
            R_SEEK => vec![0; 8],
            _ => vec![],
        };
        Ok(Reply { err: 0, data })
    }

    fn start(args: &[&str], env: &[&str]) -> ProgramStart {
        ProgramStart {
            name: "prog".into(),
            args: args.iter().map(|a| a.as_bytes().to_vec()).collect(),
            env: env.iter().map(|a| a.as_bytes().to_vec()).collect(),
            preopens: vec![(3, b"/".to_vec())],
            clock: ProgramClock { mono: 0, real: 0 },
        }
    }

    /// Every import with its parameters (the results are all i32 but proc_exit's).
    const SIGS: &[(&str, &str)] = &[
        ("fd_read", "i32 i32 i32 i32"),
        ("fd_pread", "i32 i32 i32 i64 i32"),
        ("fd_write", "i32 i32 i32 i32"),
        ("fd_pwrite", "i32 i32 i32 i64 i32"),
        ("fd_seek", "i32 i64 i32 i32"),
        ("fd_tell", "i32 i32"),
        ("fd_close", "i32"),
        ("fd_renumber", "i32 i32"),
        ("fd_filestat_get", "i32 i32"),
        ("fd_fdstat_get", "i32 i32"),
        ("fd_fdstat_set_flags", "i32 i32"),
        ("fd_allocate", "i32 i64 i64"),
        ("fd_filestat_set_size", "i32 i64"),
        ("fd_filestat_set_times", "i32 i64 i64 i32"),
        ("fd_sync", "i32"),
        ("fd_datasync", "i32"),
        ("fd_readdir", "i32 i32 i32 i64 i32"),
        ("path_open", "i32 i32 i32 i32 i32 i64 i64 i32 i32"),
        ("path_filestat_get", "i32 i32 i32 i32 i32"),
        ("path_filestat_set_times", "i32 i32 i32 i32 i64 i64 i32"),
        ("path_create_directory", "i32 i32 i32"),
        ("path_remove_directory", "i32 i32 i32"),
        ("path_unlink_file", "i32 i32 i32"),
        ("path_rename", "i32 i32 i32 i32 i32 i32"),
        ("path_link", "i32 i32 i32 i32 i32 i32 i32"),
        ("path_symlink", "i32 i32 i32 i32 i32"),
        ("path_readlink", "i32 i32 i32 i32 i32 i32"),
        ("poll_oneoff", "i32 i32 i32 i32"),
        ("sock_accept", "i32 i32 i32"),
        ("sock_recv", "i32 i32 i32 i32 i32 i32"),
        ("sock_send", "i32 i32 i32 i32 i32"),
        ("sock_shutdown", "i32 i32"),
        ("args_sizes_get", "i32 i32"),
        ("args_get", "i32 i32"),
        ("environ_sizes_get", "i32 i32"),
        ("environ_get", "i32 i32"),
        ("fd_prestat_get", "i32 i32"),
        ("fd_prestat_dir_name", "i32 i32 i32"),
        ("fd_advise", "i32 i64 i64 i32"),
        ("fd_fdstat_set_rights", "i32 i64 i64"),
        ("clock_res_get", "i32 i32"),
        ("clock_time_get", "i32 i64 i32"),
        ("random_get", "i32 i32"),
        ("sched_yield", ""),
        ("proc_raise", "i32"),
        ("proc_exit", "i32"),
    ];

    fn prog_in(ns: &str, pages: u32, body: &str) -> String {
        let mut s = String::from("(module\n");
        for (name, params) in SIGS {
            if ns == "wasi_unstable" && *name == "sock_accept" {
                continue;
            }
            let p = if params.is_empty() {
                String::new()
            } else {
                format!("(param {params})")
            };
            let r = if *name == "proc_exit" {
                ""
            } else {
                "(result i32)"
            };
            s += &format!("(import \"{ns}\" \"{name}\" (func ${name} {p} {r}))\n");
        }
        s += &format!("(memory (export \"memory\") {pages})\n(func (export \"_start\")\n{body}))");
        s
    }

    fn prog(body: &str) -> String {
        prog_in("wasi_snapshot_preview1", 4, body)
    }

    fn run_in_thread(
        wat: String,
        st: ProgramStart,
        kill: Arc<AtomicBool>,
        script: Script,
    ) -> (Ending, Arc<Mutex<Rec>>) {
        let rec = Arc::new(Mutex::new(Rec::default()));
        let state = ProgState::new(
            Box::new(FakeLink {
                rec: rec.clone(),
                script,
            }),
            st,
            kill,
        );
        let ending = std::thread::Builder::new()
            .stack_size(4 << 20)
            .spawn(move || {
                let engine = program_engine(false).unwrap();
                let module = Module::new(&engine, &wat).unwrap();
                let l = linker(&engine, &module).unwrap();
                run_program(&engine, &module, &l, state)
            })
            .unwrap()
            .join()
            .unwrap();
        (ending, rec)
    }

    fn run(wat: String, st: ProgramStart, script: Script) -> (Ending, Arc<Mutex<Rec>>) {
        run_in_thread(wat, st, Arc::new(AtomicBool::new(false)), script)
    }

    fn run_echo(body: &str) -> (Ending, Arc<Mutex<Rec>>) {
        run(prog(body), start(&[], &[]), Box::new(echo))
    }

    fn calls(rec: &Arc<Mutex<Rec>>) -> Vec<(u32, Vec<u8>)> {
        rec.lock().unwrap().calls.clone()
    }

    fn le32(vals: &[u32]) -> Vec<u8> {
        vals.iter().flat_map(|v| v.to_le_bytes()).collect()
    }

    #[test]
    fn args_and_environ_come_from_the_start() {
        let dump = |sizes: &str, get: &str, at: u32| {
            format!(
                "(drop (call ${sizes} (i32.const 0) (i32.const 4)))
                 (drop (call ${get} (i32.const 100) (i32.const {at})))
                 (i32.store (i32.const 16) (i32.const {at}))
                 (i32.store (i32.const 20) (i32.load (i32.const 4)))
                 (drop (call $fd_write (i32.const 1) (i32.const 16) (i32.const 1) (i32.const 8)))"
            )
        };
        let body = format!(
            "{}{}",
            dump("args_sizes_get", "args_get", 200),
            dump("environ_sizes_get", "environ_get", 400)
        );
        let (end, rec) = run(
            prog(&body),
            start(&["one", "two words"], &["KW_GREETING=hola"]),
            Box::new(echo),
        );
        assert_eq!(end, Ending::Exit(0));
        let c = calls(&rec);
        assert_eq!(c.len(), 2);
        assert_eq!(c[0].0, R_WRITE);
        assert_eq!(c[0].1, [le32(&[1]), b"one\0two words\0".to_vec()].concat());
        assert_eq!(
            c[1].1,
            [le32(&[1]), b"KW_GREETING=hola\0".to_vec()].concat()
        );
    }

    #[test]
    fn fd_read_sends_read_and_scatters_the_reply() {
        let body =
            "(i32.store (i32.const 0) (i32.const 100)) (i32.store (i32.const 4) (i32.const 3))
            (i32.store (i32.const 8) (i32.const 200)) (i32.store (i32.const 12) (i32.const 10))
            (drop (call $fd_read (i32.const 0) (i32.const 0) (i32.const 2) (i32.const 50)))
            (i32.store (i32.const 300) (i32.const 100)) (i32.store (i32.const 304) (i32.const 3))
            (i32.store (i32.const 308) (i32.const 200)) (i32.store (i32.const 312) (i32.const 2))
            (i32.store (i32.const 316) (i32.const 50)) (i32.store (i32.const 320) (i32.const 4))
            (drop (call $fd_write (i32.const 1) (i32.const 300) (i32.const 3) (i32.const 8)))";
        let script: Script = Box::new(|op, req| {
            Ok(Reply {
                err: 0,
                data: if op == R_READ {
                    b"hello".to_vec()
                } else {
                    echo(op, req)?.data
                },
            })
        });
        let (end, rec) = run(prog(body), start(&[], &[]), script);
        assert_eq!(end, Ending::Exit(0));
        let c = calls(&rec);
        assert_eq!(c[0], (R_READ, le32(&[0, 13])));
        assert_eq!(c[1].1, [le32(&[1]), b"hello".to_vec(), le32(&[5])].concat());
    }

    #[test]
    fn fd_seek_maps_preview0_whence() {
        let body = "(drop (call $fd_seek (i32.const 3) (i64.const 7) (i32.const 0) (i32.const 8)))";
        let (_, rec) = run(
            prog_in("wasi_unstable", 1, body),
            start(&[], &[]),
            Box::new(echo),
        );
        assert_eq!(
            calls(&rec)[0],
            (
                R_SEEK,
                [le32(&[3, 1]), 7u64.to_le_bytes().to_vec()].concat()
            )
        );
        let (_, rec) = run_echo(body);
        assert_eq!(
            calls(&rec)[0],
            (
                R_SEEK,
                [le32(&[3, 0]), 7u64.to_le_bytes().to_vec()].concat()
            )
        );
        // preview 0: SET is 2, END 1, CUR 0; a whence past 2 is EINVAL without a request.
        let (end, rec) = run(
            prog_in(
                "wasi_unstable",
                1,
                "(call $proc_exit (call $fd_seek (i32.const 3) (i64.const 0) (i32.const 3) (i32.const 8)))",
            ),
            start(&[], &[]),
            Box::new(echo),
        );
        assert_eq!((end, calls(&rec).len()), (Ending::Exit(28), 0));
    }

    #[test]
    fn filestat_is_64_bytes_in_preview1_and_56_in_preview0() {
        let body = |len: u32| {
            format!(
                "(drop (call $fd_filestat_get (i32.const 3) (i32.const 100)))
                 (i32.store (i32.const 16) (i32.const 100)) (i32.store (i32.const 20) (i32.const {len}))
                 (drop (call $fd_write (i32.const 1) (i32.const 16) (i32.const 1) (i32.const 8)))"
            )
        };
        let (_, rec) = run_echo(&body(64));
        let out = calls(&rec)[1].1[4..].to_vec();
        let q = |b: &[u8], at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
        assert_eq!(out.len(), 64);
        assert_eq!((q(&out, 0), q(&out, 8), out[16]), (1, 2, 4));
        assert_eq!(
            (
                q(&out, 24),
                q(&out, 32),
                q(&out, 40),
                q(&out, 48),
                q(&out, 56)
            ),
            (3, 4, 5, 6, 7)
        );

        let (_, rec) = run(
            prog_in("wasi_unstable", 4, &body(56)),
            start(&[], &[]),
            Box::new(echo),
        );
        let out = calls(&rec)[1].1[4..].to_vec();
        assert_eq!(out.len(), 56);
        assert_eq!((q(&out, 0), q(&out, 8), out[16]), (1, 2, 4));
        assert_eq!(u32::from_le_bytes(out[20..24].try_into().unwrap()), 3);
        assert_eq!(
            (q(&out, 24), q(&out, 32), q(&out, 40), q(&out, 48)),
            (4, 5, 6, 7)
        );
    }

    #[test]
    fn poll_oneoff_with_clocks_only_sleeps_without_a_request() {
        // One clock subscription: userdata 77, tag 0, clock 1, 30 ms, relative.
        let clock =
            "(i64.store (i32.const 0) (i64.const 77)) (i32.store8 (i32.const 8) (i32.const 0))
            (i32.store (i32.const 16) (i32.const 1)) (i64.store (i32.const 24) (i64.const 30000000))
            (i32.store16 (i32.const 40) (i32.const 0))";
        let body = format!(
            "{clock} (call $proc_exit (i32.add (call $poll_oneoff (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200))
              (i32.mul (i32.load (i32.const 200)) (i32.const 10))))"
        );
        let (end, rec) = run_echo(&body);
        assert_eq!(end, Ending::Exit(10), "nevents 1, success");
        assert!(calls(&rec).is_empty());
        assert_eq!(rec.lock().unwrap().sleeps, vec![Duration::from_millis(30)]);

        // With a descriptor subscription (fd 5, read) as well: a POLL request with the timeout.
        let both = format!(
            "{clock} (i64.store (i32.const 48) (i64.const 88)) (i32.store8 (i32.const 56) (i32.const 1))
             (i32.store (i32.const 64) (i32.const 5))
             (call $proc_exit (i32.add (call $poll_oneoff (i32.const 0) (i32.const 100) (i32.const 2) (i32.const 200))
               (i32.mul (i32.load (i32.const 200)) (i32.const 10))))"
        );
        let script: Script = Box::new(|_, _| {
            Ok(Reply {
                err: 0,
                data: le32(&[1]),
            })
        });
        let (end, rec) = run(prog(&both), start(&[], &[]), script);
        assert_eq!(end, Ending::Exit(10));
        assert_eq!(calls(&rec), vec![(R_POLL, le32(&[30, 1, 5, 1]))]);
        assert!(rec.lock().unwrap().sleeps.is_empty());
    }

    #[test]
    fn local_calls_answer_without_a_request() {
        let body = "(local $e i32)
            (local.set $e (i32.or (i32.or
                (call $fd_advise (i32.const 3) (i64.const 0) (i64.const 0) (i32.const 0))
                (call $fd_fdstat_set_rights (i32.const 3) (i64.const 0) (i64.const 0)))
              (i32.or (call $sched_yield)
                (i32.or (call $clock_res_get (i32.const 1) (i32.const 8))
                        (call $random_get (i32.const 64) (i32.const 64))))))
            (call $proc_exit (i32.add (i32.add (call $proc_raise (i32.const 2))
              (i32.const 0))
              (i32.add (i32.mul (local.get $e) (i32.const 100000))
                (i32.mul (i64.ne (i64.or (i64.or (i64.load (i32.const 64)) (i64.load (i32.const 72)))
                  (i64.or (i64.load (i32.const 80)) (i64.load (i32.const 88)))) (i64.const 0)) (i32.const 1000)))))";
        let (end, rec) = run_echo(body);
        assert_eq!(end, Ending::Exit(1052));
        assert!(calls(&rec).is_empty());
    }

    #[test]
    fn unknown_imports_get_enosys_and_one_log_line() {
        let wat = r#"(module
            (import "wasi_snapshot_preview1" "fd_nope" (func $nope (param i32) (result i32)))
            (import "wasi_snapshot_preview1" "nada" (func $nada))
            (import "wasi_unstable" "sock_accept" (func $acc (param i32 i32 i32) (result i32)))
            (memory (export "memory") 1)
            (func (export "_start")
              (call $nada)
              (drop (call $nope (i32.const 1)))
              (call $proc_exit_probe (i32.add (call $nope (i32.const 2)) (call $acc (i32.const 3) (i32.const 0) (i32.const 0)))))
            (func $proc_exit_probe (param i32)
              (if (i32.ne (local.get 0) (i32.const 104)) (then unreachable))))"#;
        let (end, rec) = run(wat.into(), start(&[], &[]), Box::new(echo));
        assert_eq!(end, Ending::Exit(0));
        assert!(calls(&rec).is_empty());
        let mut logs = rec.lock().unwrap().logs.clone();
        logs.sort();
        assert_eq!(
            logs,
            vec![
                "[wasi] wasi_snapshot_preview1.fd_nope is not implemented (ENOSYS)",
                "[wasi] wasi_snapshot_preview1.nada is not implemented (ENOSYS)",
                "[wasi] wasi_unstable.sock_accept is not implemented (ENOSYS)",
            ]
        );
        // A type that returns anything else than one i32 or nothing traps when called.
        let wat = r#"(module
            (import "wasi_snapshot_preview1" "odd" (func $odd (result i64)))
            (memory (export "memory") 1)
            (func (export "_start") (drop (call $odd))))"#;
        let (end, _) = run(wat.into(), start(&[], &[]), Box::new(echo));
        assert!(matches!(end, Ending::Trap(_)), "{end:?}");
    }

    #[test]
    fn every_known_import_is_defined_in_both_namespaces() {
        for ns in ["wasi_snapshot_preview1", "wasi_unstable"] {
            let (end, rec) = run(prog_in(ns, 1, "(nop)"), start(&[], &[]), Box::new(echo));
            assert_eq!(end, Ending::Exit(0), "{ns}");
            assert!(
                rec.lock().unwrap().logs.is_empty(),
                "{ns}: {:?}",
                rec.lock().unwrap().logs
            );
        }
    }

    #[test]
    fn linux_errnos_map_to_wasi() {
        for (linux, wasi) in [
            (2, 44),
            (13, 2),
            (11, 6),
            (9, 8),
            (999, 29),
            (0, 29),
            (22, 28),
            (131, 56),
        ] {
            assert_eq!(wasi_errno(linux), wasi, "{linux}");
        }
    }

    /// Node's `cpu0`: clocks 2 and 3 count from the run's start, not the thread's work before it.
    #[test]
    fn the_cpu_clocks_count_from_the_run() {
        for id in [2, 3] {
            let body = format!(
                "(drop (call $clock_time_get (i32.const {id}) (i64.const 0) (i32.const 64)))
                 (call $proc_exit (i32.wrap_i64 (i64.div_u (i64.load (i32.const 64)) (i64.const 1000000))))"
            );
            let state = ProgState::new(
                Box::new(FakeLink {
                    rec: Arc::default(),
                    script: Box::new(echo),
                }),
                start(&[], &[]),
                Arc::new(AtomicBool::new(false)),
            );
            let wat = prog(&body);
            let end = std::thread::Builder::new()
                .stack_size(4 << 20)
                .spawn(move || {
                    let t0 = thread_cpu_ns().unwrap();
                    while thread_cpu_ns().unwrap() - t0 < 150_000_000 {}
                    let engine = program_engine(false).unwrap();
                    let module = Module::new(&engine, &wat).unwrap();
                    let l = linker(&engine, &module).unwrap();
                    run_program(&engine, &module, &l, state)
                })
                .unwrap()
                .join()
                .unwrap();
            match end {
                Ending::Exit(ms) => assert!(ms < 100, "clock {id}: {ms} ms"),
                other => panic!("clock {id}: {other:?}"),
            }
        }
    }

    /// Node's thread-spawn returns `-wasiErrno(e)`: Linux EAGAIN (11) is WASI's 6.
    #[test]
    fn a_refused_thread_spawn_returns_a_negative_wasi_errno() {
        let wat = r#"(module (import "wasi" "thread-spawn" (func $spawn (param i32) (result i32)))
            (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
            (memory (export "memory") 1)
            (func (export "_start") (call $exit (i32.sub (i32.const 0) (call $spawn (i32.const 0))))))"#;
        let script: Script = Box::new(|op, _| {
            let err = if op == R_SPAWN { 11 } else { 0 };
            Ok(Reply { err, data: vec![] })
        });
        let (end, _) = run(wat.to_string(), start(&[], &[]), script);
        assert_eq!(end, Ending::Exit(6));
    }

    #[test]
    fn proc_exit_and_return_end_the_program() {
        let (end, _) = run_echo("(call $proc_exit (i32.const 7))");
        assert_eq!(end, Ending::Exit(7));
        let (end, _) = run_echo("(nop)");
        assert_eq!(end, Ending::Exit(0));
    }

    #[test]
    fn a_trap_reads_in_v8_words() {
        let t = |body: &str| {
            run(format!("(module (memory (export \"memory\") 1) (type $t (func)) (table 2 funcref) (func $r (call $r)) (func (export \"_start\") {body}))"), start(&[], &[]), Box::new(echo)).0
        };
        let say = |s: &str| Ending::Trap(s.to_string());
        assert_eq!(t("unreachable"), say("unreachable"));
        assert_eq!(
            t("(drop (i32.load (i32.const 70000)))"),
            say("memory access out of bounds")
        );
        assert_eq!(
            t("(drop (i32.div_s (i32.const 1) (i32.const 0)))"),
            say("divide by zero")
        );
        assert_eq!(
            t("(drop (i32.div_s (i32.const -2147483648) (i32.const -1)))"),
            say("divide result unrepresentable")
        );
        assert_eq!(
            t("(drop (i32.trunc_f32_s (f32.const nan)))"),
            say("float unrepresentable in integer range")
        );
        assert_eq!(
            t("(call_indirect (type $t) (i32.const 1))"),
            say("null function or function signature mismatch")
        );
        assert_eq!(t("(call $r)"), say("Maximum call stack size exceeded"));
    }

    #[test]
    fn the_kill_flag_ends_a_computing_program() {
        let kill = Arc::new(AtomicBool::new(false));
        let rec = Arc::new(Mutex::new(Rec::default()));
        let state = ProgState::new(
            Box::new(FakeLink {
                rec,
                script: Box::new(echo),
            }),
            start(&[], &[]),
            kill.clone(),
        );
        let engine = program_engine(false).unwrap();
        let e2 = engine.clone();
        let k2 = kill.clone();
        let killer = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(50));
            k2.store(true, Ordering::SeqCst);
            e2.increment_epoch();
        });
        let t = Instant::now();
        let end = std::thread::Builder::new()
            .stack_size(4 << 20)
            .spawn(move || {
                let module = Module::new(
                    &engine,
                    "(module (memory (export \"memory\") 1) (func (export \"_start\") (loop $l (br $l))))",
                )
                .unwrap();
                let l = linker(&engine, &module).unwrap();
                run_program(&engine, &module, &l, state)
            })
            .unwrap()
            .join()
            .unwrap();
        killer.join().unwrap();
        assert_eq!(end, Ending::Killed);
        assert!(
            t.elapsed() < Duration::from_millis(550),
            "{:?}",
            t.elapsed()
        );
    }

    #[test]
    fn a_killed_link_ends_a_waiting_call() {
        let (end, rec) = run(
            prog("(drop (call $fd_close (i32.const 9))) (call $proc_exit (i32.const 3))"),
            start(&[], &[]),
            Box::new(|_, _| Err(Killed)),
        );
        assert_eq!(end, Ending::Killed);
        assert_eq!(calls(&rec).len(), 1);
    }

    #[test]
    fn a_killed_programs_next_import_call_traps() {
        let (end, rec) = run_in_thread(
            prog("(drop (call $fd_close (i32.const 9))) (call $proc_exit (i32.const 3))"),
            start(&[], &[]),
            Arc::new(AtomicBool::new(true)),
            Box::new(echo),
        );
        assert_eq!(end, Ending::Killed);
        assert!(calls(&rec).is_empty());
    }

    #[test]
    fn bad_pointers_get_efault() {
        let exit = |body: &str| {
            let (end, rec) = run_echo(&format!("(call $proc_exit {body})"));
            assert!(calls(&rec).is_empty(), "{body}");
            end
        };
        // iovecs past the end, a buffer past the end, an output pointer past the end, a huge path.
        assert_eq!(
            exit("(call $fd_read (i32.const 0) (i32.const -16) (i32.const 2) (i32.const 0))"),
            Ending::Exit(21)
        );
        assert_eq!(
            exit("(call $fd_read (i32.const 0) (i32.const 262140) (i32.const 1) (i32.const 0))"),
            Ending::Exit(21)
        );
        assert_eq!(
            exit("(call $fd_write (i32.const 1) (i32.const 0) (i32.const 0) (i32.const -2))"),
            Ending::Exit(21)
        );
        assert_eq!(
            exit("(call $path_unlink_file (i32.const 3) (i32.const 262000) (i32.const 500))"),
            Ending::Exit(21)
        );
        assert_eq!(
            exit(
                "(call $path_open (i32.const 3) (i32.const 0) (i32.const -1) (i32.const 8) (i32.const 0) (i64.const 0) (i64.const 0) (i32.const 0) (i32.const 0))"
            ),
            Ending::Exit(21)
        );
        assert_eq!(
            exit("(call $fd_filestat_get (i32.const 3) (i32.const 262100))"),
            Ending::Exit(21)
        );
        assert_eq!(
            exit(
                "(call $poll_oneoff (i32.const 262100) (i32.const 0) (i32.const 1) (i32.const 0))"
            ),
            Ending::Exit(21)
        );
        assert_eq!(
            exit("(call $args_get (i32.const -1) (i32.const 0))"),
            Ending::Exit(0),
            "no args: nothing to write"
        );
        assert_eq!(
            exit("(call $random_get (i32.const 0) (i32.const -1))"),
            Ending::Exit(21)
        );
        assert_eq!(
            exit("(call $clock_time_get (i32.const 0) (i64.const 0) (i32.const 262143))"),
            Ending::Exit(21)
        );
        // A count that cannot be a list.
        assert_eq!(
            exit("(call $fd_read (i32.const 0) (i32.const 0) (i32.const 100000) (i32.const 0))"),
            Ending::Exit(28)
        );
    }

    #[test]
    fn writes_are_cut_to_max_io() {
        let body = "(i32.store (i32.const 0) (i32.const 1000)) (i32.store (i32.const 4) (i32.const 2097152))
            (drop (call $fd_write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))";
        let (end, rec) = run(
            prog_in("wasi_snapshot_preview1", 40, body),
            start(&[], &[]),
            Box::new(echo),
        );
        assert_eq!(end, Ending::Exit(0));
        assert_eq!(calls(&rec)[0].1.len(), 4 + MAX_IO);
    }

    #[test]
    fn program_clock_keeps_the_best_offset_for_10_s() {
        let t0 = Instant::now();
        let at = |s: u64| t0 + Duration::from_secs(s);
        let base = 1_000_000_000_000i128;
        let mut best = None;
        // A guest monotonic reading `off` ns ahead of base + the host clock, realtime 1000 ns ahead of it.
        let mut read = |s: u64, off: i128| {
            let mono = (host_ns(at(s)) + base + off) as u64;
            program_clock(&mut best, mono + 1000, mono, at(s))
        };
        let c = read(0, 5);
        assert_eq!((c.mono, c.real), (base + 5, base + 5 + 1000));
        let c = read(5, 3);
        assert_eq!(
            (c.mono, c.real),
            (base + 5, base + 5 + 1000),
            "the larger offset stays within 10 s"
        );
        let c = read(16, 3);
        assert_eq!(
            (c.mono, c.real),
            (base + 3, base + 3 + 1000),
            "after 10 s the new reading counts"
        );
    }

    #[test]
    fn reply_limits_follow_the_request() {
        assert_eq!(reply_limit(R_READ, &le32(&[0, 16])), 80);
        assert_eq!(reply_limit(R_PREAD, &le32(&[0, 16, 0, 0])), 80);
        assert_eq!(reply_limit(R_RECV, &le32(&[0, 100, 0])), 164);
        assert_eq!(reply_limit(R_READDIR, &le32(&[0, 4096, 0, 0])), 4160);
        assert_eq!(reply_limit(R_POLL, &le32(&[10, 2, 0, 1, 0, 1])), 128);
        assert_eq!(reply_limit(R_CLOSE, &le32(&[3])), 4_096);
        assert_eq!(reply_limit(R_READ, &[]), 64);
        assert_eq!(reply_limit(999, &[]), 4_096);
    }

    #[test]
    fn random_replies_never_panic() {
        // Every import but proc_exit, called with arguments that the program reads from its argv.
        let calls_wat: Vec<_> = SIGS.iter().filter(|(n, _)| *n != "proc_exit").collect();
        let mut body = String::from("(drop (call $args_get (i32.const 1000) (i32.const 8192)))\n");
        let mut slot = 8192;
        for (name, params) in &calls_wat {
            body += &format!("(drop (call ${name}");
            for p in params.split_whitespace() {
                body += &format!(" ({p}.load (i32.const {slot}))");
                slot += 8;
            }
            body += "))\n";
        }
        let wat = prog(&body);
        let bytes = slot - 8192;
        let mut rng = Rng::new(0x7a51);
        let mut finished = 0;
        for _ in 0..500 {
            let mut arg = Vec::new();
            for _ in 0..bytes / 4 {
                let v = match rng.below(10) {
                    0..=4 => rng.below(256),
                    5..=7 => rng.below(262_160),
                    8 => rng.below(u64::from(u32::MAX) + 1),
                    _ => 0,
                } as u32;
                arg.extend_from_slice(&v.to_le_bytes());
            }
            let mut st = start(&[], &[]);
            st.args = vec![arg];
            let mut seed = Rng::new(rng.next());
            let script: Script = Box::new(move |op, req| {
                let err = if seed.below(3) == 0 {
                    seed.below(140) as u32
                } else {
                    0
                };
                let n = seed.below(reply_limit(op, req) as u64 + 1) as usize;
                let data = (0..n).map(|_| seed.next() as u8).collect();
                if seed.below(2000) == 0 {
                    Err(Killed)
                } else {
                    Ok(Reply { err, data })
                }
            });
            let (end, _) = run(wat.clone(), st, script);
            assert!(
                matches!(end, Ending::Exit(0) | Ending::Killed | Ending::Trap(_)),
                "{end:?}"
            );
            finished += usize::from(end == Ending::Exit(0));
        }
        assert!(finished > 400, "most runs reach the end: {finished}");
    }
}
