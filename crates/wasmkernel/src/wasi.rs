// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The WASI preview 1 subset that the kernel imports, as plain functions over guest memory.
//! They do what `js/core/wasi.ts` does.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use crate::clock::MachineClock;
use crate::console::{Control, Output};
use crate::mem::{EFAULT, Fault, GuestMem};

pub(crate) const ESUCCESS: i32 = 0;
pub(crate) const EAGAIN: i32 = 6;
pub(crate) const EBADF: i32 = 8;
pub(crate) const EINVAL: i32 = 28;
// WASI errno, not Linux's (2).
pub(crate) const ENOENT: i32 = 44;
pub(crate) const ENOTDIR: i32 = 54;
pub(crate) const EROFS: i32 = 69;
const EIO: i32 = 29;
const EMFILE: i32 = 33;

/// The preopened `/`; files opened in it get fd 4 and up.
const ROOT_FD: u32 = 3;
const FIRST_FILE_FD: u32 = 4;
/// Open files at most, and iovecs or subscriptions in one call (Linux's UIO_MAXIOV).
const MAX_FILES: u32 = 1024;
const MAX_ENTRIES: u32 = 1024;

const CLOCK_REALTIME: u32 = 0;
const EVENTTYPE_CLOCK: u8 = 0;
const EVENTTYPE_FD_READ: u8 = 1;
const EVENTTYPE_FD_WRITE: u8 = 2;
const SUBCLOCK_ABSTIME: u8 = 1;
const FILETYPE_CHARACTER_DEVICE: u8 = 2;
const FILETYPE_DIRECTORY: u8 = 3;
const FILETYPE_REGULAR_FILE: u8 = 4;
const OFLAGS_CREAT: u32 = 1;
const OFLAGS_DIRECTORY: u32 = 2;
const OFLAGS_TRUNC: u32 = 8;

pub(crate) struct WasiState {
    pub args: Vec<Vec<u8>>,
    pub initrd: Option<Arc<[u8]>>,
    pub clock: MachineClock,
    /// The idle waits of `poll_oneoff` (calls with nothing ready), for `--stats`.
    pub idles: u64,
    /// Open initrd fds and their read positions.
    files: BTreeMap<u32, usize>,
}

impl WasiState {
    pub(crate) fn new(cmdline: &str, initrd: Option<Arc<[u8]>>, clock: MachineClock) -> Self {
        let mut args = vec![b"vmlinux".to_vec()];
        if !cmdline.is_empty() {
            args.push(cmdline.as_bytes().to_vec());
        }
        Self {
            args,
            initrd,
            clock,
            idles: 0,
            files: BTreeMap::new(),
        }
    }

    fn now_ns(&self, real: bool) -> u64 {
        let d = if real {
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
        } else {
            Duration::from_nanos(self.clock.monotonic_ns())
        };
        u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
    }

    fn initrd(&self) -> &[u8] {
        self.initrd.as_deref().unwrap_or_default()
    }
}

fn errno(r: Result<(), Fault>) -> i32 {
    match r {
        Ok(()) => ESUCCESS,
        Err(Fault) => EFAULT,
    }
}

pub(crate) fn args_sizes_get(m: &mut GuestMem, st: &WasiState, argc: u32, size: u32) -> i32 {
    let bytes: usize = st.args.iter().map(|a| a.len() + 1).sum();
    let (Ok(count), Ok(bytes)) = (u32::try_from(st.args.len()), u32::try_from(bytes)) else {
        return EINVAL;
    };
    errno(
        m.write_u32(argc.into(), count)
            .and_then(|()| m.write_u32(size.into(), bytes)),
    )
}

pub(crate) fn args_get(m: &mut GuestMem, st: &WasiState, argv: u32, buf: u32) -> i32 {
    let mut at = u64::from(buf);
    for (i, a) in st.args.iter().enumerate() {
        let Ok(ptr) = u32::try_from(at) else {
            return EFAULT;
        };
        if m.write_u32(u64::from(argv) + 4 * i as u64, ptr).is_err() {
            return EFAULT;
        }
        let Ok(dst) = m.get_mut(at, a.len() as u64 + 1) else {
            return EFAULT;
        };
        if let Some((nul, s)) = dst.split_last_mut() {
            s.copy_from_slice(a);
            *nul = 0;
        }
        at += a.len() as u64 + 1;
    }
    ESUCCESS
}

/// Id 0 is the wall clock; ids 1 to 3 are the machine's monotonic clock.
pub(crate) fn clock_time_get(m: &mut GuestMem, st: &WasiState, id: u32, out: u32) -> i32 {
    if id > 3 {
        return EINVAL;
    }
    errno(m.write_u64(out.into(), st.now_ns(id == CLOCK_REALTIME)))
}

pub(crate) fn random_get(m: &mut GuestMem, buf: u32, len: u32) -> i32 {
    let Ok(dst) = m.get_mut(buf.into(), len.into()) else {
        return EFAULT;
    };
    for chunk in dst.chunks_mut(256) {
        // SAFETY: chunk is valid for writes of chunk.len() bytes, at most getentropy's 256.
        if unsafe { libc::getentropy(chunk.as_mut_ptr().cast(), chunk.len()) } != 0 {
            return EIO;
        }
    }
    ESUCCESS
}

/// The (pointer, length) of each iovec, every buffer checked, and their total.
fn iovecs(m: &GuestMem, iovs: u32, n: u32) -> Result<(Vec<(u64, u32)>, u32), i32> {
    if n > MAX_ENTRIES {
        return Err(EINVAL);
    }
    let mut list = Vec::with_capacity(n as usize);
    let mut total = 0u64;
    for i in 0..u64::from(n) {
        let at = u64::from(iovs) + 8 * i;
        let (Ok(p), Ok(len)) = (m.read_u32(at), m.read_u32(at + 4)) else {
            return Err(EFAULT);
        };
        // A zero-length iovec is skipped, wherever it points (as in js/core/wasi.ts).
        if len > 0 && m.get(p.into(), len.into()).is_err() {
            return Err(EFAULT);
        }
        total += u64::from(len);
        list.push((u64::from(p), len));
    }
    let total = u32::try_from(total).map_err(|_| EINVAL)?;
    Ok((list, total))
}

/// fd 1 and 2 only; the full count is reported even after the sink failed.
pub(crate) fn fd_write(
    m: &mut GuestMem,
    out: &Output,
    fd: u32,
    iovs: u32,
    n: u32,
    nwritten: u32,
) -> i32 {
    write_to(m, Some(out), fd, iovs, n, nwritten)
}

/// `fd_write` that drops the bytes and answers as if they went out (discard mode).
pub(crate) fn fd_write_dropped(m: &mut GuestMem, fd: u32, iovs: u32, n: u32, nwritten: u32) -> i32 {
    write_to(m, None, fd, iovs, n, nwritten)
}

fn write_to(
    m: &mut GuestMem,
    out: Option<&Output>,
    fd: u32,
    iovs: u32,
    n: u32,
    nwritten: u32,
) -> i32 {
    if fd != 1 && fd != 2 {
        return EBADF;
    }
    let (list, total) = match iovecs(m, iovs, n) {
        Ok(v) => v,
        Err(e) => return e,
    };
    if m.get(nwritten.into(), 4).is_err() {
        return EFAULT;
    }
    for (p, len) in list {
        if len > 0 {
            let Ok(data) = m.get(p, len.into()) else {
                return EFAULT;
            };
            if let Some(out) = out {
                out.write(fd, data);
            }
        }
    }
    errno(m.write_u32(nwritten.into(), total))
}

/// fd 0 gives queued input or `EAGAIN`, never 0 bytes: an ended input is not reported (js/cli.ts).
pub(crate) fn fd_read(
    m: &mut GuestMem,
    st: &mut WasiState,
    ctl: &Control,
    fd: u32,
    iovs: u32,
    n: u32,
    nread: u32,
) -> i32 {
    if fd != 0 && !st.files.contains_key(&fd) {
        return EBADF;
    }
    let (list, _) = match iovecs(m, iovs, n) {
        Ok(v) => v,
        Err(e) => return e,
    };
    if m.get(nread.into(), 4).is_err() {
        return EFAULT;
    }
    let mut total = 0usize;
    if fd == 0 {
        for (p, len) in list {
            // `iovecs` did not check where an empty one points.
            if len == 0 {
                continue;
            }
            let Ok(dst) = m.get_mut(p, len.into()) else {
                return EFAULT;
            };
            let got = ctl.read_input(dst.len());
            let k = got.len().min(dst.len());
            dst[..k].copy_from_slice(&got[..k]);
            total += k;
            if k < dst.len() {
                break;
            }
        }
        if total == 0 {
            return EAGAIN;
        }
    } else {
        let data: &[u8] = st.initrd.as_deref().unwrap_or_default();
        let Some(pos) = st.files.get_mut(&fd) else {
            return EBADF;
        };
        for (p, len) in list {
            if len == 0 {
                continue;
            }
            let Ok(dst) = m.get_mut(p, len.into()) else {
                return EFAULT;
            };
            let rest = data.get(*pos..).unwrap_or_default();
            let k = rest.len().min(dst.len());
            dst[..k].copy_from_slice(&rest[..k]);
            *pos += k;
            total += k;
            if k < dst.len() {
                break;
            }
        }
    }
    // At most the iovec total, which fits a u32.
    errno(m.write_u32(nread.into(), total as u32))
}

pub(crate) fn fd_close(st: &mut WasiState, fd: u32) -> i32 {
    if st.files.remove(&fd).is_some() {
        ESUCCESS
    } else {
        EBADF
    }
}

pub(crate) fn fd_filestat_get(m: &mut GuestMem, st: &WasiState, fd: u32, buf: u32) -> i32 {
    let (kind, size) = match fd {
        0..=2 => (FILETYPE_CHARACTER_DEVICE, 0),
        ROOT_FD => (FILETYPE_DIRECTORY, 0),
        _ if st.files.contains_key(&fd) => (FILETYPE_REGULAR_FILE, st.initrd().len() as u64),
        _ => return EBADF,
    };
    let Ok(b) = m.get_mut(buf.into(), 64) else {
        return EFAULT;
    };
    b.fill(0);
    b[16] = kind;
    b[24..32].copy_from_slice(&1u64.to_le_bytes());
    b[32..40].copy_from_slice(&size.to_le_bytes());
    ESUCCESS
}

pub(crate) fn fd_prestat_get(m: &mut GuestMem, fd: u32, buf: u32) -> i32 {
    if fd != ROOT_FD {
        return EBADF;
    }
    errno(
        m.write_u32(buf.into(), 0)
            .and_then(|()| m.write_u32(u64::from(buf) + 4, 1)),
    )
}

pub(crate) fn fd_prestat_dir_name(m: &mut GuestMem, fd: u32, path: u32, len: u32) -> i32 {
    if fd != ROOT_FD {
        return EBADF;
    }
    let name = &b"/"[..len.min(1) as usize];
    match m.get_mut(path.into(), name.len() as u64) {
        Ok(dst) => {
            dst.copy_from_slice(name);
            ESUCCESS
        }
        Err(Fault) => EFAULT,
    }
}

/// The name without its leading `./` and `/` (js/core/wasi.ts: `^(\.?\/)+`).
fn strip(mut name: &[u8]) -> &[u8] {
    loop {
        name = match name {
            [b'.', b'/', rest @ ..] | [b'/', rest @ ..] => rest,
            _ => return name,
        };
    }
}

/// Only `initrd` in fd 3, read-only (js/core/wasi.ts order of checks).
pub(crate) fn path_open(
    m: &mut GuestMem,
    st: &mut WasiState,
    dirfd: u32,
    path: u32,
    path_len: u32,
    oflags: u32,
    opened: u32,
) -> i32 {
    if dirfd != ROOT_FD {
        return if dirfd <= 2 || st.files.contains_key(&dirfd) {
            ENOTDIR
        } else {
            EBADF
        };
    }
    if oflags & (OFLAGS_CREAT | OFLAGS_TRUNC) != 0 {
        return EROFS;
    }
    let Ok(name) = m.get(path.into(), path_len.into()) else {
        return EFAULT;
    };
    if st.initrd.is_none() || strip(name) != b"initrd" {
        return ENOENT;
    }
    if oflags & OFLAGS_DIRECTORY != 0 {
        return ENOTDIR;
    }
    let free = (FIRST_FILE_FD..FIRST_FILE_FD + MAX_FILES).find(|fd| !st.files.contains_key(fd));
    let Some(fd) = free else { return EMFILE };
    if m.write_u32(opened.into(), fd).is_err() {
        return EFAULT;
    }
    st.files.insert(fd, 0);
    ESUCCESS
}

enum Sub {
    Clock { real: bool, deadline: u64 },
    Fd { tag: u8, fd: u32 },
}

/// The subscriptions as (userdata, what), relative deadlines taken from one reading of the clocks.
fn subscriptions(m: &GuestMem, st: &WasiState, at: u32, n: u32) -> Result<Vec<(u64, Sub)>, Fault> {
    let (mono, real) = (st.now_ns(false), st.now_ns(true));
    let mut list = Vec::with_capacity(n as usize);
    for i in 0..u64::from(n) {
        let b = u64::from(at) + 48 * i;
        let userdata = m.read_u64(b)?;
        let tag = m.get(b + 8, 1)?[0];
        let sub = if tag == EVENTTYPE_CLOCK {
            // Any id but 0 is the monotonic clock here, as in js/core/wasi.ts.
            let real_clock = m.read_u32(b + 16)? == CLOCK_REALTIME;
            let timeout = m.read_u64(b + 24)?;
            let deadline = if m.get(b + 40, 1)?[0] & SUBCLOCK_ABSTIME != 0 {
                timeout
            } else {
                (if real_clock { real } else { mono }).saturating_add(timeout)
            };
            Sub::Clock {
                real: real_clock,
                deadline,
            }
        } else {
            Sub::Fd {
                tag,
                fd: m.read_u32(b + 16)?,
            }
        };
        list.push((userdata, sub));
    }
    Ok(list)
}

/// The (error, nbytes) of an fd subscription, or None while stdin is empty.
fn fd_event(st: &WasiState, ctl: &Control, tag: u8, fd: u32) -> Option<(u16, u64)> {
    let open = st.files.get(&fd);
    match (tag, fd, open) {
        (EVENTTYPE_FD_READ, 0, _) => match ctl.queued() {
            0 => None,
            q => Some((0, q as u64)),
        },
        (EVENTTYPE_FD_READ, _, Some(&pos)) => {
            Some((0, st.initrd().len().saturating_sub(pos) as u64))
        }
        (EVENTTYPE_FD_WRITE, 1 | 2, _) | (EVENTTYPE_FD_WRITE, _, Some(_)) => Some((0, 0)),
        _ => Some((EBADF as u16, 0)),
    }
}

/// Writes an event for each subscription that is ready now and returns how many.
fn ready(
    m: &mut GuestMem,
    st: &WasiState,
    ctl: &Control,
    subs: &[(u64, Sub)],
    out: u32,
) -> Result<u32, Fault> {
    let mut count = 0u32;
    for (userdata, sub) in subs {
        let (tag, event) = match *sub {
            Sub::Clock { real, deadline } => (
                EVENTTYPE_CLOCK,
                (st.now_ns(real) >= deadline).then_some((0, 0)),
            ),
            Sub::Fd { tag, fd } => (tag, fd_event(st, ctl, tag, fd)),
        };
        let Some((error, nbytes)) = event else {
            continue;
        };
        let e = m.get_mut(u64::from(out) + 32 * u64::from(count), 32)?;
        e.fill(0);
        e[0..8].copy_from_slice(&userdata.to_le_bytes());
        e[8..10].copy_from_slice(&error.to_le_bytes());
        e[10] = tag;
        e[16..24].copy_from_slice(&nbytes.to_le_bytes());
        count += 1;
    }
    Ok(count)
}

/// Returns at once when something is ready; otherwise blocks the thread in `Control::wait_idle`
/// until a clock deadline, input, a resize or a stop, and with `watch` (CPU 0's interrupt word,
/// while `irq0` watches it) also until another CPU raises that word. It may return with zero
/// events.
#[allow(clippy::too_many_arguments)]
pub(crate) fn poll_oneoff(
    m: &mut GuestMem,
    st: &mut WasiState,
    ctl: &Control,
    watch: Option<u64>,
    subs: u32,
    events: u32,
    n: u32,
    nevents: u32,
) -> i32 {
    if n == 0 || n > MAX_ENTRIES {
        return EINVAL;
    }
    // Every output is checked before the wait.
    if m.get(events.into(), 32 * u64::from(n)).is_err() || m.get(nevents.into(), 4).is_err() {
        return EFAULT;
    }
    let Ok(list) = subscriptions(m, st, subs, n) else {
        return EFAULT;
    };
    let mut count = match ready(m, st, ctl, &list, events) {
        Ok(c) => c,
        Err(Fault) => return EFAULT,
    };
    if count == 0 {
        let wait = list
            .iter()
            .filter_map(|(_, s)| match *s {
                Sub::Clock { real, deadline } => Some(deadline.saturating_sub(st.now_ns(real))),
                Sub::Fd { .. } => None,
            })
            .min();
        st.idles += 1;
        let timeout = wait.map(Duration::from_nanos);
        match watch {
            Some(w) => ctl.wait_idle_watched(timeout, &|| m.load_u32(w).is_ok_and(|v| v != 0)),
            None => ctl.wait_idle(timeout),
        };
        count = match ready(m, st, ctl, &list, events) {
            Ok(c) => c,
            Err(Fault) => return EFAULT,
        };
    }
    errno(m.write_u32(nevents.into(), count))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::MachineClock;
    use crate::console::{Control, Exit, Output};
    use std::io::{self, Write};
    use std::sync::{Arc, Mutex};
    use std::thread;
    use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

    fn mem() -> Vec<u8> {
        vec![0; 64 << 10]
    }

    fn state(cmdline: &str, initrd: Option<&[u8]>) -> WasiState {
        WasiState::new(cmdline, initrd.map(Arc::from), MachineClock::new())
    }

    fn iov(m: &mut GuestMem, at: u32, ptr: u32, len: u32) {
        m.write_u32(at.into(), ptr).unwrap();
        m.write_u32(u64::from(at) + 4, len).unwrap();
    }

    /// A relative clock on the monotonic clock (id 1).
    fn sub_clock(m: &mut GuestMem, at: u32, userdata: u64, ns: u64) {
        let a = u64::from(at);
        m.get_mut(a, 48).unwrap().fill(0);
        m.write_u64(a, userdata).unwrap();
        m.write_u32(a + 16, 1).unwrap();
        m.write_u64(a + 24, ns).unwrap();
    }

    fn sub_fd(m: &mut GuestMem, at: u32, userdata: u64, tag: u8, fd: u32) {
        let a = u64::from(at);
        m.get_mut(a, 48).unwrap().fill(0);
        m.write_u64(a, userdata).unwrap();
        m.get_mut(a + 8, 1).unwrap()[0] = tag;
        m.write_u32(a + 16, fd).unwrap();
    }

    fn sub_stdin(m: &mut GuestMem, at: u32, userdata: u64) {
        sub_fd(m, at, userdata, 1, 0);
    }

    /// (userdata, error, type, nbytes) of event `i` at `at`.
    fn event(m: &GuestMem, at: u32, i: u32) -> (u64, u16, u8, u64) {
        let e = m.get(u64::from(at) + 32 * u64::from(i), 32).unwrap();
        (
            u64::from_le_bytes(e[0..8].try_into().unwrap()),
            u16::from_le_bytes(e[8..10].try_into().unwrap()),
            e[10],
            u64::from_le_bytes(e[16..24].try_into().unwrap()),
        )
    }

    fn events(m: &GuestMem, at: u32, nevents: u32) -> Vec<(u64, u16, u8, u64)> {
        (0..m.read_u32(nevents.into()).unwrap())
            .map(|i| event(m, at, i))
            .collect()
    }

    #[derive(Clone, Default)]
    struct Sink(Arc<Mutex<Vec<u8>>>);

    impl Write for Sink {
        fn write(&mut self, b: &[u8]) -> io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(b);
            Ok(b.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    struct Broken;

    impl Write for Broken {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::ErrorKind::BrokenPipe.into())
        }
        fn flush(&mut self) -> io::Result<()> {
            Err(io::ErrorKind::BrokenPipe.into())
        }
    }

    #[test]
    fn args_are_vmlinux_and_the_command_line() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let st = state("console=hvc0 rdinit=/init", None);
        assert_eq!(
            st.args,
            [b"vmlinux".to_vec(), b"console=hvc0 rdinit=/init".to_vec()]
        );
        assert_eq!(args_sizes_get(&mut m, &st, 0, 4), ESUCCESS);
        assert_eq!((m.read_u32(0), m.read_u32(4)), (Ok(2), Ok(8 + 26)));
        assert_eq!(args_get(&mut m, &st, 16, 100), ESUCCESS);
        assert_eq!((m.read_u32(16), m.read_u32(20)), (Ok(100), Ok(108)));
        assert_eq!(
            m.get(100, 34).unwrap(),
            b"vmlinux\0console=hvc0 rdinit=/init\0"
        );

        let st = state("", None);
        assert_eq!(args_sizes_get(&mut m, &st, 0, 4), ESUCCESS);
        assert_eq!((m.read_u32(0), m.read_u32(4)), (Ok(1), Ok(8)));
        assert_eq!(args_get(&mut m, &st, 16, 200), ESUCCESS);
        assert_eq!(m.read_u32(16), Ok(200));
        assert_eq!(m.get(200, 8).unwrap(), b"vmlinux\0");
    }

    #[test]
    fn clocks() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let clock = MachineClock::new();
        clock.set_monotonic_ms(5000.0);
        let st = WasiState::new("", None, clock);
        let mut last = 0;
        for _ in 0..3 {
            for id in 1..=3 {
                assert_eq!(clock_time_get(&mut m, &st, id, 8), ESUCCESS);
                let v = m.read_u64(8).unwrap();
                assert!(v >= last, "clock {id} went back: {v} < {last}");
                last = v;
            }
        }
        assert!(
            last >= 5_000_000_000,
            "the monotonic clock starts at the set value"
        );

        assert_eq!(clock_time_get(&mut m, &st, 0, 8), ESUCCESS);
        let wall = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos() as u64;
        assert!(m.read_u64(8).unwrap().abs_diff(wall) < 5_000_000_000);

        m.write_u64(8, 77).unwrap();
        assert_eq!(clock_time_get(&mut m, &st, 4, 8), EINVAL);
        assert_eq!(clock_time_get(&mut m, &st, u32::MAX, 8), EINVAL);
        assert_eq!(m.read_u64(8), Ok(77));
    }

    #[test]
    fn random_fills_the_buffer() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        assert_eq!(random_get(&mut m, 0, 1000), ESUCCESS);
        assert_eq!(random_get(&mut m, 1000, 1000), ESUCCESS);
        assert_eq!(random_get(&mut m, 2000, 0), ESUCCESS);
        let (a, z) = (m.get(0, 1000).unwrap(), m.get(1000, 1000).unwrap());
        assert_ne!(a, z);
        assert!(a.iter().any(|&x| x != 0) && z.iter().any(|&x| x != 0));
    }

    #[test]
    fn output_goes_to_the_sink_and_panic_text_is_kept() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let sink = Sink::default();
        let out = Output::new(Box::new(sink.clone()));
        m.get_mut(1000, 3).unwrap().copy_from_slice(b"abc");
        iov(&mut m, 0, 1000, 2);
        iov(&mut m, 8, 1002, 1);
        assert_eq!(fd_write(&mut m, &out, 1, 0, 2, 100), ESUCCESS);
        assert_eq!(*sink.0.lock().unwrap(), b"abc");
        assert_eq!(m.read_u32(100), Ok(3));

        let text: Vec<u8> = (0..5000).map(|i| b'a' + (i % 26) as u8).collect();
        m.get_mut(2000, 5000).unwrap().copy_from_slice(&text);
        iov(&mut m, 0, 2000, 5000);
        assert_eq!(fd_write(&mut m, &out, 2, 0, 1, 100), ESUCCESS);
        assert_eq!(m.read_u32(100), Ok(5000));
        assert_eq!(out.panic_text().as_bytes(), &text[5000 - 4096..]);
        assert_eq!(sink.0.lock().unwrap().len(), 3, "fd 2 is kept, not printed");

        // The tail runs across writes and is trimmed.
        let out2 = Output::new(Box::new(io::sink()));
        m.get_mut(3000, 29)
            .unwrap()
            .copy_from_slice(b"  Kernel panic - not syncing\n");
        iov(&mut m, 0, 3000, 17);
        iov(&mut m, 8, 3017, 12);
        assert_eq!(fd_write(&mut m, &out2, 2, 0, 2, 100), ESUCCESS);
        assert_eq!(out2.panic_text(), "Kernel panic - not syncing");

        for fd in [0, 3, 4, 5] {
            assert_eq!(fd_write(&mut m, &out, fd, 0, 1, 100), EBADF);
        }

        let out = Output::new(Box::new(Broken));
        assert!(!out.closed());
        iov(&mut m, 0, 1000, 3);
        for _ in 0..2 {
            m.write_u32(100, 0).unwrap();
            assert_eq!(fd_write(&mut m, &out, 1, 0, 1, 100), ESUCCESS);
            assert_eq!(m.read_u32(100), Ok(3));
            assert!(out.closed());
        }
    }

    #[test]
    fn console_input() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let mut st = state("", None);
        let ctl = Control::new();
        iov(&mut m, 0, 1000, 3);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 1, 100), EAGAIN);
        ctl.push_input(b"hello");
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 1, 100), ESUCCESS);
        assert_eq!(
            (m.read_u32(100), m.get(1000, 3).unwrap()),
            (Ok(3), &b"hel"[..])
        );
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 1, 100), ESUCCESS);
        assert_eq!(
            (m.read_u32(100), m.get(1000, 2).unwrap()),
            (Ok(2), &b"lo"[..])
        );
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 1, 100), EAGAIN);

        // Two iovecs; then never success with 0 bytes, not even for no iovec or an empty one.
        ctl.push_input(b"world");
        iov(&mut m, 0, 2000, 2);
        iov(&mut m, 8, 2010, 10);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 2, 100), ESUCCESS);
        assert_eq!(m.read_u32(100), Ok(5));
        assert_eq!(
            (m.get(2000, 2).unwrap(), m.get(2010, 3).unwrap()),
            (&b"wo"[..], &b"rld"[..])
        );
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 0, 100), EAGAIN);
        ctl.push_input(b"!");
        iov(&mut m, 0, 1000, 0);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 1, 100), EAGAIN);
        assert_eq!(ctl.queued(), 1);

        for fd in [1, 2, 3, 4] {
            assert_eq!(fd_read(&mut m, &mut st, &ctl, fd, 0, 1, 100), EBADF);
        }
    }

    #[test]
    fn initrd_is_one_file_in_the_preopened_root() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let data: Vec<u8> = (0..100u8).map(|i| i.wrapping_mul(37)).collect();
        let mut st = state("", Some(&data));
        let ctl = Control::new();

        assert_eq!(fd_prestat_get(&mut m, 3, 0), ESUCCESS);
        assert_eq!((m.read_u32(0), m.read_u32(4)), (Ok(0), Ok(1)));
        assert_eq!(fd_prestat_dir_name(&mut m, 3, 8, 1), ESUCCESS);
        assert_eq!(m.get(8, 1).unwrap(), b"/");
        for fd in [0, 2, 4, 5] {
            assert_eq!(fd_prestat_get(&mut m, fd, 0), EBADF);
            assert_eq!(fd_prestat_dir_name(&mut m, fd, 8, 1), EBADF);
        }

        m.get_mut(200, 6).unwrap().copy_from_slice(b"initrd");
        assert_eq!(path_open(&mut m, &mut st, 3, 200, 6, 0, 300), ESUCCESS);
        assert_eq!(m.read_u32(300), Ok(4));
        assert_eq!(fd_filestat_get(&mut m, &st, 4, 400), ESUCCESS);
        assert_eq!((m.get(416, 1).unwrap()[0], m.read_u64(432)), (4, Ok(100)));
        assert_eq!(fd_filestat_get(&mut m, &st, 3, 400), ESUCCESS);
        assert_eq!(m.get(416, 1).unwrap()[0], 3);
        assert_eq!(fd_filestat_get(&mut m, &st, 0, 400), ESUCCESS);
        assert_eq!(m.get(416, 1).unwrap()[0], 2);
        assert_eq!(fd_filestat_get(&mut m, &st, 9, 400), EBADF);

        let mut got = Vec::new();
        loop {
            iov(&mut m, 0, 1000, 7);
            assert_eq!(fd_read(&mut m, &mut st, &ctl, 4, 0, 1, 100), ESUCCESS);
            let n = m.read_u32(100).unwrap();
            if n == 0 {
                break;
            }
            got.extend_from_slice(m.get(1000, n.into()).unwrap());
        }
        assert_eq!(got, data);

        // A second open has its own position.
        m.get_mut(210, 8).unwrap().copy_from_slice(b"./initrd");
        assert_eq!(path_open(&mut m, &mut st, 3, 210, 8, 0, 300), ESUCCESS);
        assert_eq!(m.read_u32(300), Ok(5));
        iov(&mut m, 0, 1000, 7);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 5, 0, 1, 100), ESUCCESS);
        assert_eq!(
            (m.read_u32(100), m.get(1000, 7).unwrap()),
            (Ok(7), &data[..7])
        );

        assert_eq!(fd_close(&mut st, 4), ESUCCESS);
        assert_eq!(fd_close(&mut st, 4), EBADF);
        assert_eq!(fd_close(&mut st, 3), EBADF);
        m.get_mut(220, 7).unwrap().copy_from_slice(b"/initrd");
        assert_eq!(path_open(&mut m, &mut st, 3, 220, 7, 0, 300), ESUCCESS);
        assert_eq!(m.read_u32(300), Ok(4), "the lowest free fd");

        m.get_mut(230, 5).unwrap().copy_from_slice(b"other");
        assert_eq!(path_open(&mut m, &mut st, 3, 230, 5, 0, 300), ENOENT);
        assert_eq!(path_open(&mut m, &mut st, 3, 200, 6, 1, 300), EROFS);
        assert_eq!(path_open(&mut m, &mut st, 3, 200, 6, 8, 300), EROFS);
        assert_eq!(path_open(&mut m, &mut st, 3, 200, 6, 2, 300), ENOTDIR);
        assert_eq!(path_open(&mut m, &mut st, 0, 200, 6, 0, 300), ENOTDIR);
        assert_eq!(path_open(&mut m, &mut st, 9, 200, 6, 0, 300), EBADF);

        let mut st = state("", None);
        assert_eq!(path_open(&mut m, &mut st, 3, 200, 6, 0, 300), ENOENT);
    }

    #[test]
    fn poll_returns_at_once_when_something_is_ready() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let mut st = state("", None);
        let ctl = Control::new();
        sub_clock(&mut m, 0, 1, 0);
        sub_stdin(&mut m, 48, 2);
        let t = Instant::now();
        assert_eq!(
            poll_oneoff(&mut m, &mut st, &ctl, None, 0, 1000, 2, 2000),
            ESUCCESS
        );
        assert!(t.elapsed() < Duration::from_millis(250));
        assert_eq!(events(&m, 1000, 2000), [(1, 0, 0, 0)]);

        ctl.push_input(b"xyz");
        assert_eq!(
            poll_oneoff(&mut m, &mut st, &ctl, None, 0, 1000, 2, 2000),
            ESUCCESS
        );
        assert!(events(&m, 1000, 2000).contains(&(2, 0, 1, 3)));

        // fd 1 is writable at once; an unknown fd is an event with EBADF.
        sub_fd(&mut m, 0, 5, 2, 1);
        sub_fd(&mut m, 48, 6, 1, 9);
        assert_eq!(
            poll_oneoff(&mut m, &mut st, &ctl, None, 0, 1000, 2, 2000),
            ESUCCESS
        );
        assert_eq!(
            events(&m, 1000, 2000),
            [(5, 0, 2, 0), (6, EBADF as u16, 1, 0)]
        );
        assert_eq!(
            poll_oneoff(&mut m, &mut st, &ctl, None, 0, 1000, 0, 2000),
            EINVAL
        );
        assert_eq!(st.idles, 0, "no call waited");
    }

    #[test]
    fn poll_waits_for_the_clock() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let mut st = state("", None);
        let ctl = Control::new();
        sub_clock(&mut m, 0, 7, 60_000_000);
        let t = Instant::now();
        assert_eq!(
            poll_oneoff(&mut m, &mut st, &ctl, None, 0, 1000, 1, 2000),
            ESUCCESS
        );
        let e = t.elapsed();
        assert!(
            e >= Duration::from_millis(60) && e < Duration::from_secs(1),
            "{e:?}"
        );
        assert_eq!(events(&m, 1000, 2000), [(7, 0, 0, 0)]);
        assert_eq!(st.idles, 1);
    }

    #[test]
    fn poll_is_woken_by_input_resize_and_stop() {
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let mut st = state("", None);
        for what in ["input", "resize", "stop"] {
            let ctl = Control::new();
            sub_clock(&mut m, 0, 1, 30_000_000_000);
            sub_stdin(&mut m, 48, 2);
            let c = ctl.clone();
            let t = Instant::now();
            let th = thread::spawn(move || {
                thread::sleep(Duration::from_millis(50));
                match what {
                    "input" => c.push_input(b"k"),
                    "resize" => c.set_size(80, 24),
                    _ => c.stop(Exit {
                        code: 124,
                        reason: "timeout".into(),
                    }),
                }
            });
            assert_eq!(
                poll_oneoff(&mut m, &mut st, &ctl, None, 0, 1000, 2, 2000),
                ESUCCESS
            );
            let e = t.elapsed();
            th.join().unwrap();
            assert!(
                e >= Duration::from_millis(50) && e < Duration::from_secs(2),
                "{what}: {e:?}"
            );
            match what {
                "input" => assert_eq!(events(&m, 1000, 2000), [(2, 0, 1, 1)]),
                "resize" => {
                    assert_eq!(events(&m, 1000, 2000), []);
                    assert!(ctl.take_resize());
                }
                _ => {
                    assert_eq!(events(&m, 1000, 2000), []);
                    assert_eq!(ctl.stop_requested().map(|x| x.code), Some(124));
                    // A stop stays: the next poll returns at once.
                    let t = Instant::now();
                    assert_eq!(
                        poll_oneoff(&mut m, &mut st, &ctl, None, 0, 1000, 2, 2000),
                        ESUCCESS
                    );
                    assert!(t.elapsed() < Duration::from_secs(1));
                }
            }
        }
    }

    #[test]
    fn bad_pointers_return_efault() {
        // 65_530 leaves 6 bytes, too few for each access below; 65_533 leaves 3, too few for a u32.
        const NEAR: u32 = 65_530;
        const NEAR32: u32 = 65_533;
        let mut b = mem();
        let mut m = GuestMem::new(&mut b);
        let data: Vec<u8> = (1..=10).collect();
        let mut st = state("console=hvc0", Some(&data));
        let ctl = Control::new();
        let sink = Sink::default();
        let out = Output::new(Box::new(sink.clone()));

        for p in [NEAR32, u32::MAX] {
            assert_eq!(args_sizes_get(&mut m, &st, p, 0), EFAULT);
            assert_eq!(args_sizes_get(&mut m, &st, 0, p), EFAULT);
            assert_eq!(args_get(&mut m, &st, p, 0), EFAULT);
        }
        for p in [NEAR, u32::MAX] {
            assert_eq!(args_get(&mut m, &st, 0, p), EFAULT);
            assert_eq!(clock_time_get(&mut m, &st, 0, p), EFAULT);
            assert_eq!(clock_time_get(&mut m, &st, 1, p), EFAULT);
            assert_eq!(random_get(&mut m, p, 7), EFAULT);
            assert_eq!(fd_filestat_get(&mut m, &st, 3, p), EFAULT);
            assert_eq!(fd_prestat_get(&mut m, 3, p), EFAULT);
            assert_eq!(path_open(&mut m, &mut st, 3, p, 10, 0, 0), EFAULT);
            assert_eq!(fd_write(&mut m, &out, 1, p, 1, 0), EFAULT);
            assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, p, 1, 0), EFAULT);
            sub_clock(&mut m, 0, 1, 0);
            assert_eq!(
                poll_oneoff(&mut m, &mut st, &ctl, None, p, 100, 1, 200),
                EFAULT
            );
            assert_eq!(
                poll_oneoff(&mut m, &mut st, &ctl, None, 0, p, 1, 200),
                EFAULT
            );
        }
        assert_eq!(random_get(&mut m, 0, u32::MAX), EFAULT);
        assert_eq!(fd_prestat_dir_name(&mut m, 3, 65_536, 1), EFAULT);
        assert_eq!(fd_prestat_dir_name(&mut m, 3, u32::MAX, 1), EFAULT);
        sub_clock(&mut m, 0, 1, 0);
        assert_eq!(
            poll_oneoff(&mut m, &mut st, &ctl, None, 0, 100, 1, NEAR32),
            EFAULT
        );

        // An iovec that points outside, or a bad count pointer: nothing is written or taken.
        iov(&mut m, 0, NEAR, 10);
        assert_eq!(fd_write(&mut m, &out, 1, 0, 1, 100), EFAULT);
        iov(&mut m, 0, 1000, 3);
        assert_eq!(fd_write(&mut m, &out, 1, 0, 1, NEAR32), EFAULT);
        assert!(sink.0.lock().unwrap().is_empty());
        ctl.push_input(b"abc");
        iov(&mut m, 0, NEAR, 10);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 1, 100), EFAULT);
        iov(&mut m, 0, 1000, 3);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 1, NEAR32), EFAULT);
        assert_eq!(ctl.queued(), 3);

        m.get_mut(200, 6).unwrap().copy_from_slice(b"initrd");
        assert_eq!(path_open(&mut m, &mut st, 3, 200, 6, 0, NEAR32), EFAULT);
        assert_eq!(path_open(&mut m, &mut st, 3, 200, 6, 0, 300), ESUCCESS);
        assert_eq!(m.read_u32(300), Ok(4), "the failed open took no fd");
        iov(&mut m, 0, NEAR, 10);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 4, 0, 1, 100), EFAULT);
        iov(&mut m, 0, 1000, 10);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 4, 0, 1, NEAR32), EFAULT);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 4, 0, 1, 100), ESUCCESS);
        assert_eq!(
            m.read_u32(100),
            Ok(10),
            "the failed reads left the position"
        );

        let t = Instant::now();
        let r = fd_write(&mut m, &out, 1, 0, u32::MAX, 100);
        assert!(r == EFAULT || r == EINVAL, "{r}");
        let r = fd_read(&mut m, &mut st, &ctl, 0, 0, u32::MAX, 100);
        assert!(r == EFAULT || r == EINVAL, "{r}");
        let r = poll_oneoff(&mut m, &mut st, &ctl, None, 0, 100, u32::MAX, 200);
        assert!(r == EFAULT || r == EINVAL, "{r}");
        assert!(t.elapsed() < Duration::from_secs(1));
        assert!(sink.0.lock().unwrap().is_empty());
        assert_eq!(ctl.queued(), 3);

        // A zero-length iovec is skipped wherever it points, also after data was taken.
        iov(&mut m, 0, 1000, 2);
        iov(&mut m, 8, u32::MAX, 0);
        iov(&mut m, 16, 1010, 1);
        assert_eq!(fd_read(&mut m, &mut st, &ctl, 0, 0, 3, 100), ESUCCESS);
        let got = (m.get(1000, 2).unwrap(), m.get(1010, 1).unwrap());
        assert_eq!((m.read_u32(100), got), (Ok(3), (&b"ab"[..], &b"c"[..])));
        assert_eq!(path_open(&mut m, &mut st, 3, 200, 6, 0, 300), ESUCCESS);
        let fd = m.read_u32(300).unwrap();
        assert_eq!(fd_read(&mut m, &mut st, &ctl, fd, 0, 3, 100), ESUCCESS);
        let got = (m.get(1000, 2).unwrap(), m.get(1010, 1).unwrap());
        assert_eq!((m.read_u32(100), got), (Ok(3), (&data[..2], &data[2..3])));
    }
}
