// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The two cores of every guest-channel handle: a bounded byte pipe and a one-shot result.
//! Neither waits in its `try_` form; a hook is called after the lock is released, never under it.

use std::collections::VecDeque;
use std::io;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::task::{Context, Poll};
use std::time::{Duration, Instant};

/// A side's one wake callback (design 6.3); a poll front puts its `Waker` here.
pub(crate) type WakeFn = Arc<dyn Fn() + Send + Sync>;

/// A poll front over a `try_` call: `look`, else `arm` the wake slot with `cx`'s waker and look
/// once more, since a hook fires only on an edge (empty to bytes, full to room, the end).
pub(crate) fn poll_front<T>(
    cx: &Context<'_>,
    mut look: impl FnMut() -> Option<T>,
    arm: impl FnOnce(WakeFn),
) -> Poll<T> {
    if let Some(v) = look() {
        return Poll::Ready(v);
    }
    let waker = cx.waker().clone();
    arm(Arc::new(move || waker.wake_by_ref()));
    look().map_or(Poll::Pending, Poll::Ready)
}

/// How the writer ended the pipe; the reader gets it after the last byte.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum PipeEnd {
    Eof,
    Failed(io::ErrorKind, String),
}

/// What the writer meets on the reading side.
enum Reader {
    Open,
    Gone,
    /// Later writes are dropped (`PipeRx::discard`, for the tests).
    #[cfg(test)]
    Discard,
    Failed(io::ErrorKind, String),
}

struct State {
    buf: VecDeque<u8>,
    cap: usize,
    taken: u64,
    end: Option<PipeEnd>,
    reader: Reader,
    /// The writer took less than it was given, or asked for room: the next read wakes it.
    starved: bool,
    on_room: Option<WakeFn>,
    on_data: Option<WakeFn>,
}

impl State {
    fn room(&self) -> usize {
        match self.reader {
            Reader::Open => self.cap - self.buf.len(),
            // A write takes everything or fails at once: it never waits.
            _ => self.cap,
        }
    }

    /// The writer's error once the reading side is gone or failed.
    fn broken(&self) -> Option<(io::ErrorKind, String)> {
        match &self.reader {
            Reader::Gone => Some((io::ErrorKind::BrokenPipe, "the reader went away".into())),
            Reader::Failed(kind, msg) => Some((*kind, msg.clone())),
            Reader::Open => None,
            #[cfg(test)]
            Reader::Discard => None,
        }
    }
}

struct Shared {
    state: Mutex<State>,
    changed: Condvar,
    written: Arc<AtomicU64>,
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, State> {
        lock(&self.state)
    }

    /// Takes what fits of `data` under the lock; also returns the data hook to call.
    fn take_in(
        &self,
        s: &mut State,
        data: &[u8],
    ) -> Result<(usize, Option<WakeFn>), (io::ErrorKind, String)> {
        if let Some(e) = s.broken() {
            return Err(e);
        }
        // The writer ended the pipe (`end` takes `&self`): later and waiting writes fail.
        if s.end.is_some() {
            let e = "the writing side was shut down".to_string();
            return Err((io::ErrorKind::BrokenPipe, e));
        }
        #[cfg(test)]
        if let Reader::Discard = s.reader {
            self.written.fetch_add(data.len() as u64, Relaxed);
            return Ok((data.len(), None));
        }
        let n = data.len().min(s.room());
        if n < data.len() {
            s.starved = true;
        }
        if n == 0 {
            return Ok((0, None));
        }
        let was_empty = s.buf.is_empty();
        s.buf.extend(&data[..n]);
        self.written.fetch_add(n as u64, Relaxed);
        self.changed.notify_all();
        Ok((n, if was_empty { s.on_data.clone() } else { None }))
    }

    /// Moves up to `dst.len()` bytes out under the lock; also returns the room hook to call.
    fn take_out(&self, s: &mut State, dst: &mut [u8]) -> (usize, Option<WakeFn>) {
        let n = dst.len().min(s.buf.len());
        if n == 0 {
            return (0, None);
        }
        let (a, b) = s.buf.as_slices();
        let k = a.len().min(n);
        dst[..k].copy_from_slice(&a[..k]);
        dst[k..n].copy_from_slice(&b[..n - k]);
        s.buf.drain(..n);
        s.taken += n as u64;
        self.changed.notify_all();
        let hook = if s.starved {
            s.starved = false;
            s.on_room.clone()
        } else {
            None
        };
        (n, hook)
    }

    /// A read's result under the lock, None while the pipe is empty and open; also the room hook.
    fn read_step(
        &self,
        s: &mut State,
        buf: &mut [u8],
    ) -> (Option<io::Result<usize>>, Option<WakeFn>) {
        let (n, hook) = self.take_out(s, buf);
        if n > 0 {
            return (Some(Ok(n)), hook);
        }
        let got = match &s.end {
            Some(PipeEnd::Eof) => Some(Ok(0)),
            Some(PipeEnd::Failed(kind, msg)) => Some(Err(io::Error::new(*kind, msg.clone()))),
            None => None,
        };
        (got, hook)
    }

    /// The writer's end; the first one stays.
    fn end_writer(&self, how: PipeEnd) {
        let (data, room) = {
            let mut s = self.lock();
            let data = if s.end.is_none() {
                s.end = Some(how);
                self.changed.notify_all();
                s.on_data.clone()
            } else {
                None
            };
            (data, s.on_room.take())
        };
        drop(room);
        if let Some(f) = data {
            f();
        }
    }

    /// The reading side's end; the first one stays. `leaving` also drops the bytes and its hook.
    fn end_reader(&self, to: Reader, leaving: bool) {
        let (room, data, ended) = {
            let mut s = self.lock();
            let mut ended = None;
            let room = if let Reader::Open = s.reader {
                // A failure also ends the reader, after the bytes already in the pipe.
                if let (Reader::Failed(kind, msg), None) = (&to, &s.end) {
                    s.end = Some(PipeEnd::Failed(*kind, msg.clone()));
                    ended = s.on_data.clone();
                }
                s.reader = to;
                s.starved = false;
                self.changed.notify_all();
                s.on_room.clone()
            } else {
                None
            };
            let data = if leaving {
                s.buf = VecDeque::new();
                s.on_data.take()
            } else {
                None
            };
            (room, data, ended)
        };
        drop(data);
        if let Some(f) = room {
            f();
        }
        if let Some(f) = ended {
            f();
        }
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

fn deadline(limit: Option<Duration>) -> Option<Instant> {
    limit.and_then(|d| Instant::now().checked_add(d))
}

/// Waits for a change until `deadline`: `None` once it has passed.
fn wait_until<'a, T>(
    cond: &Condvar,
    g: MutexGuard<'a, T>,
    deadline: Option<Instant>,
) -> Option<MutexGuard<'a, T>> {
    let Some(d) = deadline else {
        return Some(cond.wait(g).unwrap_or_else(PoisonError::into_inner));
    };
    let left = d.checked_duration_since(Instant::now())?;
    if left.is_zero() {
        return None;
    }
    let (g, _) = cond
        .wait_timeout(g, left)
        .unwrap_or_else(PoisonError::into_inner);
    Some(g)
}

fn timed_out(what: &str) -> io::Error {
    io::Error::new(io::ErrorKind::TimedOut, format!("the {what} timed out"))
}

/// A pipe that holds at most `cap` bytes (0 is taken as 1).
pub(crate) fn pipe(cap: usize) -> (PipeTx, PipeRx) {
    let shared = Arc::new(Shared {
        state: Mutex::new(State {
            buf: VecDeque::new(),
            cap: cap.max(1),
            taken: 0,
            end: None,
            reader: Reader::Open,
            starved: false,
            on_room: None,
            on_data: None,
        }),
        changed: Condvar::new(),
        written: Arc::new(AtomicU64::new(0)),
    });
    (PipeTx(shared.clone()), PipeRx(shared))
}

/// The writing end. Dropped without `end`, the reader gets `ConnectionAborted`.
pub(crate) struct PipeTx(Arc<Shared>);

impl PipeTx {
    /// Takes what fits, 0 when the pipe is full; never waits.
    pub(crate) fn try_write(&self, data: &[u8]) -> Result<usize, PipeEnd> {
        let (n, hook) = self
            .0
            .take_in(&mut self.0.lock(), data)
            .map_err(|(kind, msg)| PipeEnd::Failed(kind, msg))?;
        if let Some(f) = hook {
            f();
        }
        Ok(n)
    }

    /// Waits for room and takes at least 1 byte (0 only for empty `data`).
    pub(crate) fn write(&self, data: &[u8], limit: Option<Duration>) -> io::Result<usize> {
        let deadline = deadline(limit);
        let mut s = self.0.lock();
        loop {
            let (n, hook) = self
                .0
                .take_in(&mut s, data)
                .map_err(|(kind, msg)| io::Error::new(kind, msg))?;
            if n > 0 || data.is_empty() {
                drop(s);
                if let Some(f) = hook {
                    f();
                }
                return Ok(n);
            }
            s = wait_until(&self.0.changed, s, deadline).ok_or_else(|| timed_out("write"))?;
        }
    }

    pub(crate) fn room(&self) -> usize {
        self.0.lock().room()
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.0.lock().buf.len()
    }

    /// Bytes ever taken in, discarded ones too.
    #[cfg(test)]
    pub(crate) fn written(&self) -> u64 {
        self.0.written.load(Relaxed)
    }

    /// The same count, kept by a handle after its writer is gone.
    pub(crate) fn written_count(&self) -> WrittenCount {
        WrittenCount(self.0.written.clone())
    }

    /// Asks for the room hook; with room already there it is called at once.
    pub(crate) fn want_room(&self) {
        let hook = {
            let mut s = self.0.lock();
            if s.room() > 0 {
                s.on_room.clone()
            } else {
                s.starved = true;
                None
            }
        };
        if let Some(f) = hook {
            f();
        }
    }

    /// Ends the pipe after its bytes (the first end stays); a write waiting for room wakes.
    pub(crate) fn end(&self, how: PipeEnd) {
        self.0.end_writer(how);
    }

    /// Called once each time a full pipe gets room (an edge): set it, then look at `room`.
    pub(crate) fn on_room(&self, f: WakeFn) {
        let old = self.0.lock().on_room.replace(f);
        drop(old);
    }
}

impl Drop for PipeTx {
    fn drop(&mut self) {
        self.0.end_writer(PipeEnd::Failed(
            io::ErrorKind::ConnectionAborted,
            "the writer went away".into(),
        ));
    }
}

/// A pipe's count of written bytes, read only.
#[derive(Clone, Debug)]
pub(crate) struct WrittenCount(Arc<AtomicU64>);

impl WrittenCount {
    pub(crate) fn get(&self) -> u64 {
        self.0.load(Relaxed)
    }
}

/// What `try_read` found.
#[derive(Debug, PartialEq)]
pub(crate) enum Read {
    Bytes(Vec<u8>),
    Empty,
    End(PipeEnd),
}

/// The reading end. Dropped, the writer gets `BrokenPipe`.
pub(crate) struct PipeRx(Arc<Shared>);

impl PipeRx {
    /// Up to `max` bytes, else the end once the bytes are read; never waits.
    pub(crate) fn try_read(&self, max: usize) -> Read {
        let mut s = self.0.lock();
        let mut out = vec![0; max.min(s.buf.len())];
        let (n, hook) = self.0.take_out(&mut s, &mut out);
        let got = if n > 0 {
            Read::Bytes(out)
        } else {
            match &s.end {
                Some(end) if s.buf.is_empty() => Read::End(end.clone()),
                _ => Read::Empty,
            }
        };
        drop(s);
        if let Some(f) = hook {
            f();
        }
        got
    }

    /// Waits for bytes; `Ok(0)` at `Eof` (and for an empty `buf`), the error of a failed end.
    pub(crate) fn read(&self, buf: &mut [u8], limit: Option<Duration>) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        let deadline = deadline(limit);
        let mut s = self.0.lock();
        loop {
            if let (Some(got), hook) = self.0.read_step(&mut s, buf) {
                drop(s);
                if let Some(f) = hook {
                    f();
                }
                return got;
            }
            s = wait_until(&self.0.changed, s, deadline).ok_or_else(|| timed_out("read"))?;
        }
    }

    /// `read` that never waits: None while the pipe is empty and open.
    pub(crate) fn try_read_into(&self, buf: &mut [u8]) -> Option<io::Result<usize>> {
        if buf.is_empty() {
            return Some(Ok(0));
        }
        let (got, hook) = self.0.read_step(&mut self.0.lock(), buf);
        if let Some(f) = hook {
            f();
        }
        got
    }

    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.0.lock().buf.len()
    }

    /// Bytes ever read.
    #[cfg(test)]
    pub(crate) fn taken(&self) -> u64 {
        self.0.lock().taken
    }

    /// Writes fail with `kind` and `msg`, and the reader gets them after the bytes in the pipe.
    pub(crate) fn fail(&self, kind: io::ErrorKind, msg: &str) {
        let to = Reader::Failed(kind, msg.to_string());
        self.0.end_reader(to, false);
    }

    /// Later writes are taken in full and dropped, as the bytes still in the pipe.
    #[cfg(test)]
    pub(crate) fn discard(self) {
        self.0.end_reader(Reader::Discard, true);
    }

    /// Called once each time an empty pipe gets bytes or its end (an edge): set it, then read
    /// until `Empty`.
    pub(crate) fn on_data(&self, f: WakeFn) {
        let old = self.0.lock().on_data.replace(f);
        drop(old);
    }
}

impl Drop for PipeRx {
    fn drop(&mut self) {
        self.0.end_reader(Reader::Gone, true);
    }
}

/// The completer went away without a result.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Lost;

struct Slot<T> {
    state: Mutex<SlotState<T>>,
    done: Condvar,
}

struct SlotState<T> {
    value: Option<Result<T, Lost>>,
    hook: Option<WakeFn>,
    /// The waiter gave up: `offer` hands its value back.
    cancelled: bool,
}

impl<T> Slot<T> {
    /// The first value stays.
    fn set(&self, v: Result<T, Lost>) {
        let hook = {
            let mut s = lock(&self.state);
            if s.value.is_some() || s.cancelled {
                return;
            }
            s.value = Some(v);
            self.done.notify_all();
            s.hook.take()
        };
        if let Some(f) = hook {
            f();
        }
    }
}

/// A result set once and read by any number of waiters.
pub(crate) fn oneshot<T>() -> (Completer<T>, Waiter<T>) {
    let slot = Arc::new(Slot {
        state: Mutex::new(SlotState {
            value: None,
            hook: None,
            cancelled: false,
        }),
        done: Condvar::new(),
    });
    (Completer(slot.clone()), Waiter(slot))
}

/// Sets the result. Dropped without `complete`, the waiters get `Lost`.
pub(crate) struct Completer<T>(Arc<Slot<T>>);

impl<T> Completer<T> {
    pub(crate) fn complete(self, v: T) {
        self.0.set(Ok(v));
    }

    /// Sets the value unless the waiter has cancelled: then it comes back.
    pub(crate) fn offer(self, v: T) -> Result<(), T> {
        // One lock section: a cancel between a check and the set would drop `v`.
        let hook = {
            let mut s = lock(&self.0.state);
            if s.cancelled {
                return Err(v);
            }
            s.value = Some(Ok(v));
            self.0.done.notify_all();
            s.hook.take()
        };
        if let Some(f) = hook {
            f();
        }
        Ok(())
    }

    /// The waiter has cancelled, so a value would not be taken.
    pub(crate) fn is_cancelled(&self) -> bool {
        lock(&self.0.state).cancelled
    }
}

impl<T> Drop for Completer<T> {
    fn drop(&mut self) {
        self.0.set(Err(Lost));
    }
}

pub(crate) struct Waiter<T>(Arc<Slot<T>>);

impl<T> Clone for Waiter<T> {
    fn clone(&self) -> Waiter<T> {
        Waiter(self.0.clone())
    }
}

impl<T> Waiter<T> {
    /// Takes the value (one taker) once it is set, or `None` once `limit` has passed.
    pub(crate) fn take(&self, limit: Option<Duration>) -> Option<Result<T, Lost>> {
        let deadline = deadline(limit);
        let mut s = lock(&self.0.state);
        loop {
            if let Some(v) = s.value.take() {
                return Some(v);
            }
            s = wait_until(&self.0.done, s, deadline)?;
        }
    }

    /// Gives up: `Some(v)` when the value came first, else `None` and a later `offer` fails.
    pub(crate) fn cancel(&self) -> Option<T> {
        let mut s = lock(&self.0.state);
        match s.value.take() {
            Some(Ok(v)) => Some(v),
            _ => {
                s.cancelled = true;
                None
            }
        }
    }
}

impl<T: Clone> Waiter<T> {
    /// The result, or `None` once `limit` has passed.
    pub(crate) fn wait(&self, limit: Option<Duration>) -> Option<Result<T, Lost>> {
        let deadline = deadline(limit);
        let mut s = lock(&self.0.state);
        loop {
            if let Some(v) = &s.value {
                return Some(v.clone());
            }
            s = wait_until(&self.0.done, s, deadline)?;
        }
    }

    pub(crate) fn peek(&self) -> Option<Result<T, Lost>> {
        lock(&self.0.state).value.clone()
    }

    /// Runs `f` once when the result is set, at once when it already is.
    pub(crate) fn on_done(&self, f: WakeFn) {
        let (now, old) = {
            let mut s = lock(&self.0.state);
            if s.value.is_some() {
                (Some(f), None)
            } else {
                (None, s.hook.replace(f))
            }
        };
        drop(old);
        if let Some(f) = now {
            f();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::ErrorKind::{BrokenPipe, ConnectionAborted, ConnectionReset, TimedOut};
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    use std::sync::{Mutex, mpsc};
    use std::thread;
    use std::time::{Duration, Instant};

    const SEC: Duration = Duration::from_secs(1);
    const MS20: Duration = Duration::from_millis(20);
    const MS50: Duration = Duration::from_millis(50);

    /// A hook that counts its calls.
    fn counter() -> (WakeFn, Arc<AtomicUsize>) {
        let n = Arc::new(AtomicUsize::new(0));
        let c = n.clone();
        (
            Arc::new(move || {
                c.fetch_add(1, SeqCst);
            }),
            n,
        )
    }

    fn calls(n: &AtomicUsize) -> usize {
        n.load(SeqCst)
    }

    /// Runs `f` on a thread of its own; its result comes on the receiver.
    fn on_thread<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> mpsc::Receiver<T> {
        let (s, r) = mpsc::channel();
        thread::spawn(move || {
            let _ = s.send(f());
        });
        r
    }

    fn bytes(s: &str) -> Read {
        Read::Bytes(s.as_bytes().to_vec())
    }

    /// One `read` with a limit, so a wrong pipe fails the test instead of hanging it.
    fn read_once(rx: &PipeRx) -> io::Result<Vec<u8>> {
        let mut buf = [0u8; 64];
        let n = rx.read(&mut buf, Some(5 * SEC))?;
        Ok(buf[..n].to_vec())
    }

    fn kind_and_text(e: io::Error) -> (io::ErrorKind, String) {
        (e.kind(), e.to_string())
    }

    #[test]
    fn bytes_cross_in_order_and_the_writer_stops_at_the_cap() {
        let (tx, rx) = pipe(8);
        assert_eq!(tx.try_write(b"0123456789"), Ok(8));
        assert_eq!((tx.room(), tx.written(), rx.len()), (0, 8, 8));
        assert_eq!(rx.try_read(3), bytes("012"));
        assert_eq!(tx.room(), 3);
        assert_eq!(tx.try_write(b"89"), Ok(2));
        assert_eq!(rx.try_read(5), bytes("34567"));
        assert_eq!(rx.try_read(5), bytes("89"));
        assert_eq!(rx.try_read(5), Read::Empty);
        assert_eq!((rx.taken(), tx.written()), (10, 10));
    }

    #[test]
    fn a_blocking_read_waits_for_bytes_and_a_blocking_write_for_room() {
        let (tx, rx) = pipe(4);
        let t0 = Instant::now();
        thread::scope(|sc| {
            sc.spawn(|| {
                thread::sleep(MS50);
                tx.write(b"hi", Some(5 * SEC))
            });
            assert_eq!(read_once(&rx).unwrap(), b"hi");
        });
        assert!(t0.elapsed() < SEC, "{:?}", t0.elapsed());

        assert_eq!(tx.try_write(b"abcd"), Ok(4));
        thread::scope(|sc| {
            let w = sc.spawn(|| tx.write(b"e", Some(5 * SEC)));
            thread::sleep(MS50);
            assert!(!w.is_finished());
            assert_eq!(rx.try_read(1), bytes("a"));
            assert_eq!(w.join().unwrap().unwrap(), 1);
        });

        assert_eq!(tx.write(b"f", Some(MS20)).unwrap_err().kind(), TimedOut);
        let (_tx2, rx2) = pipe(4);
        let mut buf = [0u8; 4];
        assert_eq!(rx2.read(&mut buf, Some(MS20)).unwrap_err().kind(), TimedOut);
        assert_eq!(rx2.read(&mut [], Some(5 * SEC)).unwrap(), 0);
    }

    #[test]
    fn the_end_comes_after_the_bytes() {
        let (tx, rx) = pipe(8);
        assert_eq!(tx.try_write(b"ab"), Ok(2));
        tx.end(PipeEnd::Eof);
        assert_eq!(read_once(&rx).unwrap(), b"ab");
        assert_eq!(read_once(&rx).unwrap(), b"");
        assert_eq!(read_once(&rx).unwrap(), b"");

        let (tx, rx) = pipe(8);
        assert_eq!(tx.try_write(b"ab"), Ok(2));
        tx.end(PipeEnd::Failed(ConnectionReset, "x".into()));
        assert_eq!(read_once(&rx).unwrap(), b"ab");
        for _ in 0..2 {
            let e = read_once(&rx).unwrap_err();
            assert_eq!(kind_and_text(e), (ConnectionReset, "x".to_string()));
        }
        assert_eq!(
            rx.try_read(4),
            Read::End(PipeEnd::Failed(ConnectionReset, "x".into()))
        );
    }

    #[test]
    fn a_writer_that_ended_its_pipe_takes_no_more_and_a_waiting_write_wakes() {
        let (tx, rx) = pipe(4);
        assert_eq!(tx.try_write(b"abcd"), Ok(4));
        thread::scope(|s| {
            let w = s.spawn(|| tx.write(b"e", None));
            thread::sleep(MS50);
            assert!(!w.is_finished(), "the write waits for room");
            tx.end(PipeEnd::Eof);
            assert_eq!(w.join().unwrap().unwrap_err().kind(), BrokenPipe);
        });
        assert!(matches!(
            tx.try_write(b"f"),
            Err(PipeEnd::Failed(BrokenPipe, _))
        ));
        assert_eq!(read_once(&rx).unwrap(), b"abcd");
        assert_eq!(read_once(&rx).unwrap(), b"");
    }

    #[test]
    fn a_blocked_read_wakes_at_the_writers_drop() {
        let (tx, rx) = pipe(4);
        let got = on_thread(move || read_once(&rx).map_err(|e| e.kind()));
        thread::sleep(MS50);
        assert!(got.try_recv().is_err(), "the read waits for bytes");
        drop(tx);
        assert_eq!(got.recv_timeout(SEC), Ok(Err(ConnectionAborted)));
    }

    #[test]
    fn room_is_the_cap_once_the_reader_is_gone_or_failed() {
        let (tx, rx) = pipe(8);
        assert_eq!(tx.try_write(b"0123"), Ok(4));
        assert_eq!(tx.room(), 4);
        rx.fail(ConnectionAborted, "x");
        assert_eq!(tx.room(), 8);
        let (tx, rx) = pipe(8);
        assert_eq!(tx.try_write(b"01234567"), Ok(8));
        assert_eq!(tx.room(), 0);
        drop(rx);
        assert_eq!(tx.room(), 8);
    }

    #[test]
    fn a_pipe_of_0_holds_one_byte() {
        let (tx, rx) = pipe(0);
        assert_eq!((tx.room(), tx.try_write(b"ab")), (1, Ok(1)));
        assert_eq!(rx.try_read(8), bytes("a"));
    }

    /// A hook, and a token whose count tells whether the pipe still holds the hook.
    fn held_hook() -> (WakeFn, Arc<()>) {
        let token = Arc::new(());
        let t = token.clone();
        (Arc::new(move || drop(t.clone())), token)
    }

    #[test]
    fn an_end_drops_the_hook_of_the_side_it_ends() {
        let (tx, rx) = pipe(4);
        let (room, token) = held_hook();
        tx.on_room(room);
        assert_eq!(Arc::strong_count(&token), 2);
        tx.end(PipeEnd::Eof);
        assert_eq!(Arc::strong_count(&token), 1, "the room hook was let go");
        let (data, token) = held_hook();
        rx.on_data(data);
        drop(rx);
        assert_eq!(Arc::strong_count(&token), 1, "the data hook was let go");
        drop(tx);
    }

    #[test]
    fn a_dropped_writer_fails_the_reader() {
        let (tx, rx) = pipe(8);
        drop(tx);
        assert_eq!(read_once(&rx).unwrap_err().kind(), ConnectionAborted);
        assert!(matches!(
            rx.try_read(4),
            Read::End(PipeEnd::Failed(ConnectionAborted, _))
        ));
    }

    #[test]
    fn a_dropped_reader_breaks_the_pipe_and_a_discarded_one_swallows() {
        let (tx, rx) = pipe(8);
        drop(rx);
        assert!(matches!(
            tx.try_write(b"a"),
            Err(PipeEnd::Failed(BrokenPipe, _))
        ));

        let (tx, rx) = pipe(4);
        assert_eq!(tx.try_write(b"abcd"), Ok(4));
        let got = on_thread(move || tx.write(b"e", None).map_err(|e| e.kind()));
        thread::sleep(MS50);
        assert!(got.try_recv().is_err(), "the write waits for room");
        drop(rx);
        assert_eq!(got.recv_timeout(SEC), Ok(Err(BrokenPipe)));

        let (tx, rx) = pipe(8);
        rx.discard();
        assert_eq!(tx.try_write(&[7; 100]), Ok(100));
        assert_eq!((tx.room(), tx.written()), (8, 100));
        assert_eq!(tx.write(&[7; 100], Some(SEC)).unwrap(), 100);
    }

    #[test]
    fn the_reading_side_can_fail_the_writer() {
        let exited = (ConnectionAborted, "the kernel exited".to_string());
        let (tx, rx) = pipe(4);
        rx.fail(ConnectionAborted, "the kernel exited");
        let e = tx.write(b"a", Some(SEC)).unwrap_err();
        assert_eq!(kind_and_text(e), exited);

        let (tx, rx) = pipe(4);
        assert_eq!(tx.try_write(b"abcd"), Ok(4));
        let got = on_thread(move || tx.write(b"e", None).map_err(kind_and_text));
        thread::sleep(MS50);
        assert!(got.try_recv().is_err(), "the write waits for room");
        rx.fail(ConnectionAborted, "the kernel exited");
        assert_eq!(got.recv_timeout(SEC), Ok(Err(exited)));
    }

    #[test]
    fn a_failed_reader_gets_the_bytes_then_the_failure() {
        let failed = || PipeEnd::Failed(ConnectionAborted, "x".into());
        let finishes: [fn(PipeTx); 2] = [|tx| tx.end(PipeEnd::Eof), drop];
        for finish in finishes {
            let (tx, rx) = pipe(8);
            let (hook, data) = counter();
            rx.on_data(hook);
            assert_eq!(tx.try_write(b"ab"), Ok(2));
            rx.fail(ConnectionAborted, "x");
            assert_eq!(calls(&data), 2);
            assert_eq!(read_once(&rx).unwrap(), b"ab");
            for _ in 0..2 {
                let e = read_once(&rx).unwrap_err();
                assert_eq!(kind_and_text(e), (ConnectionAborted, "x".to_string()));
            }
            assert_eq!(rx.try_read(4), Read::End(failed()));
            finish(tx);
            assert_eq!(calls(&data), 2);
            assert_eq!(rx.try_read(4), Read::End(failed()));
        }
    }

    #[test]
    fn the_first_end_stays() {
        let exited = PipeEnd::Failed(ConnectionAborted, "the kernel exited".into());
        let (tx, rx) = pipe(4);
        let (hook, room) = counter();
        tx.on_room(hook);
        rx.fail(ConnectionAborted, "the kernel exited");
        rx.fail(ConnectionReset, "later");
        drop(rx);
        assert_eq!(tx.try_write(b"a"), Err(exited.clone()));
        assert_eq!(calls(&room), 1);

        let (tx, rx) = pipe(4);
        rx.fail(ConnectionAborted, "the kernel exited");
        rx.discard();
        assert_eq!(tx.try_write(b"a"), Err(exited));
    }

    #[test]
    fn the_data_hook_runs_once_per_fill_and_the_room_hook_once_per_stall() {
        let (tx, rx) = pipe(8);
        let (hook, data) = counter();
        rx.on_data(hook);
        assert_eq!(tx.try_write(b"ab"), Ok(2));
        assert_eq!(calls(&data), 1);
        assert_eq!(tx.try_write(b"cd"), Ok(2));
        assert_eq!(calls(&data), 1);
        assert_eq!(rx.try_read(8), bytes("abcd"));
        assert_eq!(tx.try_write(b"e"), Ok(1));
        assert_eq!(calls(&data), 2);
        tx.end(PipeEnd::Eof);
        assert_eq!(calls(&data), 3);

        let (tx, rx) = pipe(4);
        let (hook, room) = counter();
        tx.on_room(hook);
        assert_eq!(tx.try_write(b"ab"), Ok(2));
        assert_eq!(rx.try_read(1), bytes("a"));
        assert_eq!(rx.try_read(1), bytes("b"));
        assert_eq!(calls(&room), 0);
        assert_eq!(tx.try_write(b"cdefgh"), Ok(4));
        assert_eq!(rx.try_read(1), bytes("c"));
        assert_eq!(calls(&room), 1);
        assert_eq!(read_once(&rx).unwrap(), b"def");
        assert_eq!(calls(&room), 1);
        assert_eq!(tx.try_write(b"ijkl"), Ok(4));
        tx.want_room();
        assert_eq!(calls(&room), 1);
        assert_eq!(read_once(&rx).unwrap(), b"ijkl");
        assert_eq!(calls(&room), 2);
        drop(rx);
        assert_eq!(calls(&room), 3);
    }

    #[test]
    fn want_room_wakes_at_once_when_the_room_is_already_there() {
        let (tx, rx) = pipe(4);
        let (hook, room) = counter();
        tx.on_room(hook);
        assert_eq!(tx.try_write(b"abcd"), Ok(4));
        assert_eq!(tx.room(), 0);
        // The reader drains between the writer's look at the room and its `want_room`.
        assert_eq!(rx.try_read(4), bytes("abcd"));
        tx.want_room();
        assert_eq!(calls(&room), 1);
        assert_eq!(tx.try_write(b"efgh"), Ok(4));
        tx.want_room();
        assert_eq!(calls(&room), 1);
        drop(rx);
        assert_eq!(calls(&room), 2);
        tx.want_room();
        assert_eq!(calls(&room), 3);
    }

    #[test]
    fn hooks_run_outside_the_lock() {
        let (tx, rx) = pipe(4);
        let (tx, rx) = (Arc::new(tx), Arc::new(rx));
        let seen = Arc::new(Mutex::new(Vec::new()));
        let probe: WakeFn = {
            let (t, r, s) = (Arc::downgrade(&tx), Arc::downgrade(&rx), seen.clone());
            Arc::new(move || {
                if let (Some(t), Some(r)) = (t.upgrade(), r.upgrade()) {
                    s.lock().unwrap().push((t.room(), r.len()));
                }
            })
        };
        tx.on_room(probe.clone());
        rx.on_data(probe);
        let (done, waiter) = oneshot::<u8>();
        let peeked = Arc::new(Mutex::new(None));
        let (w, p) = (waiter.clone(), peeked.clone());
        waiter.on_done(Arc::new(move || *p.lock().unwrap() = Some(w.peek())));
        let finished = on_thread(move || {
            assert_eq!(tx.try_write(b"abcdef"), Ok(4));
            assert_eq!(rx.try_read(2), bytes("ab"));
            done.complete(1);
        });
        assert_eq!(finished.recv_timeout(SEC), Ok(()));
        assert_eq!(*seen.lock().unwrap(), [(0, 4), (2, 2)]);
        assert_eq!(*peeked.lock().unwrap(), Some(Some(Ok(1))));
    }

    #[test]
    fn the_written_count_outlives_the_writer() {
        let (tx, rx) = pipe(4);
        let count = tx.written_count();
        assert_eq!(tx.try_write(b"abcdef"), Ok(4));
        assert_eq!(count.get(), 4);
        assert_eq!(rx.try_read(4), bytes("abcd"));
        assert_eq!(tx.try_write(b"ef"), Ok(2));
        drop(tx);
        assert_eq!((count.get(), count.clone().get()), (6, 6));
    }

    #[test]
    fn offer_to_a_cancelled_waiter_gives_the_value_back() {
        let (c, w) = oneshot::<u8>();
        assert_eq!(w.cancel(), None);
        assert!(c.is_cancelled());
        assert_eq!(c.offer(5), Err(5));
        assert_eq!(w.peek(), None);
    }

    #[test]
    fn an_offer_racing_a_cancel_never_drops_the_value() {
        const ROUNDS: usize = 100_000;
        let met = Arc::new(AtomicUsize::new(0));
        // Both sides spin to each round's start; the cancel's delay sweeps the offer's lock sections.
        let meet = |met: &AtomicUsize, i: usize| {
            met.fetch_add(1, SeqCst);
            while met.load(SeqCst) < 2 * (i + 1) {
                std::hint::spin_loop();
            }
        };
        let (to_offer, offers) = mpsc::channel::<(usize, Completer<Box<usize>>)>();
        let (to_cancel, cancels) = mpsc::channel::<(usize, Waiter<Box<usize>>)>();
        let m = met.clone();
        let offering = thread::spawn(move || {
            let offer = |(i, c): (usize, Completer<Box<usize>>)| {
                meet(&m, i);
                c.offer(Box::new(i)).err().map(|b| *b)
            };
            offers.iter().map(offer).collect::<Vec<_>>()
        });
        let m = met.clone();
        let cancelling = thread::spawn(move || {
            let cancel = |(i, w): (usize, Waiter<Box<usize>>)| {
                meet(&m, i);
                for _ in 0..i % 256 {
                    std::hint::spin_loop();
                }
                let v = w.cancel().or_else(|| w.take(Some(Duration::ZERO))?.ok());
                v.map(|b| *b)
            };
            cancels.iter().map(cancel).collect::<Vec<_>>()
        });
        for i in 0..ROUNDS {
            let (c, w) = oneshot();
            to_offer.send((i, c)).unwrap();
            to_cancel.send((i, w)).unwrap();
        }
        drop((to_offer, to_cancel));
        let (back, taken) = (offering.join().unwrap(), cancelling.join().unwrap());
        let lost: Vec<usize> = (0..ROUNDS)
            .filter(|&i| back[i] != Some(i) && taken[i] != Some(i))
            .collect();
        assert!(
            lost.is_empty(),
            "{} of {ROUNDS} values dropped, the first in round {}",
            lost.len(),
            lost[0]
        );
    }

    #[test]
    fn cancel_after_the_value_came_returns_it() {
        let (c, w) = oneshot::<u8>();
        assert_eq!(c.offer(5), Ok(()));
        assert_eq!(w.cancel(), Some(5));
        assert_eq!(w.cancel(), None);
    }

    #[test]
    fn a_value_that_is_not_clone_is_taken_once() {
        struct Plain(u8);
        let (c, w) = oneshot::<Plain>();
        assert!(w.take(Some(Duration::from_millis(5))).is_none());
        assert!(c.offer(Plain(7)).is_ok());
        assert!(matches!(w.take(None), Some(Ok(Plain(7)))));
        assert!(w.take(Some(Duration::from_millis(5))).is_none());
    }

    #[test]
    fn a_result_is_set_once_and_read_many_times() {
        let (c, w) = oneshot();
        c.complete(7);
        assert_eq!(w.wait(None), Some(Ok(7)));
        assert_eq!(w.wait(None), Some(Ok(7)));
        assert_eq!(w.peek(), Some(Ok(7)));
        assert_eq!(w.clone().wait(None), Some(Ok(7)));
    }

    #[test]
    fn a_dropped_completer_is_lost() {
        let (c, w) = oneshot::<u32>();
        drop(c);
        assert_eq!(w.wait(None), Some(Err(Lost)));

        let (c, w) = oneshot::<u32>();
        let got = on_thread(move || w.wait(None));
        thread::sleep(MS50);
        assert!(got.try_recv().is_err(), "the waiter waits");
        drop(c);
        assert_eq!(got.recv_timeout(SEC), Ok(Some(Err(Lost))));
    }

    #[test]
    fn a_wait_with_a_limit_gives_none_until_the_result_is_there() {
        let (c, w) = oneshot();
        assert_eq!(w.wait(Some(MS20)), None);
        assert_eq!(w.peek(), None);
        c.complete("x");
        assert_eq!(w.wait(Some(MS20)), Some(Ok("x")));
    }

    #[test]
    fn on_done_runs_once_also_when_set_after_the_result() {
        let (c, w) = oneshot();
        let (before, n1) = counter();
        w.on_done(before);
        assert_eq!(calls(&n1), 0);
        c.complete(1);
        assert_eq!(calls(&n1), 1);
        let (after, n2) = counter();
        w.on_done(after);
        assert_eq!(calls(&n2), 1);
        drop(w);
        assert_eq!((calls(&n1), calls(&n2)), (1, 1));

        let (c, w) = oneshot::<u8>();
        let (hook, n) = counter();
        w.on_done(hook);
        drop(c);
        assert_eq!(calls(&n), 1);
    }
}
