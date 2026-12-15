// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! kwwasi's side of one WASI program run, over any byte stream, and test programs in wat (tests
//! only).

use std::io::{Read, Write};
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::{self, JoinHandle};

use crate::ttytest::GuestEnd;
use crate::wasiexec::Identity;
use crate::wasiprog::{
    OP_DATA, OP_END, OP_EXIT, OP_MODULE, OP_REPLY, OP_START, OP_THREAD, R_SPAWN, R_WRITE,
};

/// The fields of kwwasi's START frame.
pub(crate) struct WasiStart {
    pub args: Vec<String>,
    pub env: Vec<String>,
    pub preopens: Vec<(u32, String)>,
    pub identity: Identity,
    pub unsettled: bool,
    /// END's identity when it is not START's (the file changed while kwwasi read it).
    pub end_identity: Option<Identity>,
}

/// An identity of `size` bytes and a `tag` for the rest.
pub(crate) fn identity(size: u64, tag: u64) -> Identity {
    let mut id = [0u8; 40];
    id[..8].copy_from_slice(&size.to_le_bytes());
    id[8..16].copy_from_slice(&tag.to_le_bytes());
    id
}

impl WasiStart {
    /// A settled START of `module` as `/w/prog.wasm`, with the identity `tag`.
    pub(crate) fn of(module: &[u8], tag: u64) -> WasiStart {
        WasiStart {
            args: vec!["/w/prog.wasm".into()],
            env: Vec::new(),
            preopens: vec![(3, "/".into())],
            identity: identity(module.len() as u64, tag),
            unsettled: false,
            end_identity: None,
        }
    }

    /// The START payload, protocol version 3.
    pub(crate) fn payload(&self) -> Vec<u8> {
        let mut p = Vec::new();
        let words = [3, self.args.len(), self.env.len(), self.preopens.len()];
        for w in words {
            p.extend_from_slice(&(w as u32).to_le_bytes());
        }
        p.extend_from_slice(&self.identity);
        p.extend_from_slice(&u64::from(self.unsettled).to_le_bytes());
        p.extend_from_slice(&1_000_000_000u64.to_le_bytes());
        p.extend_from_slice(&5_000_000u64.to_le_bytes());
        let put = |p: &mut Vec<u8>, s: &str| {
            p.extend_from_slice(&(s.len() as u32).to_le_bytes());
            p.extend_from_slice(s.as_bytes());
        };
        self.args.iter().for_each(|a| put(&mut p, a));
        self.env.iter().for_each(|e| put(&mut p, e));
        for (fd, path) in &self.preopens {
            p.extend_from_slice(&fd.to_le_bytes());
            put(&mut p, path);
        }
        p
    }
}

/// One frame: the op, the payload's length, the payload.
pub(crate) fn frame(op: u32, payload: &[u8]) -> Vec<u8> {
    let mut f = Vec::with_capacity(8 + payload.len());
    f.extend_from_slice(&op.to_le_bytes());
    f.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    f.extend_from_slice(payload);
    f
}

/// The next frame of `s`; None at its end or on an error.
pub(crate) fn read_frame<S: Read>(s: &mut S) -> Option<(u32, Vec<u8>)> {
    let mut h = [0u8; 8];
    s.read_exact(&mut h).ok()?;
    let op = u32::from_le_bytes([h[0], h[1], h[2], h[3]]);
    let len = u32::from_le_bytes([h[4], h[5], h[6], h[7]]) as usize;
    let mut body = vec![0u8; len];
    s.read_exact(&mut body).ok()?;
    Some((op, body))
}

/// kwwasi's side of one run.
pub(crate) struct FakeKwwasi<S: Read + Write> {
    s: S,
    asked: Option<bool>,
    token: Option<[u8; 16]>,
    first: Option<(u32, Vec<u8>)>,
}

/// What one run produced, as kwwasi saw it.
#[derive(Default)]
pub(crate) struct WasiRun {
    pub exit: Option<(u32, String)>,
    pub requests: Vec<(u32, Vec<u8>)>,
    pub stdout: Vec<u8>,
}

impl<S: Read + Write> FakeKwwasi<S> {
    /// Sends START; sends the module when MODULE asks for it (DATA of 256 KiB, then END).
    pub(crate) fn start(mut s: S, st: &WasiStart, module: &[u8]) -> FakeKwwasi<S> {
        let _ = s.write_all(&frame(OP_START, &st.payload()));
        let mut k = FakeKwwasi::over(s);
        match read_frame(&mut k.s) {
            Some((OP_MODULE, p)) if p.len() == 20 => {
                let wants = p[0] != 0;
                k.asked = Some(wants);
                k.token = p[4..].try_into().ok();
                if wants {
                    for c in module.chunks(256 << 10) {
                        let _ = k.s.write_all(&frame(OP_DATA, c));
                    }
                    let mut end = st.end_identity.unwrap_or(st.identity).to_vec();
                    end.extend_from_slice(&[0; 8]);
                    let _ = k.s.write_all(&frame(OP_END, &end));
                }
            }
            other => k.first = other,
        }
        k
    }

    /// A connection with nothing sent yet: a wasm thread's, after its THREAD.
    pub(crate) fn over(s: S) -> FakeKwwasi<S> {
        FakeKwwasi {
            s,
            asked: None,
            token: None,
            first: None,
        }
    }

    /// Whether MODULE asked for the bytes; None when the host answered with something else.
    pub(crate) fn module_asked(&self) -> Option<bool> {
        self.asked
    }

    /// The program's token, which MODULE brought.
    pub(crate) fn token(&self) -> Option<[u8; 16]> {
        self.token
    }

    /// Answers each request until EXIT or the end.
    pub(crate) fn serve(mut self, mut answer: impl FnMut(u32, &[u8]) -> (u32, Vec<u8>)) -> WasiRun {
        let mut run = WasiRun::default();
        while let Some((op, p)) = self.first.take().or_else(|| read_frame(&mut self.s)) {
            if op == OP_EXIT && p.len() >= 4 {
                let code = u32::from_le_bytes([p[0], p[1], p[2], p[3]]);
                run.exit = Some((code, String::from_utf8_lossy(&p[4..]).into_owned()));
                break;
            }
            if op < 16 {
                break;
            }
            if op == R_WRITE && p.len() >= 4 && p[..4] == 1u32.to_le_bytes() {
                run.stdout.extend_from_slice(&p[4..]);
            }
            let (err, data) = answer(op, &p);
            run.requests.push((op, p));
            let mut body = err.to_le_bytes().to_vec();
            body.extend_from_slice(&data);
            if self.s.write_all(&frame(OP_REPLY, &body)).is_err() {
                break;
            }
        }
        run
    }
}

/// THREAD's payload: the version, the program's token, the tid and the start argument.
pub(crate) fn thread_payload(token: &[u8; 16], tid: u32, arg: u32) -> Vec<u8> {
    let mut p = 3u32.to_le_bytes().to_vec();
    p.extend_from_slice(token);
    p.extend_from_slice(&tid.to_le_bytes());
    p.extend_from_slice(&arg.to_le_bytes());
    p
}

/// A guest end that a thread can own.
pub(crate) struct OwnedEnd(pub Arc<GuestEnd>);

impl Read for OwnedEnd {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        Read::read(&mut &*self.0, buf)
    }
}

impl Write for OwnedEnd {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        Write::write(&mut &*self.0, buf)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// A connection to the host's WASI port, as kwwasi's pthreads open them.
pub(crate) type Dial = Arc<dyn Fn() -> Arc<GuestEnd> + Send + Sync>;

/// One wasm thread kwwasi started: its tid and its connection's run.
pub(crate) struct KwThread {
    pub tid: u32,
    pub run: Option<JoinHandle<WasiRun>>,
    pub end: Arc<GuestEnd>,
}

/// kwwasi's threads: SPAWN dials a connection of its own, sends THREAD there, and a thread
/// serves its requests; the reply is the new tid (1001 on).
#[derive(Clone)]
pub(crate) struct KwThreads {
    dial: Dial,
    token: [u8; 16],
    next: Arc<AtomicU32>,
    pub threads: Arc<Mutex<Vec<KwThread>>>,
    /// Requests the threads' connections made.
    pub requests: Arc<AtomicUsize>,
}

impl KwThreads {
    pub(crate) fn new(dial: Dial, token: [u8; 16]) -> KwThreads {
        KwThreads {
            dial,
            token,
            next: Arc::new(AtomicU32::new(1001)),
            threads: Arc::new(Mutex::new(Vec::new())),
            requests: Arc::new(AtomicUsize::new(0)),
        }
    }

    /// SPAWN as kwwasi answers it, WRITE with its count, anything else ENOSYS.
    pub(crate) fn answer(&self, op: u32, p: &[u8]) -> (u32, Vec<u8>) {
        match op {
            R_SPAWN if p.len() == 4 => {
                let arg = u32::from_le_bytes([p[0], p[1], p[2], p[3]]);
                let tid = self.next.fetch_add(1, Ordering::SeqCst);
                let end = (self.dial)();
                end.write(&frame(OP_THREAD, &thread_payload(&self.token, tid, arg)));
                let kt = self.clone();
                let ours = end.clone();
                let run = thread::spawn(move || {
                    let k = FakeKwwasi::over(OwnedEnd(end.clone()));
                    let r = k.serve(|op, p| {
                        kt.requests.fetch_add(1, Ordering::SeqCst);
                        kt.answer(op, p)
                    });
                    end.shutdown_write();
                    r
                });
                self.lock().push(KwThread {
                    tid,
                    run: Some(run),
                    end: ours,
                });
                (0, tid.to_le_bytes().to_vec())
            }
            R_WRITE => (0, ((p.len() - 4) as u32).to_le_bytes().to_vec()),
            _ => (38, Vec::new()),
        }
    }

    fn lock(&self) -> std::sync::MutexGuard<'_, Vec<KwThread>> {
        self.threads.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The tids handed out so far, in order.
    pub(crate) fn tids(&self) -> Vec<u32> {
        self.lock().iter().map(|t| t.tid).collect()
    }

    /// Each thread's tid and run, once its connection ended.
    pub(crate) fn join(&self) -> Vec<(u32, WasiRun)> {
        let runs: Vec<_> = self
            .lock()
            .iter_mut()
            .filter_map(|t| Some((t.tid, t.run.take()?)))
            .collect();
        runs.into_iter()
            .map(|(tid, h)| (tid, h.join().unwrap_or_default()))
            .collect()
    }
}

fn wat(text: &str) -> Vec<u8> {
    wat::parse_str(text).expect("the test program is valid wat")
}

/// Prints its arguments, NUL after each, to fd 1 and exits with 3.
pub(crate) fn hello_wasm() -> Vec<u8> {
    wat(r#"(module
        (import "wasi_snapshot_preview1" "args_sizes_get" (func $sizes (param i32 i32) (result i32)))
        (import "wasi_snapshot_preview1" "args_get" (func $args (param i32 i32) (result i32)))
        (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
        (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
        (memory (export "memory") 1)
        (func (export "_start")
            (drop (call $sizes (i32.const 0) (i32.const 4)))
            (drop (call $args (i32.const 64) (i32.const 256)))
            (i32.store (i32.const 16) (i32.const 256))
            (i32.store (i32.const 20) (i32.load (i32.const 4)))
            (drop (call $write (i32.const 1) (i32.const 16) (i32.const 1) (i32.const 24)))
            (call $exit (i32.const 3))))"#)
}

/// Computes without end and makes no call.
pub(crate) fn loop_wasm() -> Vec<u8> {
    wat(r#"(module
        (memory (export "memory") 1)
        (func (export "_start") (loop $l (br $l))))"#)
}

/// Traps at once.
pub(crate) fn trap_wasm() -> Vec<u8> {
    wat(r#"(module
        (memory (export "memory") 1)
        (func (export "_start") unreachable))"#)
}

/// Imports wasi-threads' thread-spawn and a shared env.memory.
pub(crate) fn threads_wasm() -> Vec<u8> {
    wat(r#"(module
        (import "env" "memory" (memory 1 1 shared))
        (import "wasi" "thread-spawn" (func (param i32) (result i32)))
        (func (export "_start"))
        (func (export "wasi_thread_start") (param i32 i32)))"#)
}

/// A wasi-threads program on a shared env.memory of `pages`: `start` and `thread` are the bodies of
/// `_start` and `wasi_thread_start` ($tid, $arg), with locals $i $v $t and the helpers below.
pub(crate) fn threaded_wasm(pages: &str, start: &str, thread: &str) -> Vec<u8> {
    wat(&format!(
        r#"(module
        (import "env" "memory" (memory {pages} shared))
        (import "wasi" "thread-spawn" (func $spawn (param i32) (result i32)))
        (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
        (import "wasi_snapshot_preview1" "clock_time_get" (func $clock (param i32 i64 i32) (result i32)))
        (import "wasi_snapshot_preview1" "poll_oneoff" (func $poll (param i32 i32 i32 i32) (result i32)))
        (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
        (func $park (param $a i32)
            (loop $l (drop (memory.atomic.wait32 (local.get $a) (i32.const 0) (i64.const -1))) (br $l)))
        (func $sleep (param $ns i64)
            (i64.store (i32.const 0x200) (i64.const 0))
            (i32.store8 (i32.const 0x208) (i32.const 0))
            (i32.store (i32.const 0x210) (i32.const 1))
            (i64.store (i32.const 0x218) (local.get $ns))
            (i64.store (i32.const 0x220) (i64.const 0))
            (i32.store16 (i32.const 0x228) (i32.const 0))
            (drop (call $poll (i32.const 0x200) (i32.const 0x240) (i32.const 1) (i32.const 0x260))))
        (func $now (param $id i32) (param $at i32) (result i64)
            (drop (call $clock (local.get $id) (i64.const 0) (local.get $at)))
            (i64.load (local.get $at)))
        (func (export "_start") (local $i i32) (local $v i32) (local $t i64)
            {start})
        (func (export "wasi_thread_start") (param $tid i32) (param $arg i32) (local $i i32) (local $v i32) (local $t i64)
            {thread}))"#
    ))
}

/// Reads 16 bytes from fd 0 and exits with 0.
pub(crate) fn read_wasm() -> Vec<u8> {
    wat(r#"(module
        (import "wasi_snapshot_preview1" "fd_read" (func $read (param i32 i32 i32 i32) (result i32)))
        (memory (export "memory") 1)
        (func (export "_start")
            (i32.store (i32.const 16) (i32.const 64))
            (i32.store (i32.const 20) (i32.const 16))
            (drop (call $read (i32.const 0) (i32.const 16) (i32.const 1) (i32.const 24)))))"#)
}

/// `module` and a custom section of `n` bytes: another module with another hash.
pub(crate) fn padded(module: &[u8], n: usize, fill: u8) -> Vec<u8> {
    let mut size = n + 2;
    let mut leb = Vec::new();
    loop {
        let b = (size & 0x7f) as u8;
        size >>= 7;
        if size == 0 {
            leb.push(b);
            break;
        }
        leb.push(b | 0x80);
    }
    let mut m = module.to_vec();
    m.push(0);
    m.extend_from_slice(&leb);
    m.extend_from_slice(&[1, b'p']);
    m.resize(m.len() + n, fill);
    m
}
