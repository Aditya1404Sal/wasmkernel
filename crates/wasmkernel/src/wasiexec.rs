// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The WASI server on vsock port 1021: it takes kwwasi's connections, gets each program's module
//! (compiled once per SHA-256 of its bytes) and runs it on a thread of its own.

use std::cell::Cell;
use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, Hasher};
use std::io::{Read, Write};
use std::net::Shutdown;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{
    AtomicBool, AtomicU64, AtomicUsize,
    Ordering::{AcqRel, Acquire, Relaxed, Release},
};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use sha2::{Digest, Sha256};
use wasmtime::{Engine, ExternType, Linker, MemoryType, Module, SharedMemory};

use crate::chanloop::{ChanApi, Request};
use crate::disk::Log;
use crate::stream::{PipeEnd, WakeFn};
use crate::vsockapi::{ConnSink, ListenerId, RawParts, Resetter, VsockStream};
use crate::wasiprog::{
    Ending, Entry, Killed, Link, OP_DATA, OP_END, OP_EXIT, OP_MODULE, OP_REPLY, OP_START,
    OP_THREAD, ProgState, ProgramCpu, ProgramStart, Reply, WASI_MODULES, WASI_PROTOCOL_VERSION,
    linker, program_clock, program_engine, reply_limit, run_entry, run_program,
};

/// kwwasi's MAX_FRAME, CHUNK and the identity's size (without its u64 flags).
const MAX_FRAME: u64 = 64 << 20;
const MAX_DATA: usize = 256 << 10;
const IDENTITY: usize = 40;
const TOKEN: usize = 16;
/// How often the epoch moves while programs run.
const TICK: Duration = Duration::from_millis(20);
/// A program's thread runs its calls too, so it takes room of its own.
const PROGRAM_STACK: usize = 4 << 20;
/// The text of a module whose own memory is 64-bit; `compile` gives it as its error.
const WASM64: &str = "a wasm64 module (64-bit memory); WASI preview 1 is wasm32 only";
/// The text of a module whose own memory is shared: no reaper could sweep a memory it never sees.
const OWN_SHARED: &str = "a shared memory of its own; wasi-threads programs import env.memory";
/// How long a killed program's threads get to end by the epoch before the reaper sweeps.
const GRACE: Duration = Duration::from_millis(50);
/// How long the reaper sweeps a killed program's memory before it leaves its threads running.
const REAP_BUDGET: Duration = Duration::from_secs(5);
/// Bytes of memory one reaper step notifies over (about 1.3 ms), so programs take turns.
const REAP_STEP: u64 = 1 << 20;
/// The pause after a pass, for the woken threads to reach their trap.
const PASS_GAP: Duration = Duration::from_millis(2);

/// How the WASI server is bounded.
#[derive(Clone, Debug, PartialEq)]
pub struct WasiOptions {
    /// The vsock port kwwasi connects to.
    pub port: u32,
    /// The largest module taken, in bytes.
    pub max_module: u64,
    /// Compiled modules kept, least recently used dropped first.
    pub cache_count: usize,
    /// Bytes of module files kept (the newest stays even when larger).
    pub cache_bytes: u64,
    /// File identities remembered, oldest dropped first.
    pub identities: usize,
    /// Program threads running at once (wasi-threads threads too); past it kwwasi gets EXIT 126.
    pub program_threads: usize,
    /// wasi-threads: each thread runs on a program thread of its own on the program's shared memory.
    pub threads: bool,
}

impl WasiOptions {
    /// The CLI's: Node's values where it has them.
    pub fn open() -> WasiOptions {
        WasiOptions {
            port: 1021,
            max_module: 256 << 20,
            cache_count: 16,
            cache_bytes: 512 << 20,
            identities: 256,
            program_threads: 256,
            threads: true,
        }
    }

    /// The library's default: smaller bounds.
    pub fn closed() -> WasiOptions {
        WasiOptions {
            port: 1021,
            max_module: 64 << 20,
            cache_count: 4,
            cache_bytes: 128 << 20,
            identities: 256,
            program_threads: 16,
            threads: false,
        }
    }
}

impl Default for WasiOptions {
    fn default() -> WasiOptions {
        WasiOptions::closed()
    }
}

/// What the server has done so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WasiStats {
    /// STARTs taken, a refused one too.
    pub started: u64,
    /// Programs running now, with connections whose first frame is not read yet.
    pub running: u64,
    /// Programs ended by EXIT 126 (a refusal, also before the run) or 134 (a trap).
    pub failed: u64,
    /// wasi-threads threads running now.
    pub threads: u64,
    /// Requests made to kwwasi.
    pub requests: u64,
    /// Modules kwwasi sent (it sends none the host has).
    pub received: u64,
    /// Compiled modules kept.
    pub cached: u64,
    /// Threads of killed programs still parked after the reaper's budget, left running.
    pub stuck: u64,
}

/// A running WASI server. Dropping it leaves the server serving until the machine ends.
pub struct WasiServer {
    port: u32,
    id: ListenerId,
    core: Arc<WasiCore>,
    api: ChanApi,
}

impl WasiServer {
    pub(crate) fn new(port: u32, id: ListenerId, core: Arc<WasiCore>, api: ChanApi) -> WasiServer {
        WasiServer {
            port,
            id,
            core,
            api,
        }
    }

    /// The vsock port served.
    pub fn port(&self) -> u32 {
        self.port
    }

    pub fn stats(&self) -> WasiStats {
        self.core.stats()
    }

    /// Stops accepting; the programs that run go on.
    pub fn close(&self) {
        self.api.send(Request::Unlisten(self.id));
    }

    #[cfg(test)]
    pub(crate) fn set_reap_budget(&self, d: Duration) {
        *lock(&self.core.reaper.0.budget) = d;
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// What the programs share: their Engine, the module cache, the counts, the clock offset, the
/// running wasi-threads programs and their reaper.
pub(crate) struct WasiCore {
    engine: Engine,
    cache: ModuleCache,
    opts: WasiOptions,
    log: Log,
    started: AtomicU64,
    /// Program threads that are not (yet) wasi-threads threads.
    running: AtomicUsize,
    threads: AtomicUsize,
    stuck: AtomicU64,
    failed: AtomicU64,
    requests: AtomicU64,
    received: AtomicU64,
    clock_best: Mutex<Option<(i128, Instant)>>,
    ticking: AtomicBool,
    /// Threaded programs by token, until they end (at most one per running program thread).
    programs: Mutex<Vec<Arc<ProgramShared>>>,
    reaper: Reaper,
}

impl WasiCore {
    pub(crate) fn new(opts: &WasiOptions, log: Log) -> wasmtime::Result<Arc<WasiCore>> {
        Ok(Arc::new(WasiCore {
            engine: program_engine(opts.threads)?,
            cache: ModuleCache::new(opts.cache_count, opts.cache_bytes, opts.identities),
            opts: opts.clone(),
            reaper: Reaper::new(log.clone()),
            log,
            started: AtomicU64::new(0),
            running: AtomicUsize::new(0),
            threads: AtomicUsize::new(0),
            stuck: AtomicU64::new(0),
            failed: AtomicU64::new(0),
            requests: AtomicU64::new(0),
            received: AtomicU64::new(0),
            clock_best: Mutex::new(None),
            ticking: AtomicBool::new(false),
            programs: Mutex::new(Vec::new()),
        }))
    }

    /// Program threads in use: programs, connections not yet known, and wasi-threads threads.
    fn busy(&self) -> usize {
        self.running.load(Acquire) + self.threads.load(Acquire)
    }

    /// The running threaded program whose token `t` is.
    fn program(&self, t: &[u8]) -> Option<Arc<ProgramShared>> {
        lock(&self.programs)
            .iter()
            .find(|p| p.token[..] == *t)
            .cloned()
    }

    /// While programs run, bumps the epoch every `TICK`: a kill's own bump can land between a
    /// program's flag check and its next deadline, and this one then ends it.
    fn ensure_ticker(self: &Arc<Self>) {
        if self.ticking.swap(true, AcqRel) {
            return;
        }
        let core = self.clone();
        let tick = move || {
            loop {
                thread::sleep(TICK);
                core.engine.increment_epoch();
                if core.busy() == 0 {
                    core.ticking.store(false, Release);
                    // A program that began after the check found the flag still set.
                    if core.busy() == 0 || core.ticking.swap(true, AcqRel) {
                        return;
                    }
                }
            }
        };
        if thread::Builder::new()
            .name("wasi-tick".into())
            .spawn(tick)
            .is_err()
        {
            self.ticking.store(false, Release);
        }
    }

    pub(crate) fn stats(&self) -> WasiStats {
        WasiStats {
            started: self.started.load(Relaxed),
            running: self.running.load(Acquire) as u64,
            failed: self.failed.load(Relaxed),
            threads: self.threads.load(Acquire) as u64,
            requests: self.requests.load(Relaxed),
            received: self.received.load(Relaxed),
            cached: self.cache.len() as u64,
            stuck: self.stuck.load(Acquire),
        }
    }

    /// What the loop does with a connection to the port: a thread of its own up to the cap, an
    /// EXIT 126 past it. It never blocks and never runs a program.
    pub(crate) fn sink(self: &Arc<Self>, api: ChanApi) -> ConnSink {
        let core = self.clone();
        let mut next = 0u64;
        Box::new(move |parts| {
            let cap = core.opts.program_threads;
            if core.busy() >= cap {
                let text = format!("the host runs its limit of {cap} program threads");
                return refuse(parts, &text);
            }
            next += 1;
            core.running.fetch_add(1, AcqRel);
            let guard = RunGuard {
                core: core.clone(),
                thread: Cell::new(false),
            };
            // The thread takes the connection from the slot; a thread that cannot start leaves it.
            let slot = Arc::new(Mutex::new(Some(parts)));
            let (slot2, core2, api2) = (slot.clone(), core.clone(), api.clone());
            let run = move || {
                let guard = guard;
                let parts = lock(&slot2).take();
                if let Some(parts) = parts {
                    program_thread(parts, api2, core2, &guard);
                }
            };
            let built = thread::Builder::new()
                .name(format!("wasi-{next}"))
                .stack_size(PROGRAM_STACK)
                .spawn(run);
            if let Err(e) = built {
                (core.log)(&format!("[wasi] cannot start a thread: {e}"));
                let parts = lock(&slot).take();
                if let Some(parts) = parts {
                    refuse(parts, &format!("cannot start a thread: {e}"));
                }
            }
        })
    }
}

/// Lowers the count of running programs (or of threads, once it became one) when its thread ends.
struct RunGuard {
    core: Arc<WasiCore>,
    thread: Cell<bool>,
}

impl RunGuard {
    /// The connection is a wasi-threads thread's: counted in `threads` from now on.
    fn become_thread(&self) {
        self.core.threads.fetch_add(1, AcqRel);
        self.core.running.fetch_sub(1, AcqRel);
        self.thread.set(true);
    }
}

impl Drop for RunGuard {
    fn drop(&mut self) {
        let n = if self.thread.get() {
            &self.core.threads
        } else {
            &self.core.running
        };
        n.fetch_sub(1, AcqRel);
    }
}

fn frame(op: u32, payload: &[&[u8]]) -> Vec<u8> {
    let len: usize = payload.iter().map(|p| p.len()).sum();
    let mut f = Vec::with_capacity(8 + len);
    f.extend_from_slice(&op.to_le_bytes());
    f.extend_from_slice(&(len as u32).to_le_bytes());
    payload.iter().for_each(|p| f.extend_from_slice(p));
    f
}

fn exit_frame(code: u32, text: &str) -> Vec<u8> {
    frame(OP_EXIT, &[&code.to_le_bytes(), text.as_bytes()])
}

/// Past the cap: EXIT 126 and a half-close at once, written on the loop without a thread.
fn refuse(parts: RawParts, text: &str) {
    let RawParts { tx, rx, .. } = parts;
    let _ = tx.try_write(&exit_frame(126, &format!("kwwasi: {text}")));
    tx.end(PipeEnd::Eof);
    drop((tx, rx));
}

/// One connection on a thread of its own; its closing kills the program, also in a computation.
fn program_thread(parts: RawParts, api: ChanApi, core: Arc<WasiCore>, guard: &RunGuard) {
    core.ensure_ticker();
    let conn = Arc::new(Conn {
        kill: Arc::new(AtomicBool::new(false)),
        target: Mutex::new(None),
    });
    let (hook, engine) = (conn.clone(), core.engine.clone());
    let on_closed: WakeFn = Arc::new(move || hook.closed(&engine));
    let stream = VsockStream::from_parts_with(parts, api, Some(on_closed));
    let spare = stream.try_clone();
    let log = core.log.clone();
    let run = catch_unwind(AssertUnwindSafe(|| {
        run_connection(stream, core, &conn, guard)
    }));
    if run.is_err() {
        log("[wasi] a program thread panicked; connection reset");
        if let Ok(s) = spare {
            s.reset();
        }
        let target = lock(&conn.target).take();
        if let Some(t) = target {
            t.program.end(None);
            t.program.core.reaper.kill(t.program.clone());
        }
    }
}

/// One connection's kill flag (a program's own) and, once it is a part of a threaded program,
/// that program.
struct Conn {
    kill: Arc<AtomicBool>,
    target: Mutex<Option<Target>>,
}

#[derive(Clone)]
struct Target {
    program: Arc<ProgramShared>,
    part: u64,
}

impl Conn {
    /// The connection ended (on the loop: nothing here blocks).
    fn closed(&self, engine: &Engine) {
        self.kill.store(true, Release);
        engine.increment_epoch();
        let t = lock(&self.target).clone();
        if let Some(t) = t {
            t.program.part_lost(t.part);
        }
    }

    /// The connection is `t`'s part now; one that ended meanwhile ends the program.
    fn attach(&self, t: Target) {
        *lock(&self.target) = Some(t.clone());
        if self.kill.load(Acquire) {
            t.program.part_lost(t.part);
        }
    }
}

fn word(b: &[u8]) -> u32 {
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

/// A frame's op and payload length.
fn read_head(r: &mut impl Read) -> Option<(u32, usize)> {
    let mut h = [0u8; 8];
    r.read_exact(&mut h).ok()?;
    Some((word(&h[..4]), word(&h[4..]) as usize))
}

/// `n` bytes, growing as they arrive; None when the connection ends first.
fn read_payload(r: &mut impl Read, n: usize) -> Option<Vec<u8>> {
    let mut v = Vec::new();
    r.take(n as u64).read_to_end(&mut v).ok()?;
    (v.len() == n).then_some(v)
}

/// A cursor over a START payload.
struct Cursor<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).filter(|e| *e <= self.b.len());
        let end = end.ok_or("Offset is outside the bounds of the DataView")?;
        let s = &self.b[self.at..end];
        self.at = end;
        Ok(s)
    }

    fn u32(&mut self) -> Result<u32, String> {
        self.take(4).map(word)
    }

    fn u64(&mut self) -> Result<u64, String> {
        self.take(8).map(le64)
    }

    fn string(&mut self) -> Result<Vec<u8>, String> {
        let n = self.u32()? as usize;
        self.take(n).map(<[u8]>::to_vec)
    }
}

fn le64(b: &[u8]) -> u64 {
    u64::from(word(b)) | u64::from(word(&b[4..])) << 32
}

/// What START brings after its version.
struct Start {
    identity: Identity,
    size: u64,
    unsettled: bool,
    real: u64,
    mono: u64,
    args: Vec<Vec<u8>>,
    env: Vec<Vec<u8>>,
    preopens: Vec<(u32, Vec<u8>)>,
}

fn parse_start(c: &mut Cursor) -> Result<Start, String> {
    let (argc, envc, npre) = (c.u32()?, c.u32()?, c.u32()?);
    let mut identity = [0u8; IDENTITY];
    identity.copy_from_slice(c.take(IDENTITY)?);
    let flags = c.u64()?;
    let (real, mono) = (c.u64()?, c.u64()?);
    let each = |c: &mut Cursor, n: u32| (0..n).map(|_| c.string()).collect::<Result<Vec<_>, _>>();
    let args = each(c, argc)?;
    let env = each(c, envc)?;
    let preopens = (0..npre)
        .map(|_| Ok((c.u32()?, c.string()?)))
        .collect::<Result<Vec<_>, String>>()?;
    Ok(Start {
        identity,
        size: le64(&identity),
        unsettled: flags & 1 != 0,
        real,
        mono,
        args,
        env,
        preopens,
    })
}

/// Sixteen bytes nothing predicts: kwwasi brings them back with a thread's connection.
fn new_token() -> [u8; TOKEN] {
    let mut t = [0u8; TOKEN];
    for half in t.chunks_mut(8) {
        half.copy_from_slice(&RandomState::new().build_hasher().finish().to_le_bytes());
    }
    t
}

/// The module's DATA frames, `size` bytes, and END; the flag is whether END's identity is
/// START's. None when kwwasi went away or broke the protocol.
fn receive_module(s: &mut VsockStream, size: u64, identity: &Identity) -> Option<(Vec<u8>, bool)> {
    let mut bytes: Vec<u8> = Vec::new();
    loop {
        let (op, len) = read_head(s)?;
        let at = bytes.len() as u64;
        if at < size {
            if op != OP_DATA || len == 0 || len > MAX_DATA || len as u64 > size - at {
                return None;
            }
            let from = bytes.len();
            bytes.resize(from + len, 0);
            s.read_exact(&mut bytes[from..]).ok()?;
        } else {
            if op != OP_END || len != IDENTITY + 8 {
                return None;
            }
            let mut end = [0u8; IDENTITY + 8];
            s.read_exact(&mut end).ok()?;
            return Some((bytes, end[..IDENTITY] == identity[..]));
        }
    }
}

/// kwwasi's side of one program: its requests go out as frames and each is answered by one REPLY.
struct StreamLink {
    stream: VsockStream,
    kill: Arc<AtomicBool>,
    core: Arc<WasiCore>,
    name: String,
    /// A threaded program's main link: its requests and the program's EXIT do not interleave.
    gate: Option<Arc<ProgramShared>>,
}

impl StreamLink {
    fn broken(&self, line: &str) -> Killed {
        (self.core.log)(&format!("[wasi] {}: {line}; connection reset", self.name));
        self.stream.reset();
        Killed
    }
}

impl Link for StreamLink {
    fn call(&mut self, op: u32, req: &[u8], tail: &[&[u8]]) -> Result<Reply, Killed> {
        if self.kill.load(Acquire) {
            return Err(Killed);
        }
        let mut parts = vec![req];
        parts.extend_from_slice(tail);
        {
            let main = self.gate.as_ref().map(|p| lock(&p.main));
            // The program ended: its EXIT went out.
            if main.as_ref().is_some_and(|m| m.is_none()) {
                return Err(Killed);
            }
            self.core.requests.fetch_add(1, Relaxed);
            self.stream
                .write_all(&frame(op, &parts))
                .map_err(|_| Killed)?;
        }
        let (rop, len) = read_head(&mut self.stream).ok_or(Killed)?;
        if rop != OP_REPLY || len < 4 {
            return Err(self.broken("unexpected frame from kwwasi"));
        }
        if len - 4 > reply_limit(op, req) {
            return Err(self.broken(&format!("a reply of {len} bytes from kwwasi")));
        }
        let mut body = vec![0u8; len];
        self.stream.read_exact(&mut body).map_err(|_| Killed)?;
        let data = body.split_off(4);
        Ok(Reply {
            err: word(&body),
            data,
        })
    }

    fn sleep(&mut self, d: Duration) -> Result<(), Killed> {
        // The connection's end wakes it.
        match self.stream.wait_closed(Some(d)) {
            Some(_) => Err(Killed),
            None if self.kill.load(Acquire) => Err(Killed),
            None => Ok(()),
        }
    }

    fn log(&self, line: &str) {
        (self.core.log)(line);
    }
}

/// Runs one connection on the program's thread, in Node's order: START (or THREAD), the module,
/// the checks, the program, its ending. `conn.kill` is set when the connection ends.
fn run_connection(stream: VsockStream, core: Arc<WasiCore>, conn: &Conn, guard: &RunGuard) {
    let mut s = stream;
    let Some((op, len)) = read_head(&mut s) else {
        return s.reset();
    };
    if (op != OP_START && op != OP_THREAD) || len as u64 > MAX_FRAME {
        (core.log)(&format!("[wasi] bad first frame (op {op}, {len} bytes)"));
        return s.reset();
    }
    let Some(payload) = read_payload(&mut s, len) else {
        return s.reset();
    };
    if op == OP_THREAD {
        return run_thread(s, &payload, &core, conn, guard);
    }
    core.started.fetch_add(1, Relaxed);
    run_start(s, &payload, &core, conn);
}

/// EXIT with `code` and `text`, then nothing more from this side. 126 and 134 count as failed.
fn finish(s: &VsockStream, core: &WasiCore, code: u32, text: &str) {
    if code == 126 || code == 134 {
        core.failed.fetch_add(1, Relaxed);
    }
    let mut w = s;
    let _ = w.write_all(&exit_frame(code, text));
    let _ = s.shutdown(Shutdown::Write);
}

fn run_start(mut s: VsockStream, payload: &[u8], core: &Arc<WasiCore>, conn: &Conn) {
    let kill = conn.kill.clone();
    let host = Instant::now();
    let mut cur = Cursor { b: payload, at: 0 };
    match cur.u32() {
        Ok(v) if v == WASI_PROTOCOL_VERSION => {}
        Ok(v) => {
            let text =
                format!("kwwasi: protocol version {v}, the host speaks {WASI_PROTOCOL_VERSION}");
            return finish(&s, core, 126, &text);
        }
        Err(e) => return bad_start(&s, core, &e),
    }
    let st = match parse_start(&mut cur) {
        Ok(st) => st,
        Err(e) => return bad_start(&s, core, &e),
    };
    let name = String::from_utf8_lossy(st.args.first().map_or(&[][..], Vec::as_slice)).into_owned();
    let refuse =
        |s: &VsockStream, text: &str| finish(s, core, 126, &format!("kwwasi: {name}: {text}"));
    if st.size > core.opts.max_module {
        let text = format!(
            "{} bytes, larger than the host takes ({})",
            st.size, core.opts.max_module
        );
        return refuse(&s, &text);
    }
    let token = new_token();
    let module_frame = |sent: u32| frame(OP_MODULE, &[&sent.to_le_bytes(), &token]);
    // The module: compiled before for this identity, or sent now (always for a file just changed).
    let got = (!st.unsettled).then(|| core.cache.acquire(&st.identity, &kill));
    let module = match got {
        Some(Acquired::Killed) => return s.reset(),
        Some(Acquired::Module(m)) => {
            if s.write_all(&module_frame(0)).is_err() {
                return s.reset();
            }
            m
        }
        other => {
            // Dropped on any way out: the next run of the identity then sends it.
            let claim = match other {
                Some(Acquired::Claim(c)) => Some(c),
                _ => None,
            };
            if s.write_all(&module_frame(1)).is_err() {
                return s.reset();
            }
            let Some((bytes, same)) = receive_module(&mut s, st.size, &st.identity) else {
                (core.log)(&format!(
                    "[wasi] {name}: kwwasi did not send the module; connection reset"
                ));
                return s.reset();
            };
            core.received.fetch_add(1, Relaxed);
            let (key, compiled) = core.cache.compile(&core.engine, &bytes);
            drop(bytes);
            let module = match compiled {
                Ok(m) => m,
                Err(text) => {
                    drop(claim);
                    let text = if text == WASM64 || text == OWN_SHARED {
                        text
                    } else {
                        format!("not a valid WebAssembly module: {text}")
                    };
                    return refuse(&s, &text);
                }
            };
            if let Some(c) = claim {
                c.settle(same.then_some(key));
            }
            module
        }
    };
    if let Err(text) = check_imports(&module, &name, core.opts.threads) {
        return finish(&s, core, 126, &text);
    }
    let clock = program_clock(&mut lock(&core.clock_best), st.real, st.mono, host);
    let Ok(link_stream) = s.try_clone() else {
        return s.reset();
    };
    let start = ProgramStart {
        name: name.clone(),
        args: st.args,
        env: st.env,
        preopens: st.preopens,
        clock,
    };
    let linker = match linker(&core.engine, &module) {
        Ok(l) => l,
        Err(e) => return refuse(&s, &e.root_cause().to_string()),
    };
    if let Some(ty) = shared_memory_import(&module) {
        let program = match ProgramShared::new(core, &s, token, module, linker, start, ty, &kill) {
            Ok(p) => p,
            Err(text) => return refuse(&s, &text),
        };
        return run_main(program, link_stream, conn);
    }
    let link = StreamLink {
        stream: link_stream,
        kill: kill.clone(),
        core: core.clone(),
        name: name.clone(),
        gate: None,
    };
    let state = ProgState::new(Box::new(link), start, kill.clone());
    let ending = run_program(&core.engine, &module, &linker, state);
    // Any ending of a program whose connection went is a kill, never a success.
    let ending = if kill.load(Acquire) {
        Ending::Killed
    } else {
        ending
    };
    match ending {
        Ending::Exit(n) => finish(&s, core, n, ""),
        Ending::Returned => finish(&s, core, 0, ""),
        Ending::Trap(t) => finish(&s, core, 134, &format!("kwwasi: {name}: wasm trap: {t}")),
        Ending::Refused(t) => refuse(&s, &t),
        Ending::Killed => {
            (core.log)(&format!(
                "[wasi] {name}: kwwasi went away; worker terminated"
            ));
            s.reset();
        }
    }
}

/// The env.memory a module imports, when it is shared: a wasi-threads program's.
fn shared_memory_import(module: &Module) -> Option<MemoryType> {
    module.imports().find_map(|i| match i.ty() {
        ExternType::Memory(t) if i.module() == "env" && i.name() == "memory" && t.is_shared() => {
            Some(t)
        }
        _ => None,
    })
}

/// A threaded program's `_start`, on the main connection's thread.
fn run_main(program: Arc<ProgramShared>, link_stream: VsockStream, conn: &Conn) {
    let core = &program.core;
    let Some(part) = program.add_part(None) else {
        return;
    };
    lock(&core.programs).push(program.clone());
    conn.attach(Target {
        program: program.clone(),
        part: part.id,
    });
    let _cpu = program.cpu.join();
    let link = StreamLink {
        stream: link_stream,
        kill: program.kill.clone(),
        core: core.clone(),
        name: program.name.clone(),
        gate: Some(program.clone()),
    };
    let state = ProgState::new(Box::new(link), program.start.clone(), program.kill.clone())
        .with_shared(program.memory.clone(), program.cpu.clone());
    let ending = run_program(&core.engine, &program.module, &program.linker, state);
    program.conclude(ending, part.id, None);
    // The loop's hook must not hold the last reference (the memory, maybe the Engine).
    lock(&conn.target).take();
}

/// THREAD: one wasi-threads thread of a running program, on its own connection.
fn run_thread(s: VsockStream, t: &[u8], core: &Arc<WasiCore>, conn: &Conn, guard: &RunGuard) {
    if !core.opts.threads {
        let line =
            "[wasi] a THREAD connection, and this host runs no wasi-threads; connection reset";
        (core.log)(line);
        return s.reset();
    }
    let known = t.len() == 12 + TOKEN && word(t) == WASI_PROTOCOL_VERSION;
    let program = known.then(|| core.program(&t[4..4 + TOKEN])).flatten();
    let part = program
        .as_ref()
        .and_then(|p| Some((p.clone(), p.add_part(Some(s.try_clone().ok()?))?)));
    let Some((program, part)) = part else {
        (core.log)("[wasi] a thread of no running program; connection reset");
        return s.reset();
    };
    let (tid, arg) = (word(&t[4 + TOKEN..]), word(&t[8 + TOKEN..]));
    guard.become_thread();
    conn.attach(Target {
        program: program.clone(),
        part: part.id,
    });
    let _cpu = program.cpu.join();
    let link = StreamLink {
        stream: s,
        kill: program.kill.clone(),
        core: core.clone(),
        name: program.name.clone(),
        gate: None,
    };
    let state = ProgState::new(Box::new(link), program.start.clone(), program.kill.clone())
        .with_shared(program.memory.clone(), program.cpu.clone());
    let entry = Entry::Thread(tid, arg);
    let ending = run_entry(&core.engine, &program.module, &program.linker, state, entry);
    program.conclude(ending, part.id, Some(tid));
    lock(&conn.target).take();
}

/// One part (the main or a thread) of a threaded program.
struct PartEntry {
    id: u64,
    /// A thread's connection; taken when its thread returned.
    stream: Option<VsockStream>,
    returned: bool,
}

#[derive(Default)]
struct Parts {
    ended: bool,
    /// A part's connection ended while it ran; logged once.
    lost: bool,
    next: u64,
    live: Vec<PartEntry>,
    /// Of `live`, those the reaper left running.
    stuck: usize,
}

/// A running wasi-threads program: what its threads share, and how it ends as a whole.
pub(crate) struct ProgramShared {
    core: Arc<WasiCore>,
    token: [u8; TOKEN],
    name: String,
    memory: SharedMemory,
    kill: Arc<AtomicBool>,
    module: Arc<Module>,
    linker: Linker<ProgState>,
    start: ProgramStart,
    cpu: Arc<ProgramCpu>,
    /// The main connection, for EXIT: the main's requests are written under this lock too.
    main: Mutex<Option<VsockStream>>,
    /// Resets the main connection without its lock, so a kill never waits for a stuck write.
    main_reset: Resetter,
    parts: Mutex<Parts>,
    reaping: AtomicBool,
}

/// A live part of a threaded program; dropped on any way out, it leaves the program.
struct PartHandle {
    program: Arc<ProgramShared>,
    id: u64,
}

impl Drop for PartHandle {
    fn drop(&mut self) {
        self.program.part_ended(self.id);
    }
}

impl ProgramShared {
    /// A program on a shared memory made from env.memory's type; the error is EXIT 126's text.
    #[allow(clippy::too_many_arguments)]
    fn new(
        core: &Arc<WasiCore>,
        main: &VsockStream,
        token: [u8; TOKEN],
        module: Arc<Module>,
        linker: Linker<ProgState>,
        start: ProgramStart,
        ty: MemoryType,
        kill: &Arc<AtomicBool>,
    ) -> Result<Arc<ProgramShared>, String> {
        core.reaper
            .start()
            .map_err(|e| format!("cannot start the reaper: {e}"))?;
        let memory = SharedMemory::new(&core.engine, ty)
            .map_err(|e| format!("cannot make its shared memory: {}", e.root_cause()))?;
        let main = main.try_clone().map_err(|e| e.to_string())?;
        Ok(Arc::new(ProgramShared {
            core: core.clone(),
            token,
            name: start.name.clone(),
            memory,
            kill: kill.clone(),
            module,
            linker,
            start,
            cpu: Arc::new(ProgramCpu::default()),
            main_reset: main.resetter(),
            main: Mutex::new(Some(main)),
            parts: Mutex::new(Parts::default()),
            reaping: AtomicBool::new(false),
        }))
    }

    /// A new part; None once the program ended.
    fn add_part(self: &Arc<Self>, stream: Option<VsockStream>) -> Option<PartHandle> {
        let mut g = lock(&self.parts);
        if g.ended {
            return None;
        }
        g.next += 1;
        let id = g.next;
        g.live.push(PartEntry {
            id,
            stream,
            returned: false,
        });
        Some(PartHandle {
            program: self.clone(),
            id,
        })
    }

    fn part_ended(&self, id: u64) {
        let mut g = lock(&self.parts);
        if let Some(i) = g.live.iter().position(|p| p.id == id) {
            g.live.remove(i);
        }
        if g.stuck > 0 {
            g.stuck -= 1;
            self.core.stuck.fetch_sub(1, AcqRel);
        }
    }

    fn live(&self) -> usize {
        lock(&self.parts).live.len()
    }

    /// A part's connection ended while the part runs: the program is killed.
    fn part_lost(self: &Arc<Self>, id: u64) {
        let first = {
            let mut g = lock(&self.parts);
            if g.ended || !g.live.iter().any(|p| p.id == id && !p.returned) {
                return;
            }
            (!std::mem::replace(&mut g.lost, true)).then_some(g.live.len())
        };
        if let Some(n) = first {
            let workers = if n > 1 { "workers" } else { "worker" };
            let line = format!(
                "[wasi] {}: kwwasi went away; {workers} terminated",
                self.name
            );
            (self.core.log)(&line);
        }
        self.kill.store(true, Release);
        self.core.engine.increment_epoch();
        self.core.reaper.kill(self.clone());
    }

    /// What a part's ending does: a thread that returned ends alone; `proc_exit`, the end of
    /// `_start` or a trap ends the program with its status; any end after a kill is a kill.
    fn conclude(self: &Arc<Self>, ending: Ending, id: u64, tid: Option<u32>) {
        let name = &self.name;
        let status = if self.kill.load(Acquire) {
            None
        } else {
            match ending {
                Ending::Returned => return self.part_returned(id),
                Ending::Exit(n) => Some((n, String::new())),
                Ending::Trap(t) => {
                    let at = tid.map_or(String::new(), |t| format!(" (in thread {t})"));
                    Some((134, format!("kwwasi: {name}: wasm trap: {t}{at}")))
                }
                Ending::Refused(t) => Some((126, format!("kwwasi: {name}: {t}"))),
                Ending::Killed => None,
            }
        };
        self.end(status);
        self.core.reaper.kill(self.clone());
    }

    /// A thread returned: its connection is half-closed, which ends kwwasi's pthread for it.
    fn part_returned(&self, id: u64) {
        let stream = {
            let mut g = lock(&self.parts);
            let p = g.live.iter_mut().find(|p| p.id == id);
            p.and_then(|p| {
                p.returned = true;
                p.stream.take()
            })
        };
        if let Some(s) = stream {
            let _ = s.shutdown(Shutdown::Write);
        }
    }

    /// Ends the program once: EXIT with `status` on the main connection (none: its connections
    /// reset), and the kill flag for every thread.
    fn end(&self, status: Option<(u32, String)>) {
        let threads: Vec<VsockStream> = {
            let mut g = lock(&self.parts);
            if g.ended {
                return;
            }
            g.ended = true;
            self.kill.store(true, Release);
            g.live.iter_mut().filter_map(|p| p.stream.take()).collect()
        };
        self.core.engine.increment_epoch();
        lock(&self.core.programs).retain(|p| p.token != self.token);
        if status.is_none() {
            self.main_reset.reset();
        }
        let mut main = lock(&self.main);
        match (status, main.take()) {
            (Some((code, text)), Some(s)) => finish(&s, &self.core, code, &text),
            (None, Some(s)) => s.reset(),
            _ => {}
        }
        drop(main);
        for s in threads {
            s.reset();
        }
    }

    /// The reaper's budget ran out: the threads still there are left, counted and logged.
    fn left_running(&self, budget: Duration, log: &Log) {
        let n = {
            let mut g = lock(&self.parts);
            let n = g.live.len();
            g.stuck = n;
            self.core.stuck.fetch_add(n as u64, AcqRel);
            n
        };
        if n > 0 {
            let threads = if n == 1 { "thread" } else { "threads" };
            log(&format!(
                "[wasi] {}: {n} {threads} did not end {} after the kill; left running",
                self.name,
                duration_text(budget)
            ));
        }
    }
}

/// "5 s", or "100 ms" for a part of a second.
fn duration_text(d: Duration) -> String {
    if d.subsec_nanos() == 0 {
        format!("{} s", d.as_secs())
    } else {
        format!("{} ms", d.as_millis())
    }
}

#[derive(Default)]
struct ReapState {
    queue: Vec<Arc<ProgramShared>>,
    running: bool,
    closed: bool,
}

struct ReapShared {
    state: Mutex<ReapState>,
    wake: Condvar,
    log: Log,
    budget: Mutex<Duration>,
}

/// One thread, "wasi-reaper": a killed program's thread parked in `memory.atomic.wait` wakes only
/// by a notify at its address, so it notifies every word of the memory, pass after pass.
pub(crate) struct Reaper(Arc<ReapShared>);

/// One killed program being swept.
struct Job {
    program: Arc<ProgramShared>,
    killed: Instant,
    /// The next address of this pass, and when the next step may run.
    at: u64,
    not_before: Instant,
}

impl Reaper {
    fn new(log: Log) -> Reaper {
        Reaper(Arc::new(ReapShared {
            state: Mutex::new(ReapState::default()),
            wake: Condvar::new(),
            log,
            budget: Mutex::new(REAP_BUDGET),
        }))
    }

    /// Starts the thread once, before any threaded program runs.
    fn start(&self) -> std::io::Result<()> {
        let mut g = lock(&self.0.state);
        if !g.running {
            let sh = self.0.clone();
            thread::Builder::new()
                .name("wasi-reaper".into())
                .spawn(move || reap(&sh))?;
            g.running = true;
        }
        Ok(())
    }

    /// Ends `program` (as killed, unless it ended already) and sweeps its memory until its
    /// threads ended. Never blocks; once per program.
    pub(crate) fn kill(&self, program: Arc<ProgramShared>) {
        if program.reaping.swap(true, AcqRel) {
            return;
        }
        lock(&self.0.state).queue.push(program);
        self.0.wake.notify_all();
    }
}

impl Drop for Reaper {
    fn drop(&mut self) {
        lock(&self.0.state).closed = true;
        self.0.wake.notify_all();
    }
}

fn reap(sh: &ReapShared) {
    let mut jobs: Vec<Job> = Vec::new();
    loop {
        let mut g = lock(&sh.state);
        // Wait for a kill, or for the first job that may step.
        loop {
            if !g.queue.is_empty() {
                break;
            }
            let now = Instant::now();
            match jobs.iter().map(|j| j.not_before).min() {
                Some(t) if t <= now => break,
                Some(t) => {
                    g = sh
                        .wake
                        .wait_timeout(g, t - now)
                        .unwrap_or_else(PoisonError::into_inner)
                        .0;
                }
                None if g.closed => return,
                None => g = sh.wake.wait(g).unwrap_or_else(PoisonError::into_inner),
            }
        }
        let fresh = std::mem::take(&mut g.queue);
        drop(g);
        for program in fresh {
            program.end(None);
            let killed = Instant::now();
            jobs.push(Job {
                program,
                killed,
                at: 0,
                not_before: killed + GRACE,
            });
        }
        let budget = *lock(&sh.budget);
        jobs.retain_mut(|j| j.step(budget, &sh.log));
    }
}

impl Job {
    /// One step of a pass (`REAP_STEP` bytes); false once the job is over.
    fn step(&mut self, budget: Duration, log: &Log) -> bool {
        let now = Instant::now();
        if self.program.live() == 0 {
            return false;
        }
        if now >= self.killed + budget {
            self.program.left_running(budget, log);
            return false;
        }
        if now < self.not_before {
            return true;
        }
        // The memory's current size: a thread may have grown it.
        let memory = &self.program.memory;
        let size = memory.data_size() as u64;
        let end = (self.at + REAP_STEP).min(size);
        let mut a = self.at;
        while a + 4 <= end {
            let _ = memory.atomic_notify(a, u32::MAX);
            a += 4;
        }
        self.at = end;
        if end >= size {
            self.at = 0;
            self.not_before = now + PASS_GAP;
        }
        true
    }
}

fn bad_start(s: &VsockStream, core: &WasiCore, why: &str) {
    (core.log)(&format!("[wasi] bad START frame: {why}"));
    s.reset();
}

/// Node's checks on a compiled module, in its order; the error is the EXIT 126 text.
pub(crate) fn check_imports(module: &Module, name: &str, threads_on: bool) -> Result<(), String> {
    let fail = |t: &str| Err(format!("kwwasi: {name}: {t}"));
    let mut memory = None;
    let mut spawn = false;
    for imp in module.imports() {
        let (m, n) = (imp.module(), imp.name());
        if WASI_MODULES.contains(&m) {
            continue;
        }
        match imp.ty() {
            ExternType::Memory(t) if m == "env" && n == "memory" => memory = Some(t),
            ExternType::Func(_) if m == "wasi" && n == "thread-spawn" => spawn = true,
            _ => {
                return fail(&format!(
                    "imports {m}.{n}; only wasi_snapshot_preview1, wasi_unstable, and for wasi-threads wasi.thread-spawn and env.memory, are provided"
                ));
            }
        }
    }
    let exports_func = |what: &str| {
        module
            .exports()
            .any(|e| e.name() == what && matches!(e.ty(), ExternType::Func(_)))
    };
    if !exports_func("_start") {
        return fail("no _start export (not a WASI command)");
    }
    let shared = memory.as_ref().is_some_and(|t| t.is_shared());
    if memory.as_ref().is_some_and(|t| t.is_64()) {
        return fail("imports a memory this host cannot make (64-bit)");
    }
    if spawn && !shared {
        return fail("imports wasi.thread-spawn but no shared env.memory (wasi-threads needs one)");
    }
    if spawn && !exports_func("wasi_thread_start") {
        return fail("imports wasi.thread-spawn but exports no wasi_thread_start");
    }
    if !threads_on && (spawn || shared) {
        let what = if spawn {
            "a wasi-threads module"
        } else {
            "a module with a shared memory"
        };
        return fail(&format!(
            "{what} cannot run on this host (wasi-threads is off)"
        ));
    }
    Ok(())
}

/// A module's identity as kwwasi gives it: size, dev, ino, mtime, ctime of the file.
pub(crate) type Identity = [u8; IDENTITY];
/// The SHA-256 of a module's bytes.
pub(crate) type Key = [u8; 32];

enum Slot {
    Compiling,
    Ready(Arc<Module>),
}

struct Cached {
    key: Key,
    slot: Slot,
    bytes: u64,
}

struct IdEntry {
    id: Identity,
    serial: u64,
    /// The claim's run is still sending the module.
    pending: bool,
    key: Option<Key>,
}

#[derive(Default)]
struct CacheState {
    /// Least recently used first.
    modules: Vec<Cached>,
    bytes: u64,
    /// Oldest first.
    ids: Vec<IdEntry>,
    serial: u64,
}

struct CacheShared {
    state: Mutex<CacheState>,
    changed: Condvar,
    count: usize,
    limit: u64,
    identities: usize,
    /// Runs once in the next compile, before the compiler.
    #[cfg(test)]
    before_compile: Mutex<Option<Box<dyn FnOnce() + Send>>>,
}

impl CacheShared {
    fn state(&self) -> MutexGuard<'_, CacheState> {
        lock(&self.state)
    }

    fn wait<'a>(&self, g: MutexGuard<'a, CacheState>) -> MutexGuard<'a, CacheState> {
        self.changed.wait(g).unwrap_or_else(PoisonError::into_inner)
    }

    /// As `wait`, for at most `d`.
    fn wait_for<'a>(
        &self,
        g: MutexGuard<'a, CacheState>,
        d: Duration,
    ) -> MutexGuard<'a, CacheState> {
        match self.changed.wait_timeout(g, d) {
            Ok((g, _)) => g,
            Err(e) => e.into_inner().0,
        }
    }
}

/// Compiled modules by the SHA-256 of their bytes, at most `count` and `bytes` (least recently
/// used first, the newest kept even when it alone is larger), and the identities kwwasi gave for
/// them, at most `identities`, oldest first. One compile per hash at a time.
pub(crate) struct ModuleCache(Arc<CacheShared>);

/// What `acquire` gives: the module of an identity, or the duty to send it.
pub(crate) enum Acquired {
    Module(Arc<Module>),
    Claim(Claim),
    /// `kill` was set while the identity was being sent by another run.
    Killed,
}

/// The right to send the module of one identity; others of it wait until it is settled.
pub(crate) struct Claim {
    shared: Arc<CacheShared>,
    id: Identity,
    serial: u64,
    done: bool,
}

impl Claim {
    /// The module compiled under `key` is the one the identity names, or None: the identity
    /// is forgotten and the next waiter sends it.
    pub(crate) fn settle(mut self, key: Option<Key>) {
        self.finish(key);
    }

    fn finish(&mut self, key: Option<Key>) {
        if std::mem::replace(&mut self.done, true) {
            return;
        }
        let mut g = self.shared.state();
        let at = g
            .ids
            .iter()
            .position(|e| e.id == self.id && e.serial == self.serial);
        if let Some(i) = at {
            match key {
                Some(k) => {
                    g.ids[i].pending = false;
                    g.ids[i].key = Some(k);
                }
                None => {
                    g.ids.remove(i);
                }
            }
        }
        drop(g);
        self.shared.changed.notify_all();
    }
}

impl Drop for Claim {
    fn drop(&mut self) {
        self.finish(None);
    }
}

impl ModuleCache {
    pub(crate) fn new(count: usize, bytes: u64, identities: usize) -> ModuleCache {
        ModuleCache(Arc::new(CacheShared {
            state: Mutex::new(CacheState::default()),
            changed: Condvar::new(),
            count: count.max(1),
            limit: bytes,
            identities: identities.max(1),
            #[cfg(test)]
            before_compile: Mutex::new(None),
        }))
    }

    pub(crate) fn len(&self) -> usize {
        self.0.state().modules.len()
    }

    /// The module for `id`, or a claim: the caller sends the bytes and settles it. A run that
    /// finds its identity being sent waits for that run, or until `kill` is set.
    pub(crate) fn acquire(&self, id: &Identity, kill: &AtomicBool) -> Acquired {
        let sh = &self.0;
        let mut g = sh.state();
        loop {
            let Some(i) = g.ids.iter().position(|e| e.id == *id) else {
                g.serial += 1;
                let serial = g.serial;
                g.ids.push(IdEntry {
                    id: *id,
                    serial,
                    pending: true,
                    key: None,
                });
                while g.ids.len() > sh.identities {
                    g.ids.remove(0);
                }
                return Acquired::Claim(Claim {
                    shared: sh.clone(),
                    id: *id,
                    serial,
                    done: false,
                });
            };
            // Most recently used last.
            let entry = g.ids.remove(i);
            let serial = entry.serial;
            let (pending, key) = (entry.pending, entry.key);
            g.ids.push(entry);
            if pending {
                if kill.load(Acquire) {
                    return Acquired::Killed;
                }
                g = sh.wait_for(g, TICK);
                continue;
            }
            if let Some(m) = key.and_then(|k| touch(&mut g, &k)) {
                return Acquired::Module(m);
            }
            // Its module was dropped or never came: forget the identity, and send it again.
            g.ids.retain(|e| !(e.id == *id && e.serial == serial));
        }
    }

    /// The module of `bytes`: the one compiled before, or compiled now (a second run of the same
    /// bytes waits for the first compile). The error is the compiler's text.
    pub(crate) fn compile(
        &self,
        engine: &Engine,
        bytes: &[u8],
    ) -> (Key, Result<Arc<Module>, String>) {
        let key: Key = Sha256::digest(bytes).into();
        let sh = &self.0;
        let mut g = sh.state();
        loop {
            match g.modules.iter().position(|c| c.key == key) {
                Some(i) if matches!(g.modules[i].slot, Slot::Compiling) => g = sh.wait(g),
                Some(_) => {
                    if let Some(m) = touch(&mut g, &key) {
                        return (key, Ok(m));
                    }
                }
                None => break,
            }
        }
        g.modules.push(Cached {
            key,
            slot: Slot::Compiling,
            bytes: bytes.len() as u64,
        });
        g.bytes += bytes.len() as u64;
        drop(g);
        let mut slot = SlotGuard {
            sh,
            key,
            armed: true,
        };
        #[cfg(test)]
        {
            let hook = lock(&sh.before_compile).take();
            if let Some(f) = hook {
                f();
            }
        }
        let compiled = match own_memory_refusal(bytes) {
            Some(text) => Err(text.to_string()),
            None => Module::new(engine, bytes).map_err(|e| e.root_cause().to_string()),
        };
        slot.armed = false;
        let mut g = sh.state();
        let at = g.modules.iter().position(|c| c.key == key);
        let result = match (compiled, at) {
            (Ok(m), Some(i)) => {
                let m = Arc::new(m);
                g.modules[i].slot = Slot::Ready(m.clone());
                Ok(m)
            }
            (Ok(m), None) => Ok(Arc::new(m)),
            (Err(text), at) => {
                if let Some(i) = at {
                    let c = g.modules.remove(i);
                    g.bytes -= c.bytes;
                }
                Err(text)
            }
        };
        // The module just compiled stays, even when it alone is over a limit.
        while g.modules.len() > 1 && (g.modules.len() > sh.count || g.bytes > sh.limit) {
            let Some(i) = g
                .modules
                .iter()
                .position(|c| matches!(c.slot, Slot::Ready(_)) && c.key != key)
            else {
                break;
            };
            let c = g.modules.remove(i);
            g.bytes -= c.bytes;
        }
        drop(g);
        sh.changed.notify_all();
        (key, result)
    }
}

/// Frees a compiling slot when the compiler panics, so later compiles of the bytes do not wait.
struct SlotGuard<'a> {
    sh: &'a CacheShared,
    key: Key,
    armed: bool,
}

impl Drop for SlotGuard<'_> {
    fn drop(&mut self) {
        if !self.armed {
            return;
        }
        let mut g = self.sh.state();
        let at = g.modules.iter().position(|c| c.key == self.key);
        if let Some(i) = at.filter(|&i| matches!(g.modules[i].slot, Slot::Compiling)) {
            let c = g.modules.remove(i);
            g.bytes -= c.bytes;
        }
        drop(g);
        self.sh.changed.notify_all();
    }
}

/// The module under `key`, moved to the newest place; None when it is gone or compiling.
fn touch(g: &mut CacheState, key: &Key) -> Option<Arc<Module>> {
    let i = g.modules.iter().position(|c| c.key == *key)?;
    let Slot::Ready(m) = &g.modules[i].slot else {
        return None;
    };
    let m = m.clone();
    let c = g.modules.remove(i);
    g.modules.push(c);
    Some(m)
}

/// Why the module's own memories (its memory section) cannot run here, read from the section
/// headers: a 64-bit one, or a shared one. Only needs to be right for a module that compiles.
fn own_memory_refusal(b: &[u8]) -> Option<&'static str> {
    let mut at = 8;
    let byte = |at: &mut usize| {
        let v = *b.get(*at)?;
        *at += 1;
        Some(v)
    };
    let leb = |at: &mut usize| {
        let mut v = 0u64;
        for shift in (0..64).step_by(7) {
            let c = byte(at)?;
            v |= u64::from(c & 0x7f) << shift;
            if c & 0x80 == 0 {
                return Some(v);
            }
        }
        None
    };
    // Each memory: flags, the minimum, the maximum (flag 1), the page size (flag 8).
    let memories = |at: &mut usize| -> Option<Option<&'static str>> {
        for _ in 0..leb(at)? {
            let flags = byte(at)?;
            if flags & 4 != 0 {
                return Some(Some(WASM64));
            }
            if flags & 2 != 0 {
                return Some(Some(OWN_SHARED));
            }
            leb(at)?;
            for bit in [1, 8] {
                if flags & bit != 0 {
                    leb(at)?;
                }
            }
        }
        Some(None)
    };
    let scan = |at: &mut usize| -> Option<Option<&'static str>> {
        while *at < b.len() {
            let id = byte(at)?;
            let size = leb(at)?;
            if id > 5 {
                return Some(None);
            }
            if id == 5 {
                return memories(at);
            }
            *at = at.checked_add(usize::try_from(size).ok()?)?;
        }
        Some(None)
    };
    scan(&mut at).flatten()
}

#[cfg(test)]
mod tests {
    use std::sync::{MutexGuard, PoisonError};
    use std::thread;
    use std::time::{Duration, Instant};

    use std::sync::Arc;
    use std::sync::atomic::Ordering;
    use std::thread::JoinHandle;

    use super::{WasiOptions, WasiServer};
    use crate::limits::ChannelLimits;
    use crate::ttytest::{ApiRig, FakeKwtty, GuestEnd, GuestEndState, Prog};
    use crate::vsocktest::Rng;
    use crate::wasiprog::{
        OP_DATA, OP_END, OP_EXIT, OP_MODULE, OP_REPLY, OP_START, OP_THREAD, R_READ, R_WRITE,
    };
    use crate::wasitest::{
        Dial, FakeKwwasi, KwThreads, OwnedEnd, WasiRun, WasiStart, frame, hello_wasm, identity,
        loop_wasm, padded, read_frame, read_wasm, thread_payload, threaded_wasm, threads_wasm,
        trap_wasm,
    };

    const SEC: Duration = Duration::from_secs(1);

    fn rig() -> ApiRig {
        ApiRig::new(ChannelLimits::closed(), |_| Prog::Mute)
    }

    fn guest(rig: &ApiRig) -> MutexGuard<'_, FakeKwtty> {
        rig.kw.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn serve(rig: &ApiRig, opts: &WasiOptions) -> WasiServer {
        rig.machine.serve_wasi(opts).expect("port 1021 is free")
    }

    fn eventually(what: &str, limit: Duration, done: impl Fn() -> bool) {
        let t = Instant::now();
        while !done() {
            assert!(t.elapsed() < limit, "{what}: not within {limit:?}");
            thread::sleep(Duration::from_millis(1));
        }
    }

    fn logged(rig: &ApiRig, line: &str) -> bool {
        rig.lines.lock().unwrap().iter().any(|l| l == line)
    }

    /// WRITE answers with its byte count, anything else with ENOSYS.
    fn echo(op: u32, p: &[u8]) -> (u32, Vec<u8>) {
        match op {
            R_WRITE => (0, ((p.len() - 4) as u32).to_le_bytes().to_vec()),
            _ => (38, Vec::new()),
        }
    }

    /// One run over a dial to port 1021: whether MODULE asked for the bytes, and the result.
    fn run(rig: &ApiRig, st: &WasiStart, module: &[u8]) -> (Option<bool>, WasiRun) {
        let end = guest(rig).dial(1021);
        let k = FakeKwwasi::start(&*end, st, module);
        let asked = k.module_asked();
        let r = k.serve(echo);
        end.shutdown_write();
        (asked, r)
    }

    fn start_of(module: &[u8], tag: u64) -> WasiStart {
        WasiStart::of(module, tag)
    }

    #[test]
    fn the_presets_hold_the_designs_values() {
        let mib = 1u64 << 20;
        let open = WasiOptions::open();
        assert_eq!(
            open,
            WasiOptions {
                port: 1021,
                max_module: 256 * mib,
                cache_count: 16,
                cache_bytes: 512 * mib,
                identities: 256,
                program_threads: 256,
                threads: true,
            }
        );
        let closed = WasiOptions::closed();
        assert_eq!(
            closed,
            WasiOptions {
                port: 1021,
                max_module: 64 * mib,
                cache_count: 4,
                cache_bytes: 128 * mib,
                identities: 256,
                program_threads: 16,
                threads: false,
            }
        );
        assert_eq!(WasiOptions::default(), closed);
    }

    #[test]
    fn a_program_runs_and_exits_with_its_status() {
        let rig = rig();
        let server = serve(&rig, &WasiOptions::closed());
        let m = hello_wasm();
        let mut st = start_of(&m, 1);
        st.args = vec!["/w/hello.wasm".into(), "one".into(), "two words".into()];
        let (asked, r) = run(&rig, &st, &m);
        assert_eq!(asked, Some(true));
        assert_eq!(r.exit, Some((3, String::new())));
        assert_eq!(r.stdout, b"/w/hello.wasm\0one\0two words\0");
        assert_eq!(r.requests.len(), 1);
        eventually("the program ends", SEC, || server.stats().running == 0);
        let s = server.stats();
        assert_eq!(
            (s.started, s.failed, s.requests, s.received, s.cached),
            (1, 0, 1, 1, 1)
        );
    }

    #[test]
    fn a_settled_identity_is_sent_once() {
        let rig = rig();
        let server = serve(&rig, &WasiOptions::closed());
        let m = hello_wasm();
        let st = start_of(&m, 1);
        assert_eq!(run(&rig, &st, &m).0, Some(true));
        assert_eq!(server.stats().received, 1);
        let (asked, r) = run(&rig, &st, &m);
        assert_eq!((asked, r.exit.map(|e| e.0)), (Some(false), Some(3)));
        assert_eq!(server.stats().received, 1);

        let mut unsettled = start_of(&m, 2);
        unsettled.unsettled = true;
        assert_eq!(run(&rig, &unsettled, &m).0, Some(true));
        assert_eq!(run(&rig, &unsettled, &m).0, Some(true));
        assert_eq!(server.stats().received, 3);

        // The same bytes under another identity: sent, but not compiled again.
        assert_eq!(run(&rig, &start_of(&m, 3), &m).0, Some(true));
        let s = server.stats();
        assert_eq!((s.received, s.cached), (4, 1));

        // END's identity unlike START's: the next run of that identity is sent again.
        let mut moved = start_of(&m, 4);
        moved.end_identity = Some(identity(m.len() as u64, 99));
        assert_eq!(run(&rig, &moved, &m).0, Some(true));
        moved.end_identity = None;
        assert_eq!(run(&rig, &moved, &m).0, Some(true));
        assert_eq!(run(&rig, &moved, &m).0, Some(false));
    }

    #[test]
    fn an_upload_cut_short_releases_its_identity() {
        let rig = rig();
        let _server = serve(&rig, &WasiOptions::closed());
        let m = padded(&hello_wasm(), 100_000, 7);
        let st = start_of(&m, 5);
        let a = guest(&rig).dial(1021);
        let mut ar = &*a;
        std::io::Write::write_all(&mut ar, &frame(OP_START, &st.payload())).unwrap();
        let (op, p) = read_frame(&mut ar).expect("MODULE");
        assert_eq!((op, p[0]), (OP_MODULE, 1));
        std::io::Write::write_all(&mut ar, &frame(OP_DATA, &m[..m.len() / 2])).unwrap();

        let b = guest(&rig).dial(1021);
        let (tx, rx) = std::sync::mpsc::channel();
        let (mb, stb) = (m.clone(), start_of(&m, 5));
        let t = thread::spawn(move || {
            let k = FakeKwwasi::start(&*b, &stb, &mb);
            let asked = k.module_asked();
            let r = k.serve(echo);
            b.shutdown_write();
            let _ = tx.send((asked, r.exit));
        });
        // B waits for A's claim.
        assert!(rx.recv_timeout(Duration::from_millis(300)).is_err());
        a.reset();
        let (asked, exit) = rx.recv_timeout(SEC).expect("B runs once A is cut short");
        assert_eq!((asked, exit.map(|e| e.0)), (Some(true), Some(3)));
        t.join().unwrap();
    }

    /// A run waiting for another run's upload of its identity ends with its own connection.
    #[test]
    fn a_run_waiting_for_an_upload_ends_when_its_connection_does() {
        let rig = rig();
        let server = serve(&rig, &WasiOptions::closed());
        let m = padded(&hello_wasm(), 100_000, 7);
        let st = start_of(&m, 5);
        let a = guest(&rig).dial(1021);
        let mut ar = &*a;
        std::io::Write::write_all(&mut ar, &frame(OP_START, &st.payload())).unwrap();
        let (op, p) = read_frame(&mut ar).expect("MODULE");
        assert_eq!((op, p[0]), (OP_MODULE, 1));
        std::io::Write::write_all(&mut ar, &frame(OP_DATA, &m[..m.len() / 2])).unwrap();
        let b = guest(&rig).dial(1021);
        let mut br = &*b;
        std::io::Write::write_all(&mut br, &frame(OP_START, &st.payload())).unwrap();
        eventually("both run", SEC, || server.stats().running == 2);
        thread::sleep(Duration::from_millis(100));
        b.reset();
        eventually("the waiter ends", SEC, || server.stats().running == 1);
        a.reset();
        eventually("the upload ends", SEC, || server.stats().running == 0);
    }

    /// Node makes a non-shared env.memory from the import's limits; with no memory at all a
    /// program exits 126 at its start, as Node's.
    #[test]
    fn an_imported_memory_is_made_and_a_module_with_none_is_refused() {
        let rig = rig();
        let _server = serve(&rig, &WasiOptions::closed());
        let wat = |s: &str| wat::parse_str(s).unwrap();
        let exit7 = wat(
            r#"(module (import "env" "memory" (memory 1)) (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32))) (func (export "_start") (call $exit (i32.const 7))))"#,
        );
        assert_eq!(
            refused(&rig, &start_of(&exit7, 1), &exit7),
            (7, String::new())
        );
        // The program's calls use that memory: its data segment is printed from it.
        let print = wat(
            r#"(module (import "wasi_snapshot_preview1" "fd_write" (func $w (param i32 i32 i32 i32) (result i32))) (import "env" "memory" (memory 1 2)) (data (i32.const 16) "hi") (func (export "_start") (i32.store (i32.const 0) (i32.const 16)) (i32.store (i32.const 4) (i32.const 2)) (drop (call $w (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))))"#,
        );
        let (_, r) = run(&rig, &start_of(&print, 2), &print);
        assert_eq!(
            (r.exit, r.stdout),
            (Some((0, String::new())), b"hi".to_vec())
        );
        let none = wat(
            r#"(module (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32))) (func (export "_start") (call $exit (i32.const 0))))"#,
        );
        let text = "kwwasi: /w/prog.wasm: exports no memory";
        assert_eq!(
            refused(&rig, &start_of(&none, 3), &none),
            (126, text.into())
        );
    }

    /// The EXIT a START gets for `module` under `st`.
    fn refused(rig: &ApiRig, st: &WasiStart, module: &[u8]) -> (u32, String) {
        run(rig, st, module).1.exit.expect("an EXIT")
    }

    #[test]
    fn refusals_exit_126_with_nodes_texts() {
        let rig = rig();
        let opts = WasiOptions {
            max_module: 4000,
            ..WasiOptions::closed()
        };
        let server = serve(&rig, &opts);
        let name = "/w/prog.wasm";
        let text = |t: &str| (126, format!("kwwasi: {name}: {t}"));
        let wat = |s: &str| wat::parse_str(s).unwrap();
        let mut tag = 0;
        let mut go = |m: &[u8]| {
            tag += 1;
            refused(&rig, &start_of(m, tag), m)
        };

        // The protocol version.
        let m = hello_wasm();
        let st = start_of(&m, 100);
        let mut payload = st.payload();
        payload[..4].copy_from_slice(&2u32.to_le_bytes());
        let end = guest(&rig).dial(1021);
        let mut e = &*end;
        std::io::Write::write_all(&mut e, &frame(OP_START, &payload)).unwrap();
        let (op, p) = read_frame(&mut e).expect("EXIT");
        assert_eq!(op, OP_EXIT);
        assert_eq!(&p[..4], &126u32.to_le_bytes());
        assert_eq!(
            String::from_utf8_lossy(&p[4..]),
            "kwwasi: protocol version 2, the host speaks 3"
        );
        end.shutdown_write();

        // A size over the limit.
        let big = padded(&hello_wasm(), 5000, 0);
        assert_eq!(
            go(&big),
            text(&format!(
                "{} bytes, larger than the host takes (4000)",
                big.len()
            ))
        );
        // Not a module.
        let (code, msg) = go(b"\0asm\x01\0\0\0xx");
        assert_eq!(code, 126);
        assert!(
            msg.starts_with(&format!("kwwasi: {name}: not a valid WebAssembly module: ")),
            "{msg}"
        );
        let imp = wat(
            r#"(module (import "env" "foo" (func)) (memory (export "memory") 1) (func (export "_start")))"#,
        );
        assert_eq!(
            go(&imp),
            text(
                "imports env.foo; only wasi_snapshot_preview1, wasi_unstable, and for wasi-threads wasi.thread-spawn and env.memory, are provided"
            )
        );
        let no_start = wat(r#"(module (memory (export "memory") 1))"#);
        assert_eq!(go(&no_start), text("no _start export (not a WASI command)"));
        let m64: &[u8] = b"\0asm\x01\0\0\0\x01\x04\x01\x60\0\0\x03\x02\x01\0\x05\x03\x01\x04\x01\x07\x0a\x01\x06_start\0\0\x0a\x04\x01\x02\0\x0b";
        assert_eq!(
            go(m64),
            text("a wasm64 module (64-bit memory); WASI preview 1 is wasm32 only")
        );
        assert_eq!(
            go(&threads_wasm()),
            text("a wasi-threads module cannot run on this host (wasi-threads is off)")
        );
        let shared =
            wat(r#"(module (import "env" "memory" (memory 1 1 shared)) (func (export "_start")))"#);
        assert_eq!(
            go(&shared),
            text("a module with a shared memory cannot run on this host (wasi-threads is off)")
        );
        eventually("the counts", SEC, || server.stats().failed == 8);
        assert_eq!(server.stats().failed, 8);
    }

    #[test]
    fn a_trap_exits_134_in_v8_words() {
        let rig = rig();
        let server = serve(&rig, &WasiOptions::closed());
        let m = trap_wasm();
        let mut st = start_of(&m, 1);
        st.args = vec!["/w/trap.wasm".into()];
        let (_, r) = run(&rig, &st, &m);
        assert_eq!(
            r.exit,
            Some((134, "kwwasi: /w/trap.wasm: wasm trap: unreachable".into()))
        );
        eventually("failed", SEC, || server.stats().failed == 1);
    }

    #[test]
    fn bad_first_frames_reset_and_log() {
        let rig = rig();
        let _server = serve(&rig, &WasiOptions::closed());
        for (head, line) in [
            (frame(9, &[0; 4]), "[wasi] bad first frame (op 9, 4 bytes)"),
            (
                {
                    let mut h = OP_START.to_le_bytes().to_vec();
                    h.extend_from_slice(&((64u32 << 20) + 1).to_le_bytes());
                    h
                },
                "[wasi] bad first frame (op 1, 67108865 bytes)",
            ),
        ] {
            let end = guest(&rig).dial(1021);
            end.write(&head);
            end.read_to_end(5 * SEC).expect("the connection ends");
            assert_eq!(end.state(), GuestEndState::Reset);
            eventually(line, SEC, || logged(&rig, line));
        }
    }

    #[test]
    fn a_reply_over_its_limit_resets() {
        let rig = rig();
        let _server = serve(&rig, &WasiOptions::closed());
        let m = read_wasm();
        let st = start_of(&m, 1);
        let end = guest(&rig).dial(1021);
        let k = FakeKwwasi::start(&*end, &st, &m);
        let r = k.serve(|op, _| {
            assert_eq!(op, R_READ);
            (0, vec![1; 200])
        });
        assert_eq!(r.requests.len(), 1);
        assert_eq!(r.exit, None);
        end.read_to_end(5 * SEC).expect("the connection ends");
        assert_eq!(end.state(), GuestEndState::Reset);
        let line = "[wasi] /w/prog.wasm: a reply of 204 bytes from kwwasi; connection reset";
        eventually(line, SEC, || logged(&rig, line));
    }

    #[test]
    fn a_closed_connection_ends_a_computing_program_within_1_s_in_release() {
        let rig = rig();
        let server = serve(&rig, &WasiOptions::closed());
        let m = loop_wasm();
        let end = guest(&rig).dial(1021);
        let _k = FakeKwwasi::start(&*end, &start_of(&m, 1), &m);
        // Compiled: from here the kill ends the program itself, which logs.
        eventually("it runs", 5 * SEC, || server.stats().cached == 1);
        thread::sleep(Duration::from_millis(100));
        end.reset();
        // Wider in a debug build, whose full-suite load slows the kill.
        let limit = if cfg!(debug_assertions) { 5 * SEC } else { SEC };
        eventually("it ends", limit, || server.stats().running == 0);
        let line = "[wasi] /w/prog.wasm: kwwasi went away; worker terminated";
        eventually(line, SEC, || logged(&rig, line));
    }

    #[test]
    fn programs_past_the_cap_exit_126() {
        let rig = rig();
        let opts = WasiOptions {
            program_threads: 2,
            ..WasiOptions::closed()
        };
        let server = serve(&rig, &opts);
        let m = loop_wasm();
        let ends: Vec<_> = (1..=2)
            .map(|tag| {
                let end = guest(&rig).dial(1021);
                let _k = FakeKwwasi::start(&*end, &start_of(&m, tag), &m);
                end
            })
            .collect();
        eventually("two run", 5 * SEC, || server.stats().running == 2);
        let (_, r) = run(&rig, &start_of(&m, 3), &m);
        assert_eq!(
            r.exit,
            Some((
                126,
                "kwwasi: the host runs its limit of 2 program threads".into()
            ))
        );
        for end in &ends {
            end.reset();
        }
        eventually("they end", SEC, || server.stats().running == 0);
    }

    #[test]
    fn the_cache_keeps_count_and_bytes_least_recent_first_and_the_newest() {
        let rig = rig();
        let opts = WasiOptions {
            cache_count: 2,
            ..WasiOptions::closed()
        };
        let server = serve(&rig, &opts);
        let ms: Vec<Vec<u8>> = (1..=3)
            .map(|i| padded(&hello_wasm(), 10 * i, i as u8))
            .collect();
        for (i, m) in ms.iter().enumerate() {
            assert_eq!(run(&rig, &start_of(m, i as u64 + 1), m).0, Some(true));
        }
        assert_eq!(server.stats().cached, 2);
        // The first was dropped: sent again; the last is still there.
        assert_eq!(run(&rig, &start_of(&ms[0], 1), &ms[0]).0, Some(true));
        assert_eq!(run(&rig, &start_of(&ms[2], 3), &ms[2]).0, Some(false));
        assert_eq!(server.stats().received, 4);
        drop((server, rig));

        // Bytes: one module larger than the limit is kept alone.
        let rig = self::rig();
        let opts = WasiOptions {
            cache_bytes: 10,
            ..WasiOptions::closed()
        };
        let server = serve(&rig, &opts);
        assert_eq!(run(&rig, &start_of(&ms[0], 1), &ms[0]).0, Some(true));
        assert_eq!(server.stats().cached, 1);
        assert_eq!(run(&rig, &start_of(&ms[0], 1), &ms[0]).0, Some(false));
        assert_eq!(run(&rig, &start_of(&ms[1], 2), &ms[1]).0, Some(true));
        assert_eq!(server.stats().cached, 1);
        assert_eq!(run(&rig, &start_of(&ms[1], 2), &ms[1]).0, Some(false));
        assert_eq!(run(&rig, &start_of(&ms[0], 1), &ms[0]).0, Some(true));
    }

    fn cache_of(count: usize) -> (Arc<super::ModuleCache>, wasmtime::Engine) {
        let engine = crate::wasiprog::program_engine(false).unwrap();
        (
            Arc::new(super::ModuleCache::new(count, 1 << 30, 16)),
            engine,
        )
    }

    fn ready(cache: &super::ModuleCache) -> usize {
        let g = cache.0.state();
        let ready = g
            .modules
            .iter()
            .filter(|c| matches!(c.slot, super::Slot::Ready(_)));
        ready.count()
    }

    #[test]
    fn a_compile_that_panics_frees_its_slot() {
        let (cache, engine) = cache_of(4);
        let m = hello_wasm();
        *cache.0.before_compile.lock().unwrap() = Some(Box::new(|| panic!("a compiler panic")));
        let (c, e, b) = (cache.clone(), engine.clone(), m.clone());
        assert!(thread::spawn(move || c.compile(&e, &b)).join().is_err());
        assert_eq!(cache.len(), 0, "no slot is left behind");
        let (tx, rx) = std::sync::mpsc::channel();
        let c = cache.clone();
        thread::spawn(move || tx.send(c.compile(&engine, &m).1.is_ok()));
        assert_eq!(
            rx.recv_timeout(5 * SEC),
            Ok(true),
            "the next compile of the bytes"
        );
    }

    #[test]
    fn the_module_just_compiled_stays_while_older_ones_compile() {
        let (cache, engine) = cache_of(1);
        let (x, y) = (padded(&hello_wasm(), 10, 1), padded(&hello_wasm(), 10, 2));
        let (go, wait) = std::sync::mpsc::channel::<()>();
        *cache.0.before_compile.lock().unwrap() = Some(Box::new(move || {
            let _ = wait.recv();
        }));
        let (c, e) = (cache.clone(), engine.clone());
        let held = thread::spawn(move || c.compile(&e, &x).1.is_ok());
        eventually("x compiles", SEC, || cache.len() == 1);
        assert!(cache.compile(&engine, &y).1.is_ok());
        assert_eq!(ready(&cache), 1, "y is kept");
        go.send(()).unwrap();
        assert!(held.join().unwrap());
        assert_eq!((cache.len(), ready(&cache)), (1, 1), "x, the newest, alone");
    }

    #[test]
    fn identities_are_capped_oldest_first() {
        let rig = rig();
        let opts = WasiOptions {
            identities: 2,
            ..WasiOptions::closed()
        };
        let server = serve(&rig, &opts);
        let m = hello_wasm();
        for tag in 1..=3 {
            assert_eq!(run(&rig, &start_of(&m, tag), &m).0, Some(true));
        }
        // The first identity was forgotten, though the bytes are still cached.
        assert_eq!(run(&rig, &start_of(&m, 1), &m).0, Some(true));
        assert_eq!(run(&rig, &start_of(&m, 3), &m).0, Some(false));
        assert_eq!(server.stats().cached, 1);
    }

    #[test]
    fn random_kwwasi_frames_never_panic() {
        let seed = 0x3a51;
        let mut rng = Rng::new(seed);
        let rig = rig();
        let server = serve(&rig, &WasiOptions::closed());
        let m = hello_wasm();
        for i in 0..500 {
            let end = guest(&rig).dial(1021);
            let mut w = &*end;
            let kind = rng.below(3);
            let mut bytes = Vec::new();
            match kind {
                0 => bytes.extend((0..rng.below(64)).map(|_| rng.next() as u8)),
                1 => {
                    let op = [1u32, 7, rng.next() as u32][rng.below(3) as usize];
                    let body: Vec<u8> = (0..rng.below(80)).map(|_| rng.next() as u8).collect();
                    bytes = frame(op, &body);
                }
                _ => {
                    let mut p = start_of(&m, i).payload();
                    for _ in 0..rng.below(3) {
                        let at = rng.below(p.len() as u64) as usize;
                        p[at] = rng.next() as u8;
                    }
                    p.truncate(p.len() - rng.below(3) as usize);
                    bytes = frame(OP_START, &p);
                }
            }
            std::io::Write::write_all(&mut w, &bytes).unwrap();
            if kind == 2
                && let Some((OP_MODULE, p)) = read_frame(&mut w)
            {
                if p.first() == Some(&1) && rng.below(2) == 0 {
                    let _ = std::io::Write::write_all(&mut w, &frame(OP_DATA, &m));
                    let _ = std::io::Write::write_all(&mut w, &frame(OP_END, &[0; 48]));
                } else {
                    let junk: Vec<u8> = (0..rng.below(300)).map(|_| rng.next() as u8).collect();
                    let _ = std::io::Write::write_all(&mut w, &junk);
                    end.shutdown_write();
                }
                for _ in 0..rng.below(4) {
                    if read_frame(&mut w).is_none() {
                        break;
                    }
                    let body: Vec<u8> = (0..rng.below(100)).map(|_| rng.next() as u8).collect();
                    let _ = std::io::Write::write_all(&mut w, &frame(2, &body));
                }
            }
            end.shutdown_write();
            assert!(
                end.read_to_end(5 * SEC).is_some(),
                "seed {seed:#x}, connection {i} did not end"
            );
        }
        eventually("all end", 5 * SEC, || server.stats().running == 0);
        let lines = rig.lines.lock().unwrap();
        assert!(
            !lines.iter().any(|l| l.contains("panicked")),
            "seed {seed:#x}: {lines:?}"
        );
    }

    // wasi-threads.

    /// The closed preset with threads on.
    fn threads_on() -> WasiOptions {
        WasiOptions {
            threads: true,
            ..WasiOptions::closed()
        }
    }

    fn dial_of(rig: &ApiRig) -> Dial {
        let kw = rig.kw.clone();
        Arc::new(move || kw.lock().unwrap_or_else(PoisonError::into_inner).dial(1021))
    }

    /// A threaded program run to its EXIT on this thread; its threads served as kwwasi does.
    fn run_threaded(rig: &ApiRig, st: &WasiStart, m: &[u8]) -> (WasiRun, KwThreads) {
        let end = guest(rig).dial(1021);
        let k = FakeKwwasi::start(&*end, st, m);
        let kt = KwThreads::new(dial_of(rig), k.token().expect("MODULE brings the token"));
        let r = k.serve(|op, p| kt.answer(op, p));
        end.shutdown_write();
        (r, kt)
    }

    /// The same, served on a thread of its own: the main connection's end, the threads, the run.
    fn start_threaded(
        rig: &ApiRig,
        st: &WasiStart,
        m: &[u8],
    ) -> (Arc<GuestEnd>, KwThreads, JoinHandle<WasiRun>) {
        let end = guest(rig).dial(1021);
        let k = FakeKwwasi::start(OwnedEnd(end.clone()), st, m);
        let kt = KwThreads::new(dial_of(rig), k.token().expect("MODULE brings the token"));
        let kt2 = kt.clone();
        let run = thread::spawn(move || k.serve(|op, p| kt2.answer(op, p)));
        (end, kt, run)
    }

    fn le32(b: &[u8]) -> u32 {
        u32::from_le_bytes([b[0], b[1], b[2], b[3]])
    }

    fn le64(b: &[u8]) -> u64 {
        u64::from_le_bytes(b[..8].try_into().unwrap())
    }

    fn quiet(server: &WasiServer) -> bool {
        let s = server.stats();
        s.running == 0 && s.threads == 0
    }

    /// Spawns three threads (start arguments `a`, `b`, `c`), then computes without end.
    fn spawn3_compute(a: u32, b: u32, c: u32) -> String {
        format!(
            "(drop (call $spawn (i32.const {a}))) (drop (call $spawn (i32.const {b})))
             (drop (call $spawn (i32.const {c}))) (loop $c (br $c))"
        )
    }

    const SUM_START: &str = r#"
        (local.set $i (i32.const 1))
        (loop $s
            (i32.store (i32.add (i32.const 12) (i32.mul (local.get $i) (i32.const 4)))
                (call $spawn (local.get $i)))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br_if $s (i32.le_u (local.get $i) (i32.const 4))))
        (block $b (loop $w
            (local.set $v (i32.atomic.load (i32.const 0)))
            (br_if $b (i32.eq (local.get $v) (i32.const 4)))
            (drop (memory.atomic.wait32 (i32.const 0) (local.get $v) (i64.const -1)))
            (br $w)))
        (i32.store (i32.const 64) (i32.const 4))
        (i32.store (i32.const 68) (i32.const 44))
        (drop (call $write (i32.const 1) (i32.const 64) (i32.const 1) (i32.const 72)))"#;

    const SUM_THREAD: &str = r#"
        (i32.store (i32.add (i32.const 28) (i32.mul (local.get $arg) (i32.const 4))) (local.get $tid))
        (local.set $i (i32.const 1000))
        (loop $l
            (drop (i32.atomic.rmw.add (i32.const 4) (local.get $arg)))
            (local.set $i (i32.sub (local.get $i) (i32.const 1)))
            (br_if $l (local.get $i)))
        (drop (i32.atomic.rmw.add (i32.const 0) (i32.const 1)))
        (drop (memory.atomic.notify (i32.const 0) (i32.const 1)))"#;

    #[test]
    fn threads_run_on_one_shared_memory() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        let m = threaded_wasm("1 1", SUM_START, SUM_THREAD);
        let (r, kt) = run_threaded(&rig, &start_of(&m, 1), &m);
        assert_eq!(r.exit, Some((0, String::new())));
        let out = &r.stdout;
        assert_eq!(out.len(), 44, "{out:?}");
        assert_eq!(
            le32(out),
            10_000,
            "four threads each added 1000 times their argument"
        );
        let spawned: Vec<u32> = out[12..28].chunks(4).map(le32).collect();
        let seen: Vec<u32> = out[28..44].chunks(4).map(le32).collect();
        assert_eq!(spawned, kt.tids());
        assert_eq!(seen, spawned, "each thread got its tid and argument");
        let mut unique = spawned.clone();
        unique.sort();
        unique.dedup();
        assert!(
            spawned.iter().all(|&t| t > 0) && unique.len() == 4,
            "{spawned:?}"
        );
        eventually("all end", SEC, || quiet(&server));
        let runs = kt.join();
        assert_eq!(runs.len(), 4);
        let s = server.stats();
        assert_eq!((s.started, s.failed, s.stuck), (1, 0, 0));
    }

    #[test]
    fn proc_exit_in_a_thread_ends_the_program() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        let m = threaded_wasm(
            "1 1",
            "(drop (call $spawn (i32.const 7))) (call $park (i32.const 8))",
            "(call $exit (local.get $arg))",
        );
        let (r, kt) = run_threaded(&rig, &start_of(&m, 1), &m);
        assert_eq!(r.exit, Some((7, String::new())));
        eventually("the parked main ends too", SEC, || quiet(&server));
        kt.join();
        assert_eq!((server.stats().failed, server.stats().stuck), (0, 0));
    }

    #[test]
    fn a_trap_in_a_thread_ends_the_program_with_its_tid() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        let m = threaded_wasm(
            "1 1",
            "(drop (call $spawn (i32.const 1))) (call $park (i32.const 8))",
            "unreachable",
        );
        let (r, kt) = run_threaded(&rig, &start_of(&m, 1), &m);
        let tid = kt.tids()[0];
        assert_eq!(
            r.exit,
            Some((
                134,
                format!("kwwasi: /w/prog.wasm: wasm trap: unreachable (in thread {tid})")
            ))
        );
        eventually("all end", SEC, || quiet(&server));
        kt.join();
        assert_eq!(server.stats().failed, 1);
    }

    /// A thread's connection ends while the main thread's 1 MiB write waits for kwwasi's
    /// credit under the main lock: the kill resets the main connection first, so it is swept.
    #[test]
    fn a_kill_is_swept_while_the_main_write_waits_for_credit() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        let m = threaded_wasm(
            "17 17",
            "(drop (call $spawn (i32.const 64)))
             (i32.store (i32.const 0x100) (i32.const 0)) (i32.store (i32.const 0x104) (i32.const 0x100000))
             (drop (call $write (i32.const 1) (i32.const 0x100) (i32.const 1) (i32.const 0x108)))",
            "(call $park (local.get $arg))",
        );
        let end = guest(&rig).dial(1021);
        let k = FakeKwwasi::start(OwnedEnd(end.clone()), &start_of(&m, 1), &m);
        let kt = KwThreads::new(dial_of(&rig), k.token().expect("MODULE brings the token"));
        let (op, p) = read_frame(&mut OwnedEnd(end.clone())).expect("SPAWN");
        let (err, data) = kt.answer(op, &p);
        end.hold();
        end.write(&frame(OP_REPLY, &[&err.to_le_bytes()[..], &data].concat()));
        eventually("the thread runs", 5 * SEC, || server.stats().threads == 1);
        thread::sleep(Duration::from_millis(200));
        kt.threads.lock().unwrap()[0].end.reset();
        eventually("the program is swept", SEC, || quiet(&server));
        assert_eq!(kt.join().len(), 1);
    }

    #[test]
    fn a_kill_ends_threads_parked_in_atomic_wait() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        let m = threaded_wasm(
            "1 1",
            &spawn3_compute(64, 128, 192),
            "(call $park (local.get $arg))",
        );
        let (end, kt, main) = start_threaded(&rig, &start_of(&m, 1), &m);
        eventually("three threads run", 5 * SEC, || server.stats().threads == 3);
        thread::sleep(Duration::from_millis(100));
        end.reset();
        eventually("all end within 1 s", SEC, || quiet(&server));
        let line = "[wasi] /w/prog.wasm: kwwasi went away; workers terminated";
        eventually(line, SEC, || logged(&rig, line));
        let s = server.stats();
        assert_eq!((s.threads, s.stuck, s.failed), (0, 0, 0));
        assert_eq!(main.join().unwrap().exit, None);
        assert_eq!(kt.join().len(), 3);
    }

    #[test]
    fn the_process_cpu_clock_counts_every_thread() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        let spin = threaded_wasm(
            "1 1",
            r#"(drop (call $clock (i32.const 2) (i64.const 0) (i32.const 128)))
               (drop (call $spawn (i32.const 1))) (drop (call $spawn (i32.const 2)))
               (block $b (loop $w
                   (local.set $v (i32.atomic.load (i32.const 0)))
                   (br_if $b (i32.eq (local.get $v) (i32.const 2)))
                   (drop (memory.atomic.wait32 (i32.const 0) (local.get $v) (i64.const -1)))
                   (br $w)))
               (drop (call $clock (i32.const 2) (i64.const 0) (i32.const 136)))
               (i32.store (i32.const 64) (i32.const 128)) (i32.store (i32.const 68) (i32.const 16))
               (drop (call $write (i32.const 1) (i32.const 64) (i32.const 1) (i32.const 72)))"#,
            r#"(local.set $i (i32.add (i32.const 256) (i32.mul (local.get $arg) (i32.const 16))))
               (local.set $t (call $now (i32.const 3) (local.get $i)))
               (loop $l (br_if $l (i64.lt_u
                   (i64.sub (call $now (i32.const 3) (local.get $i)) (local.get $t))
                   (i64.const 200000000))))
               (drop (i32.atomic.rmw.add (i32.const 0) (i32.const 1)))
               (drop (memory.atomic.notify (i32.const 0) (i32.const 1)))"#,
        );
        let (r, kt) = run_threaded(&rig, &start_of(&spin, 1), &spin);
        assert_eq!(r.exit, Some((0, String::new())));
        let grew = (le64(&r.stdout[8..]) - le64(&r.stdout)) / 1_000_000;
        eprintln!("process clock: two threads spun 200 ms of CPU each, it grew {grew} ms");
        // Spun on their own CPU clocks, so a loaded machine slows them but adds no CPU time.
        assert!(
            (390..=600).contains(&grew),
            "two threads spun 200 ms of CPU each: {grew} ms"
        );
        eventually("all end", SEC, || quiet(&server));
        kt.join();

        let idle = threaded_wasm(
            "1 1",
            r#"(drop (call $spawn (i32.const 64)))
               (call $sleep (i64.const 50000000))
               (drop (call $clock (i32.const 2) (i64.const 0) (i32.const 128)))
               (call $sleep (i64.const 400000000))
               (drop (call $clock (i32.const 2) (i64.const 0) (i32.const 136)))
               (i32.store (i32.const 64) (i32.const 128)) (i32.store (i32.const 68) (i32.const 16))
               (drop (call $write (i32.const 1) (i32.const 64) (i32.const 1) (i32.const 72)))
               (call $exit (i32.const 0))"#,
            "(call $park (local.get $arg))",
        );
        let (r, kt) = run_threaded(&rig, &start_of(&idle, 2), &idle);
        assert_eq!(r.exit, Some((0, String::new())));
        let grew = (le64(&r.stdout[8..]) - le64(&r.stdout)) / 1_000_000;
        eprintln!("process clock: a parked thread, 400 ms, it grew {grew} ms");
        assert!(grew < 40, "a parked thread in 400 ms: {grew} ms");
        eventually("all end", SEC, || quiet(&server));
        kt.join();
    }

    #[test]
    fn threads_off_still_refuses() {
        let rig = rig();
        let server = serve(&rig, &WasiOptions::closed());
        let m = threaded_wasm("1 1", SUM_START, SUM_THREAD);
        assert_eq!(
            refused(&rig, &start_of(&m, 1), &m),
            (
                126,
                "kwwasi: /w/prog.wasm: a wasi-threads module cannot run on this host (wasi-threads is off)"
                    .into()
            )
        );
        eventually("failed", SEC, || server.stats().failed == 1);
    }

    #[test]
    fn a_kill_wakes_threads_parked_at_the_first_a_middle_and_the_last_word_of_64_mib() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        let start = "(drop (call $spawn (i32.const 0))) (drop (call $spawn (i32.const 33554432)))
                     (drop (call $spawn (i32.const 67108860))) (call $park (i32.const 4))";
        let m = threaded_wasm("1024 1024", start, "(call $park (local.get $arg))");
        let (end, kt, main) = start_threaded(&rig, &start_of(&m, 1), &m);
        eventually("three threads run", 5 * SEC, || server.stats().threads == 3);
        thread::sleep(Duration::from_millis(100));
        // One pass over 64 MiB: about 90 ms optimized, about 1.6 s in the unoptimized test build.
        let limit = if cfg!(debug_assertions) { 4 * SEC } else { SEC };
        let t = Instant::now();
        end.reset();
        eventually("all end", limit, || quiet(&server));
        eprintln!(
            "64 MiB, four parked: all ended {:?} after the kill",
            t.elapsed()
        );
        assert_eq!(server.stats().stuck, 0);
        main.join().unwrap();
        kt.join();
    }

    #[test]
    fn a_kill_does_not_wake_another_programs_parked_thread() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        // A wake of the thread shows as a WRITE on its connection.
        let thread = "(loop $l
            (drop (memory.atomic.wait32 (local.get $arg) (i32.const 0) (i64.const -1)))
            (drop (call $write (i32.const 1) (i32.const 64) (i32.const 0) (i32.const 72)))
            (br $l))";
        let start = "(drop (call $spawn (i32.const 0))) (loop $c (br $c))";
        let m = threaded_wasm("1 1", start, thread);
        let (end_a, kt_a, main_a) = start_threaded(&rig, &start_of(&m, 1), &m);
        let (end_b, kt_b, main_b) = start_threaded(&rig, &start_of(&m, 1), &m);
        eventually("both threads run", 5 * SEC, || server.stats().threads == 2);
        thread::sleep(Duration::from_millis(100));
        end_a.reset();
        eventually("A ends", SEC, || {
            let s = server.stats();
            s.threads == 1 && s.running == 1
        });
        thread::sleep(Duration::from_millis(300));
        assert_eq!(kt_a.requests.load(Ordering::SeqCst), 0);
        assert_eq!(
            kt_b.requests.load(Ordering::SeqCst),
            0,
            "B's thread was woken by A's kill"
        );
        assert_eq!(server.stats().threads, 1);
        end_b.reset();
        eventually("B ends", SEC, || quiet(&server));
        assert_eq!(kt_b.requests.load(Ordering::SeqCst), 0);
        main_a.join().unwrap();
        main_b.join().unwrap();
        kt_a.join();
        kt_b.join();
    }

    #[test]
    fn a_thread_that_waits_again_after_each_wake_is_still_reaped() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        // Eight waits with no loop or call between them: each pass wakes one.
        let chain =
            "(drop (memory.atomic.wait32 (i32.const 64) (i32.const 0) (i64.const -1)))".repeat(8);
        let m = threaded_wasm(
            "1 1",
            "(drop (call $spawn (i32.const 0))) (loop $c (br $c))",
            &chain,
        );
        let (end, kt, main) = start_threaded(&rig, &start_of(&m, 1), &m);
        eventually("the thread runs", 5 * SEC, || server.stats().threads == 1);
        thread::sleep(Duration::from_millis(100));
        end.reset();
        eventually("all end", 2 * SEC, || quiet(&server));
        assert_eq!(server.stats().stuck, 0);
        main.join().unwrap();
        kt.join();
    }

    #[test]
    fn a_kill_sweeps_the_words_a_grown_memory_added() {
        let rig = rig();
        let server = serve(&rig, &threads_on());
        let thread = "(drop (memory.grow (i32.const 1)))
            (call $park (i32.sub (i32.mul (memory.size) (i32.const 65536)) (i32.const 4)))";
        let m = threaded_wasm(
            "1 4",
            "(drop (call $spawn (i32.const 0))) (call $park (i32.const 0))",
            thread,
        );
        let (end, kt, main) = start_threaded(&rig, &start_of(&m, 1), &m);
        eventually("the thread runs", 5 * SEC, || server.stats().threads == 1);
        thread::sleep(Duration::from_millis(100));
        end.reset();
        eventually("all end within 1 s", SEC, || quiet(&server));
        main.join().unwrap();
        kt.join();
    }

    #[test]
    fn a_chain_past_the_budget_is_left_counted_and_logged_once() {
        let rig = rig();
        let opts = WasiOptions {
            program_threads: 2,
            ..threads_on()
        };
        let server = serve(&rig, &opts);
        server.set_reap_budget(Duration::from_millis(100));
        // Four waits of 1 s each: after the budget the thread stays parked for 2 s or more.
        let chain =
            "(drop (memory.atomic.wait32 (i32.const 64) (i32.const 0) (i64.const 1000000000)))"
                .repeat(4);
        let m = threaded_wasm(
            "1024 1024",
            "(drop (call $spawn (i32.const 0))) (loop $c (br $c))",
            &chain,
        );
        let (end, kt, main) = start_threaded(&rig, &start_of(&m, 1), &m);
        eventually("the thread runs", 5 * SEC, || server.stats().threads == 1);
        thread::sleep(Duration::from_millis(100));
        end.reset();
        eventually("left running", SEC, || server.stats().stuck == 1);
        let s = server.stats();
        assert_eq!((s.running, s.threads, s.stuck), (0, 1, 1));
        let line = "[wasi] /w/prog.wasm: 1 thread did not end 100 ms after the kill; left running";
        assert!(logged(&rig, line), "{:?}", rig.lines.lock().unwrap());
        // It still holds one of the two program threads.
        let l = loop_wasm();
        let other = guest(&rig).dial(1021);
        let _k = FakeKwwasi::start(&*other, &start_of(&l, 2), &l);
        eventually("a second program runs", SEC, || server.stats().running == 1);
        assert_eq!(
            run(&rig, &start_of(&hello_wasm(), 3), &hello_wasm()).1.exit,
            Some((
                126,
                "kwwasi: the host runs its limit of 2 program threads".into()
            ))
        );
        other.reset();
        // Its waits time out at last: it ends, and its slot and count go.
        eventually("the chain ends", 5 * SEC, || quiet(&server));
        assert_eq!(server.stats().stuck, 0);
        let n = rig
            .lines
            .lock()
            .unwrap()
            .iter()
            .filter(|l| l.contains("did not end"))
            .count();
        assert_eq!(n, 1);
        main.join().unwrap();
        kt.join();
    }

    #[test]
    fn a_shared_memory_of_its_own_is_refused() {
        let rig = rig();
        let _server = serve(&rig, &threads_on());
        // A wait there could never be swept: the host does not know the memory.
        let m = wat::parse_str(
            r#"(module (memory 1 1 shared) (func (export "_start")
                (drop (memory.atomic.wait32 (i32.const 0) (i32.const 0) (i64.const -1)))))"#,
        )
        .unwrap();
        assert_eq!(
            refused(&rig, &start_of(&m, 1), &m),
            (
                126,
                "kwwasi: /w/prog.wasm: a shared memory of its own; wasi-threads programs import env.memory"
                    .into()
            )
        );
    }

    #[test]
    fn a_thread_of_no_running_program_is_reset() {
        let rig = rig();
        let _server = serve(&rig, &threads_on());
        let end = guest(&rig).dial(1021);
        end.write(&frame(OP_THREAD, &thread_payload(&[9; 16], 5, 0)));
        end.read_to_end(5 * SEC).expect("the connection ends");
        assert_eq!(end.state(), GuestEndState::Reset);
        let line = "[wasi] a thread of no running program; connection reset";
        eventually(line, SEC, || logged(&rig, line));
    }
}
