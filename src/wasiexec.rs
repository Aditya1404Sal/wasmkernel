// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The WASI server on vsock port 1021: it takes kwwasi's connections, gets each program's module
//! (compiled once per SHA-256 of its bytes) and runs it on a thread of its own.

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
use wasmtime::{Engine, ExternType, Module};

use crate::chanloop::{ChanApi, Request};
use crate::disk::Log;
use crate::stream::{PipeEnd, WakeFn};
use crate::vsockapi::{ConnSink, ListenerId, RawParts, VsockStream};
use crate::wasiprog::{
    Ending, Killed, Link, OP_DATA, OP_END, OP_EXIT, OP_MODULE, OP_REPLY, OP_START, OP_THREAD,
    ProgState, ProgramStart, Reply, WASI_MODULES, WASI_PROTOCOL_VERSION, linker, program_clock,
    program_engine, reply_limit, run_program,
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
    /// Programs running at once, one thread each; past it kwwasi gets EXIT 126.
    pub program_threads: usize,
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
    /// STARTs taken.
    pub started: u64,
    /// Programs running now.
    pub running: u64,
    /// Programs ended by EXIT 126 or 134.
    pub failed: u64,
    /// wasi-threads threads running now.
    pub threads: u64,
    /// Requests made to kwwasi.
    pub requests: u64,
    /// Modules kwwasi sent (it sends none the host has).
    pub received: u64,
    /// Compiled modules kept.
    pub cached: u64,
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
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// What the programs share: their Engine, the module cache, the counts and the clock offset.
pub(crate) struct WasiCore {
    engine: Engine,
    cache: ModuleCache,
    opts: WasiOptions,
    log: Log,
    started: AtomicU64,
    running: AtomicUsize,
    failed: AtomicU64,
    requests: AtomicU64,
    received: AtomicU64,
    clock_best: Mutex<Option<(i128, Instant)>>,
    ticking: AtomicBool,
}

impl WasiCore {
    pub(crate) fn new(opts: &WasiOptions, log: Log) -> wasmtime::Result<Arc<WasiCore>> {
        Ok(Arc::new(WasiCore {
            engine: program_engine()?,
            cache: ModuleCache::new(opts.cache_count, opts.cache_bytes, opts.identities),
            opts: opts.clone(),
            log,
            started: AtomicU64::new(0),
            running: AtomicUsize::new(0),
            failed: AtomicU64::new(0),
            requests: AtomicU64::new(0),
            received: AtomicU64::new(0),
            clock_best: Mutex::new(None),
            ticking: AtomicBool::new(false),
        }))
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
                if core.running.load(Acquire) == 0 {
                    core.ticking.store(false, Release);
                    // A program that began after the check found the flag still set.
                    if core.running.load(Acquire) == 0 || core.ticking.swap(true, AcqRel) {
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
            threads: 0,
            requests: self.requests.load(Relaxed),
            received: self.received.load(Relaxed),
            cached: self.cache.len() as u64,
        }
    }

    /// What the loop does with a connection to the port: a thread of its own up to the cap, an
    /// EXIT 126 past it. It never blocks and never runs a program.
    pub(crate) fn sink(self: &Arc<Self>, api: ChanApi) -> ConnSink {
        let core = self.clone();
        let mut next = 0u64;
        Box::new(move |parts| {
            let cap = core.opts.program_threads;
            if core.running.load(Acquire) >= cap {
                let text = format!("the host runs its limit of {cap} program threads");
                return refuse(parts, &text);
            }
            next += 1;
            core.running.fetch_add(1, AcqRel);
            let guard = RunGuard(core.clone());
            // The thread takes the connection from the slot; a thread that cannot start leaves it.
            let slot = Arc::new(Mutex::new(Some(parts)));
            let (slot2, core2, api2) = (slot.clone(), core.clone(), api.clone());
            let run = move || {
                let _guard = guard;
                let parts = lock(&slot2).take();
                if let Some(parts) = parts {
                    program_thread(parts, api2, core2);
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

/// Lowers the count of running programs when its thread ends.
struct RunGuard(Arc<WasiCore>);

impl Drop for RunGuard {
    fn drop(&mut self) {
        self.0.running.fetch_sub(1, AcqRel);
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
fn program_thread(parts: RawParts, api: ChanApi, core: Arc<WasiCore>) {
    core.ensure_ticker();
    let kill = Arc::new(AtomicBool::new(false));
    let (flag, engine) = (kill.clone(), core.engine.clone());
    let on_closed: WakeFn = Arc::new(move || {
        flag.store(true, Release);
        engine.increment_epoch();
    });
    let stream = VsockStream::from_parts_with(parts, api, Some(on_closed));
    let spare = stream.try_clone();
    let log = core.log.clone();
    let run = catch_unwind(AssertUnwindSafe(|| run_connection(stream, core, kill)));
    if run.is_err() {
        log("[wasi] a program thread panicked; connection reset");
        if let Ok(s) = spare {
            s.reset();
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
        self.core.requests.fetch_add(1, Relaxed);
        self.stream
            .write_all(&frame(op, &parts))
            .map_err(|_| Killed)?;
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
/// the checks, the program, its ending. `kill` is set when the connection ends.
pub(crate) fn run_connection(stream: VsockStream, core: Arc<WasiCore>, kill: Arc<AtomicBool>) {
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
        let line =
            "[wasi] a THREAD connection, and this host runs no wasi-threads; connection reset";
        (core.log)(line);
        return s.reset();
    }
    core.started.fetch_add(1, Relaxed);
    run_start(s, &payload, &core, kill);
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

fn run_start(mut s: VsockStream, payload: &[u8], core: &Arc<WasiCore>, kill: Arc<AtomicBool>) {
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
    let got = (!st.unsettled).then(|| core.cache.acquire(&st.identity));
    let module = match got {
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
                    let text = if text == WASM64 {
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
    if let Err(text) = check_imports(&module, &name, false) {
        return finish(&s, core, 126, &text);
    }
    let clock = program_clock(&mut lock(&core.clock_best), st.real, st.mono, host);
    let Ok(link_stream) = s.try_clone() else {
        return s.reset();
    };
    let link = StreamLink {
        stream: link_stream,
        kill: kill.clone(),
        core: core.clone(),
        name: name.clone(),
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
        Ending::Trap(t) => finish(&s, core, 134, &format!("kwwasi: {name}: wasm trap: {t}")),
        Ending::Refused(t) => refuse(&s, &t),
        Ending::Killed => s.reset(),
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
}

impl CacheShared {
    fn state(&self) -> MutexGuard<'_, CacheState> {
        lock(&self.state)
    }

    fn wait<'a>(&self, g: MutexGuard<'a, CacheState>) -> MutexGuard<'a, CacheState> {
        self.changed.wait(g).unwrap_or_else(PoisonError::into_inner)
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
        }))
    }

    pub(crate) fn len(&self) -> usize {
        self.0.state().modules.len()
    }

    /// The module for `id`, or a claim: the caller sends the bytes and settles it. A run that
    /// finds its identity being sent waits for that run.
    pub(crate) fn acquire(&self, id: &Identity) -> Acquired {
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
                g = sh.wait(g);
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
        let compiled = if own_memory_is_64(bytes) {
            Err(WASM64.to_string())
        } else {
            Module::new(engine, bytes).map_err(|e| e.root_cause().to_string())
        };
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
        // The newest stays even when it alone is over a limit.
        while g.modules.len() > 1 && (g.modules.len() > sh.count || g.bytes > sh.limit) {
            let Some(i) = g
                .modules
                .iter()
                .position(|c| matches!(c.slot, Slot::Ready(_)))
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

/// Whether the module's own memory (its memory section) is 64-bit, read from the section
/// headers: only the sections up to the memory section matter, and only for a module that compiles.
fn own_memory_is_64(b: &[u8]) -> bool {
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
    let scan = |at: &mut usize| -> Option<bool> {
        while *at < b.len() {
            let id = byte(at)?;
            let size = leb(at)?;
            if id > 5 {
                return Some(false);
            }
            if id == 5 {
                return Some(leb(at)? > 0 && byte(at)? & 4 != 0);
            }
            *at = at.checked_add(usize::try_from(size).ok()?)?;
        }
        Some(false)
    };
    scan(&mut at).unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use std::sync::{MutexGuard, PoisonError};
    use std::thread;
    use std::time::{Duration, Instant};

    use super::{WasiOptions, WasiServer};
    use crate::limits::ChannelLimits;
    use crate::ttytest::{ApiRig, FakeKwtty, GuestEndState, Prog};
    use crate::vsocktest::Rng;
    use crate::wasiprog::{OP_DATA, OP_END, OP_EXIT, OP_MODULE, OP_START, R_READ, R_WRITE};
    use crate::wasitest::{
        FakeKwwasi, WasiRun, WasiStart, frame, hello_wasm, identity, loop_wasm, padded, read_frame,
        read_wasm, threads_wasm, trap_wasm,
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
    fn a_closed_connection_ends_a_computing_program_within_1_s() {
        let rig = rig();
        let server = serve(&rig, &WasiOptions::closed());
        let m = loop_wasm();
        let end = guest(&rig).dial(1021);
        let _k = FakeKwwasi::start(&*end, &start_of(&m, 1), &m);
        eventually("it runs", 5 * SEC, || server.stats().running == 1);
        thread::sleep(Duration::from_millis(100));
        end.reset();
        eventually("it ends", SEC, || server.stats().running == 0);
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
}
