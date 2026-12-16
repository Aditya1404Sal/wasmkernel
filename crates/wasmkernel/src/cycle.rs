// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A snapshot's cycle on CPU 0: the request, its raise in word 0, and the kernel's consistent
//! point (`wasm_snapshot_point`), where the host checks the devices, seals the disks and copies
//! the memory. A snapshot the machine stops at puts every CPU in discard mode.

use std::panic::{self, AssertUnwindSafe};
use std::sync::Arc;
use std::sync::atomic::Ordering;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::thread;
use std::time::{Duration, Instant, SystemTime};

use serde_json::{Map, Value, json};
use wasmtime::Caller;

use crate::api::CancelToken;
use crate::chanloop::{ChanState, Request as ChanRequest};
use crate::console::{Control, Exit, ended_before_the_point};
use crate::cpu::{self, HostState, panic_text};
use crate::machine::Shared;
use crate::mem::GuestMem;
use crate::snapshot::{
    self, CommitFn, DeviceStates, HOLD_CLOCK_LAG, HoldDecision, MemImage, Snapshot, SnapshotError,
    SnapshotOptions, WASM_IRQ_DROP_CACHES, WASM_IRQ_SNAPSHOT,
};
use crate::stream::{Completer, Waiter, oneshot};
use crate::vsock::NO_ANSWER;

const EBUSY: i32 = 16;
/// The bytes of the blocker's name the point reads, as Node's `cstr(blocker, 64)`.
const BLOCKER_MAX: usize = 64;

/// What a snapshot call waits for.
pub(crate) type Answer = Result<Arc<Snapshot>, SnapshotError>;

/// One `Control::snapshot` call: its options and its answer.
pub(crate) struct Request {
    pub(crate) opts: SnapshotOptions,
    done: Option<Completer<Answer>>,
}

impl Request {
    pub(crate) fn new(opts: SnapshotOptions) -> (Request, Waiter<Answer>) {
        let (done, answer) = oneshot();
        let done = Some(done);
        (Request { opts, done }, answer)
    }

    pub(crate) fn fail(self, e: SnapshotError) {
        self.answer(Err(e));
    }

    fn answer(mut self, answer: Answer) {
        if let Some(done) = self.done.take() {
            done.complete(answer);
        }
    }
}

/// A request ends on CPU 0 (or its thread after the machine): a commit or hold it still holds was
/// never called, and what it captured is the embedder's, so it is dropped on a thread of its own.
impl Drop for Request {
    fn drop(&mut self) {
        let owned = (self.opts.commit.take(), self.opts.hold.take());
        if owned.0.is_some() || owned.1.is_some() {
            let b = thread::Builder::new().name("snapshot-drop".into());
            let _ = hand_over(b, owned, drop);
        }
    }
}

/// Starts `work` on the thread `b` makes and gives it `owned` once that thread runs. If it
/// cannot start, `owned` is leaked: it is never dropped on the calling (CPU) thread.
fn hand_over<T: Send + 'static>(
    b: thread::Builder,
    owned: T,
    work: impl FnOnce(T) + Send + 'static,
) -> std::io::Result<()> {
    let (give, take) = mpsc::channel();
    let spawned = b.spawn(move || {
        if let Ok(owned) = take.recv() {
            work(owned);
        }
    });
    if let Err(e) = spawned {
        std::mem::forget(owned);
        return Err(e);
    }
    // The thread waits for it first, so a refused send means it died: leak that too.
    if let Err(back) = give.send(owned) {
        std::mem::forget(back.0);
    }
    Ok(())
}

/// The cycle CPU 0 raised.
pub(crate) enum Kind {
    User(Request),
    Reset,
}

/// The first wait after a JIT reset's park failed; each failure doubles it up to the max.
pub(crate) const RESET_BACKOFF_FIRST: Duration = Duration::from_secs(1);
pub(crate) const RESET_BACKOFF_MAX: Duration = Duration::from_secs(64);

/// When CPU 0 may raise the next JIT reset after park failures.
#[derive(Default)]
pub(crate) struct Backoff {
    until: Option<Instant>,
    next: Duration,
    /// The wait reached the maximum once.
    at_max: bool,
}

impl Backoff {
    /// No back-off runs at `now`.
    pub(crate) fn allows(&self, now: Instant) -> bool {
        self.until.is_none_or(|until| now >= until)
    }

    /// A reset's park failed at `now`: the wait when it is worth a log line, the first one and
    /// the first at the maximum.
    pub(crate) fn failed(&mut self, now: Instant) -> Option<Duration> {
        let first = self.next.is_zero();
        let wait = self.next.max(RESET_BACKOFF_FIRST);
        self.until = now.checked_add(wait);
        self.next = wait.saturating_mul(2).min(RESET_BACKOFF_MAX);
        let max = wait == RESET_BACKOFF_MAX && !std::mem::replace(&mut self.at_max, true);
        (first || max).then_some(wait)
    }
}

/// CPU 0's part of the cycle.
#[derive(Default)]
pub(crate) struct Cycle {
    raised: Option<Kind>,
    /// The kernel's build: its `linux_banner`, trimmed; "" without that export.
    pub(crate) fingerprint: String,
    pub(crate) backoff: Backoff,
    /// A JIT reset's copy, and when it began: this core ends at its next stop point.
    pub(crate) reset: Option<(MemImage, Instant)>,
}

/// Answers `req`; the snapshot in progress ends first, so its caller may ask for another.
fn finish(h: &HostState, req: Request, answer: Answer) {
    h.shared.control.snapshot_ended();
    req.answer(answer);
}

fn failed(text: String) -> Answer {
    Err(SnapshotError::Failed(text))
}

/// Raises a queued request in word 0 (bit 8, and bit 11 to drop the caches); from
/// `device_irqs`, on CPU 0. A kernel that cannot resume, or a disk without a snapshot
/// identity, refuses it before the guest sees it, as Node's `snapshot()` does.
pub(crate) fn raise(c: &mut Caller<'_, HostState>) {
    if c.data().cycle.raised.is_some() {
        return;
    }
    let Some(req) = c.data().shared.control.take_snapshot_request() else {
        return raise_reset(c);
    };
    let (m, h) = cpu::guest(c);
    if !h.can_resume {
        let text = "snapshot: this kernel cannot resume one (no kw_resume)";
        return finish(h, req, failed(text.into()));
    }
    for (i, state) in h.block.states().into_iter().enumerate() {
        if let Err(why) = state {
            let text = format!("snapshot: disk {}: {why}", snapshot::disk_letter(i));
            return finish(h, req, failed(text));
        }
    }
    let o = &req.opts;
    let drop_caches = o.drop_caches.unwrap_or(o.stop || o.commit.is_some());
    let bits = WASM_IRQ_SNAPSHOT | if drop_caches { WASM_IRQ_DROP_CACHES } else { 0 };
    cpu::set_irqs(&m, h.irqs, bits, 0);
    h.cycle.raised = Some(Kind::User(req));
}

/// `raise` from CPU 0's clock read once a JIT reset is wanted, so a busy CPU 0 takes it at its
/// next slice end. The back-off is looked at first: during one, a read takes no lock.
pub(crate) fn raise_wanted_reset(c: &mut Caller<'_, HostState>) {
    let h = c.data();
    if h.cycle.raised.is_none()
        && h.jit.budget().want_reset()
        && h.cycle.backoff.allows(Instant::now())
    {
        raise(c);
    }
}

/// Raises a wanted JIT reset (bit 8 alone) when no user request waits and no back-off runs.
fn raise_reset(c: &mut Caller<'_, HostState>) {
    #[cfg(test)]
    if c.data().shared.control.take_forced_reset() {
        c.data().jit.budget().force();
    }
    let h = c.data();
    let budget = h.jit.budget();
    if !budget.want_reset() || !budget.resets() || !h.cycle.backoff.allows(Instant::now()) {
        return;
    }
    let (m, h) = cpu::guest(c);
    cpu::set_irqs(&m, h.irqs, WASM_IRQ_SNAPSHOT, 0);
    h.cycle.raised = Some(Kind::Reset);
}

/// The guest channel's part (the channel thread's `SaveState`), or why it cannot be saved now;
/// None when the channel thread did not answer within `CHANNEL_WAIT`.
fn channel_state(h: &HostState) -> Option<Result<ChanState, String>> {
    if !h.vsock.has_channel() {
        return Some(Ok(ChanState::default()));
    }
    h.vsock.ask(ChanRequest::SaveState)
}

/// `wasm_snapshot_point(result, blocker, free_map, free_bits)`, on CPU 0: the end of a cycle.
/// At the consistent point (result 0) the devices must be idle; then the disks are sealed and
/// the used memory copied. A stop puts the machine in discard mode before the answer.
pub(crate) fn snapshot_point(
    mut c: Caller<'_, HostState>,
    result: i32,
    blocker: i64,
    free_map: i64,
    free_bits: i64,
) -> i32 {
    let (m, h) = cpu::guest(&mut c);
    if h.discarding() {
        return -EBUSY;
    }
    let mut req = match h.cycle.raised.take() {
        Some(Kind::User(req)) => req,
        Some(Kind::Reset) => return reset_point(&m, h, result, blocker, free_map, free_bits),
        None => return -EBUSY,
    };
    if result != 0 {
        let text = format!("snapshot: {}", park_failure(&m, result, blocker));
        finish(h, req, failed(text));
        return 0;
    }
    let Some(chan) = channel_state(h) else {
        finish(h, req, failed(NO_ANSWER.into()));
        return -EBUSY;
    };
    let shm = h.shm.state();
    // After the channel's answer: packets it queued while saving are still on the way.
    let vsock = match (h.vsock.blocker(), &chan) {
        (Some(b), _) => Some(b.to_string()),
        (None, Err(why)) => Some(why.clone()),
        (None, Ok(_)) => None,
    };
    let shm_busy = h.shm.busy() || matches!(shm, Some(Err(_)));
    let busy: Vec<String> = [
        h.block.busy().then(|| "block requests".to_string()),
        h.net.rx_pending().then(|| "network frames".to_string()),
        vsock,
        shm_busy.then(|| "shm requests".to_string()),
    ]
    .into_iter()
    .flatten()
    .collect();
    if !busy.is_empty() {
        finish(
            h,
            req,
            Err(SnapshotError::Busy(format!(
                "snapshot: {} in flight",
                busy.join(", ")
            ))),
        );
        return -EBUSY;
    }
    let disks = match h.block.seal() {
        Ok(disks) => disks,
        Err(why) => {
            finish(h, req, failed(format!("snapshot: {why}")));
            return -EBUSY;
        }
    };
    let chan = chan.unwrap_or_default();
    let map = free_pages(&m, free_map as u64, free_bits as u64);
    let (memory, free_bytes) = snapshot::copy_memory(&m, map, free_bits as u64);
    let control = &h.shared.control;
    let snap = Snapshot {
        fingerprint: h.cycle.fingerprint.clone(),
        cpus: h.smp.as_ref().map_or(1, |s| s.cpus()),
        free_bytes,
        monotonic_ms: h.shared.clock.monotonic_ms(),
        console_size: control.size_word(),
        input: control.queued_input(),
        disks,
        devices: device_states(h, chan.mounts, shm),
        ttys: chan.ttys,
        memory,
    };
    if let Some(commit) = req.opts.commit.take() {
        return hold_for_commit(h, req, Arc::new(snap), commit);
    }
    if req.opts.stop {
        stop_here(h);
    }
    finish(h, req, Ok(Arc::new(snap)));
    0
}

/// A park the kernel could not finish: `errno N`, and who did not park when it says.
fn park_failure(m: &GuestMem, result: i32, blocker: i64) -> String {
    let who = c_string(m, blocker as u64, BLOCKER_MAX);
    let mut text = format!("errno {}", -i64::from(result));
    if !who.is_empty() && who != "-" {
        text += &format!(", {who} did not park");
    }
    text
}

/// A JIT reset's point (D3.11): copies the used memory for the next core, then discards until
/// this core ends. No busy check, no seals (the host state stays); a failed park backs off.
fn reset_point(
    m: &GuestMem,
    h: &mut HostState,
    result: i32,
    blocker: i64,
    free_map: i64,
    free_bits: i64,
) -> i32 {
    let now = Instant::now();
    if result != 0 {
        if let Some(wait) = h.cycle.backoff.failed(now) {
            let why = park_failure(m, result, blocker);
            let next = wait.as_secs();
            h.shared.log_line(&format!(
                "[host] jit reset: the park failed ({why}); next try in {next} s"
            ));
        }
        return 0;
    }
    #[cfg(test)]
    {
        let at_point = h.shared.control.reset_probe().at_point.take();
        if let Some(f) = at_point {
            f();
        }
        let busy = h.block.busy();
        h.shared.control.reset_probe().block_busy.push(busy);
    }
    let map = free_pages(m, free_map as u64, free_bits as u64);
    let (image, _) = snapshot::copy_memory(m, map, free_bits as u64);
    h.cycle.reset = Some((image, now));
    h.shared.discard.store(true, Ordering::Relaxed);
    0
}

/// The machine stops at this snapshot: discard mode, then the stop, recorded as the exit.
fn stop_here(h: &mut HostState) {
    h.shared.discard.store(true, Ordering::Relaxed);
    let exit = Exit {
        code: 0,
        reason: "stopped after a snapshot".into(),
    };
    h.shared.control.stop(exit.clone());
    h.end_with(exit);
}

/// How often CPU 0 looks for a stop request while it waits for a commit or a hold.
const HOLD_TICK: Duration = Duration::from_millis(10);

/// What the `snapshot-commit` thread tells CPU 0.
enum Told {
    Committed(Result<(), String>),
    Held(Result<HoldDecision, String>),
}

/// How a wait at the point ended.
enum Waited {
    Told(Told),
    TimedOut,
    Stopped,
    /// The thread ended without a word.
    Gone,
}

/// How a held snapshot ends (D3.10).
enum Held {
    /// Given up before it was stored: why, and whether the commit timed out.
    NotCommitted(String, bool),
    Continue,
    Stop,
}

/// `snapshot({ commit })` at the point: CPU 0 waits here while the `snapshot-commit` thread runs
/// the commit and then the hold; the kernel stops here or runs on, with answer 0 either way.
fn hold_for_commit(
    h: &mut HostState,
    mut req: Request,
    snap: Arc<Snapshot>,
    commit: CommitFn,
) -> i32 {
    let control = h.shared.control.clone();
    control.set_held(true);
    let (wall, mono) = (SystemTime::now(), Instant::now());
    let held = commit_and_hold(&h.shared, &mut req.opts, &snap, commit);
    control.set_held(false);
    let answer = match held {
        Held::Continue => {
            leave_hold(&h.shared, wall, mono);
            Ok(snap)
        }
        Held::Stop => {
            stop_here(h);
            Ok(snap)
        }
        Held::NotCommitted(why, timed_out) => {
            let now = match control.stop_requested() {
                Some(stop) => {
                    h.shared.discard.store(true, Ordering::Relaxed);
                    let ended = format!("the kernel has ended ({})", stop.reason);
                    h.end_with(stop);
                    ended
                }
                None => {
                    leave_hold(&h.shared, wall, mono);
                    "the kernel runs on".into()
                }
            };
            Err(SnapshotError::NotCommitted {
                message: format!("snapshot: not committed ({why}); {now}"),
                timed_out,
            })
        }
    };
    finish(h, req, answer);
    0
}

/// Runs the commit, then the hold, on the `snapshot-commit` thread, and waits for their words:
/// the commit within `commit_timeout` of awake time, both until a stop request.
fn commit_and_hold(
    shared: &Shared,
    opts: &mut SnapshotOptions,
    snap: &Arc<Snapshot>,
    commit: CommitFn,
) -> Held {
    let control = &shared.control;
    let (tx, rx) = mpsc::channel();
    let (go, hold_now) = mpsc::channel::<()>();
    let (commit_token, hold_token) = (CancelToken::new(), CancelToken::new());
    let hold = opts.hold.take();
    let holds = hold.is_some();
    let (s, c, t) = (snap.clone(), commit_token.clone(), hold_token.clone());
    let b = thread::Builder::new().name("snapshot-commit".into());
    let spawned = hand_over(b, (commit, hold), move |(commit, hold)| {
        let committed = caught(|| commit(s.clone(), c)).and_then(|r| r);
        let stored = committed.is_ok();
        // The hold runs only when CPU 0 took the commit's answer and asks for it.
        if tx.send(Told::Committed(committed)).is_ok()
            && stored
            && let Some(hold) = hold
            && hold_now.recv().is_ok()
        {
            let _ = tx.send(Told::Held(caught(|| hold(s, t))));
        }
    });
    if let Err(e) = spawned {
        let why = format!("cannot start the commit thread: {e}");
        return Held::NotCommitted(why, false);
    }
    let given_up = |why: String, timed_out: bool| {
        commit_token.cancel();
        Held::NotCommitted(why, timed_out)
    };
    let deadline = Instant::now().checked_add(opts.commit_timeout);
    match wait_at_point(&rx, control, deadline) {
        Waited::Told(Told::Committed(Ok(()))) => {}
        Waited::Told(Told::Committed(Err(why))) => return given_up(why, false),
        Waited::TimedOut => {
            let ms = opts.commit_timeout.as_millis();
            return given_up(format!("the commit did not finish within {ms} ms"), true);
        }
        Waited::Stopped => {
            return given_up("the commit did not finish before the stop".into(), false);
        }
        Waited::Gone | Waited::Told(Told::Held(_)) => {
            return given_up("the commit thread ended without an answer".into(), false);
        }
    }
    if !holds || control.stopping() {
        return Held::Stop;
    }
    let _ = go.send(());
    let decision = match wait_at_point(&rx, control, None) {
        Waited::Told(Told::Held(Ok(d))) => d,
        Waited::Told(Told::Held(Err(why))) => {
            shared.log_line(&format!(
                "[host] snapshot: the hold failed ({why}); stopping at the snapshot"
            ));
            HoldDecision::Stop
        }
        _ => HoldDecision::Stop,
    };
    if decision == HoldDecision::Continue && !control.stopping() {
        return Held::Continue;
    }
    hold_token.cancel();
    Held::Stop
}

/// An embedder's closure; its panic is an Err with the panic's message.
fn caught<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    panic::catch_unwind(AssertUnwindSafe(f)).map_err(|p| panic_text(&*p))
}

/// CPU 0 waits at the point for the thread's word, until `deadline` or a stop request.
fn wait_at_point(rx: &Receiver<Told>, control: &Control, deadline: Option<Instant>) -> Waited {
    loop {
        let tick = deadline.map_or(HOLD_TICK, |d| {
            d.saturating_duration_since(Instant::now()).min(HOLD_TICK)
        });
        match rx.recv_timeout(tick) {
            Ok(told) => return Waited::Told(told),
            Err(RecvTimeoutError::Disconnected) => return Waited::Gone,
            Err(RecvTimeoutError::Timeout) => {}
        }
        if control.stopping() {
            return Waited::Stopped;
        }
        if deadline.is_some_and(|d| Instant::now() >= d) {
            return Waited::TimedOut;
        }
    }
}

/// The kernel runs on from a hold that began at `wall` and `mono`.
fn leave_hold(shared: &Shared, wall: SystemTime, mono: Instant) {
    let wall = SystemTime::now().duration_since(wall).unwrap_or_default();
    catch_up(shared, wall, mono.elapsed());
}

/// Node's `#leaveHold`: the guest's clock moves on by how far the wall clock ran ahead of the
/// monotonic one over the hold, past `HOLD_CLOCK_LAG`.
pub(crate) fn catch_up(shared: &Shared, wall: Duration, mono: Duration) -> Option<Duration> {
    let lag = wall.checked_sub(mono).filter(|lag| *lag > HOLD_CLOCK_LAG)?;
    shared.clock.advance(lag);
    shared.log_line(&format!(
        "[host] snapshot: the host's monotonic clock fell {:.1} s behind its wall clock while the kernel waited; the guest's moves on by that",
        lag.as_secs_f64()
    ));
    Some(lag)
}

/// Node's free map: `ceil(bits / 8)` bytes at `at`, cut at the memory's end; None without bits.
fn free_pages<'a>(m: &'a GuestMem, at: u64, bits: u64) -> Option<&'a [u8]> {
    if bits == 0 {
        return None;
    }
    let len = bits.div_ceil(8).min(m.len().saturating_sub(at));
    m.get(at, len).ok()
}

/// The device states in Node's shape: a key per device the machine has, null before its
/// driver's init.
fn device_states(
    h: &HostState,
    mounts: Option<Value>,
    shm: Option<Result<Value, String>>,
) -> DeviceStates {
    let mut d = Map::new();
    if let Some(mut vsock) = h.vsock.state() {
        if let (Some(mounts), Some(o)) = (mounts, vsock.as_object_mut()) {
            o.insert("mounts".into(), mounts);
        }
        d.insert("vsock".into(), vsock);
    }
    if let Some(Ok(shm)) = shm {
        d.insert("shm".into(), shm);
    }
    if h.net.present() {
        let mac = h
            .net
            .state()
            .map_or(Value::Null, |mac| json!({ "mac": mac }));
        d.insert("network".into(), mac);
    }
    DeviceStates(d)
}

/// The machine ended with `exit`: a raised request fails with Node's text.
pub(crate) fn ended(h: &mut HostState, exit: &Exit) {
    if let Some(Kind::User(req)) = h.cycle.raised.take() {
        let text = ended_before_the_point(&exit.reason);
        finish(h, req, Err(SnapshotError::Ended(text)));
    }
}

/// The C string at `at`: at most `max` bytes, cut at the memory's end; "" outside memory.
pub(crate) fn c_string(m: &GuestMem, at: u64, max: usize) -> String {
    let len = (max as u64).min(m.len().saturating_sub(at));
    let Ok(b) = m.get(at, len) else {
        return String::new();
    };
    let end = b.iter().position(|&x| x == 0).unwrap_or(b.len());
    String::from_utf8_lossy(&b[..end]).into_owned()
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::thread;
    use std::time::{Duration, Instant};

    use sha2::Digest;

    use super::*;
    use crate::api::{Machine, StartError};
    use crate::console::Control;
    use crate::machine::tests::{Sink, kernel_options, lookup, wat};
    use crate::machine::{Boot, DiskArg, Options, run_machine};
    use crate::net::{Net, NetBackendKind};
    use crate::netloop::Probe;
    use crate::netpolicy::Policy;
    use crate::netstack::{DEFAULT_MAC, GATEWAY};
    use crate::nettest;
    use crate::testdir::TempDir;
    use crate::testhttp::{self, Reply, Server};
    use crate::vsock::Vsock;
    use std::sync::mpsc;

    const MIB: u64 = 1 << 20;
    const KW_RESUME: &str = r#"(func (export "kw_resume") unreachable)"#;
    /// Calls the point, prints its answer, then `after`.
    const POINT: &str = "(call $answer (call $snap)) (call $say (i32.const 0x1930) (i32.const 6))";
    /// Prints `drop` when word 0 had bit 11 with bit 8, else `nodrop`.
    const SAY_DROP: &str = r#"
        (if (i32.and (i32.load (i32.const 0x1814)) (i32.const 2048))
          (then (call $say (i32.const 0x1940) (i32.const 5)))
          (else (call $say (i32.const 0x1950) (i32.const 7))))"#;
    const SAY_BIT8: &str = "(call $say (i32.const 0x1960) (i32.const 5))";
    const SAY_BIT8_POINT: &str =
        "(call $say (i32.const 0x1960) (i32.const 5)) (call $answer (call $snap))";
    const SUBMIT: &str =
        r#"(import "unkernel" "wasm_driver_block_submit" (func $submit (param i64) (result i32)))"#;
    /// Writes a `struct kwblk_req` of one segment at 0x2000 and submits it.
    const REQ: &str = r#"
        (func $req (param $op i32) (param $sector i64) (param $bytes i64) (param $buf i64)
          (result i32)
          (i32.store (i32.const 0x2000) (i32.const 0))
          (i32.store (i32.const 0x2004) (local.get $op))
          (i64.store (i32.const 0x2008) (local.get $sector))
          (i64.store (i32.const 0x2010) (local.get $bytes))
          (i32.store (i32.const 0x2018) (i32.const 1))
          (i32.store (i32.const 0x201c) (i32.const 0x5a5a5a5a))
          (i64.store (i32.const 0x2020) (local.get $buf))
          (i64.store (i32.const 0x2028) (local.get $bytes))
          (call $submit (i64.const 0x2000)))"#;
    /// 512 bytes of 0xa5 to sector 2 of disk 0.
    const WRITE_SECTOR_2: &str = r#"
        (memory.fill (i32.const 0x4000) (i32.const 0xa5) (i32.const 512))
        (drop (call $req (i32.const 1) (i64.const 2) (i64.const 512) (i64.const 0x4000)))"#;
    /// A read of chunk 1 of disk 0 that must wait (else exit 11).
    const PENDING_READ: &str = r#"
        (if (i32.ne (call $req (i32.const 0) (i64.const 512) (i64.const 4096) (i64.const 0x3000))
                    (i32.const 1))
          (then (call $exit (i32.const 11))))"#;
    const NET: &str = r#"(import "unkernel" "wasm_driver_net_init" (func $net_init (param i64) (result i64)))
        (import "unkernel" "wasm_driver_net_send" (func $net_send (param i64 i64) (result i64)))"#;
    /// Starts the network (else exit 9), sends the ARP request at 0x2800 and yields until bit 2:
    /// the reply waits in the queue.
    const FRAME_QUEUED: &str = r#"
        (if (i64.ne (call $net_init (i64.const 0x1000)) (i64.const 0))
          (then (call $exit (i32.const 9))))
        (drop (call $net_send (i64.const 0x2800) (i64.const 42)))
        (block $up
          (loop $wait
            (br_if $up (i32.and (i32.load (i32.const 1024)) (i32.const 4)))
            (drop (call $yield))
            (br $wait)))"#;
    const POLL: &str = r#"(import "wasi_snapshot_preview1" "poll_oneoff" (func $poll (param i32 i32 i32 i32) (result i32)))"#;
    /// Idles 30 s at a time until bit 8 is up.
    const IDLE_UNTIL_BIT8: &str = r#"
        (block $up
          (loop $idle
            (br_if $up (i32.and (i32.load (i32.const 1024)) (i32.const 256)))
            (i32.store (i32.const 16) (i32.const 1))
            (i64.store (i32.const 24) (i64.const 30000000000))
            (drop (call $poll (i32.const 0) (i32.const 100) (i32.const 1) (i32.const 200)))
            (br $idle)))"#;

    /// A test kernel: `_start` runs `setup`, then calls `sched_yield` in a loop. When word 0 has
    /// bit 8 it keeps the word at 0x1814, clears bits 8 and 11, and runs `at_bit8`. `$snap`
    /// calls the point with result 0; `$answer` keeps an answer at 0x1810 and prints `point=0`,
    /// `point=-16` or `point=?`; `$say` prints a string. `defs` are more definitions.
    fn kernel(imports: &str, defs: &str, setup: &str, at_bit8: &str) -> Vec<u8> {
        wat(&format!(
            r#"(module
              (import "env" "memory" (memory 1 65536))
              (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
              (import "wasi_snapshot_preview1" "sched_yield" (func $yield (result i32)))
              (import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
              (import "unkernel" "wasm_switch_to" (func $switch (param i64 i64 i32 i32) (result i64)))
              (import "unkernel" "wasm_snapshot_point" (func $point (param i32 i64 i64 i64) (result i32)))
              {imports}
              (table (export "__indirect_function_table") 1 funcref)
              (global (export "wasm_host_irqs") i32 (i32.const 1024))
              (global (export "_end") i32 (i32.const 4096))
              (data (i32.const 0x1900) "point=0\n")
              (data (i32.const 0x1910) "point=-16\n")
              (data (i32.const 0x1920) "point=?\n")
              (data (i32.const 0x1930) "after\n")
              (data (i32.const 0x1940) "drop\n")
              (data (i32.const 0x1950) "nodrop\n")
              (data (i32.const 0x1960) "bit8\n")
              (data (i32.const 0x1970) "kwfoo\00")
              (data (i32.const 0x1978) "-\00")
              (func $say (param $at i32) (param $len i32)
                (i32.store (i32.const 0x1800) (local.get $at))
                (i32.store (i32.const 0x1804) (local.get $len))
                (drop (call $write (i32.const 1) (i32.const 0x1800) (i32.const 1) (i32.const 0x1808))))
              (func $answer (param $r i32)
                (i32.store (i32.const 0x1810) (local.get $r))
                (if (i32.eqz (local.get $r))
                  (then (call $say (i32.const 0x1900) (i32.const 8)) (return)))
                (if (i32.eq (local.get $r) (i32.const -16))
                  (then (call $say (i32.const 0x1910) (i32.const 10)) (return)))
                (call $say (i32.const 0x1920) (i32.const 8)))
              (func $snap (result i32)
                (call $point (i32.const 0) (i64.const 0) (i64.const 0) (i64.const 0)))
              {defs}
              (func (export "ret_from_fork") (param i64 i64) unreachable)
              (func (export "_start")
                {setup}
                (loop $run
                  (drop (call $yield))
                  (if (i32.and (i32.load (i32.const 1024)) (i32.const 256))
                    (then
                      (i32.store (i32.const 0x1814) (i32.load (i32.const 1024)))
                      (i32.store (i32.const 1024)
                        (i32.and (i32.load (i32.const 1024)) (i32.const -2305)))
                      {at_bit8}))
                  (br $run))))"#
        ))
    }

    /// `kernel` with `kw_resume` and nothing but `at_bit8`.
    fn point_kernel(at_bit8: &str) -> Vec<u8> {
        kernel("", KW_RESUME, "", at_bit8)
    }

    struct Running {
        m: Machine,
        out: Sink,
        log: Sink,
        dir: TempDir,
    }

    /// Starts `wasm` with the tests' options, which `tune` changes; its folder is the machine's.
    fn start(wasm: &[u8], tune: impl FnOnce(&mut Options, &TempDir)) -> Running {
        let dir = TempDir::new();
        let mut opts = kernel_options(&dir, wasm);
        tune(&mut opts, &dir);
        let (out, log) = (Sink::default(), Sink::default());
        let l = lookup(&opts);
        let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
        let m = Machine::start_in(opts, l, Control::new(), o, g)
            .unwrap_or_else(|e| panic!("the machine starts: {e:?}"));
        Running { m, out, log, dir }
    }

    impl Running {
        /// Waits up to 10 s for `text` in the console output.
        fn wait_for(&self, text: &str) {
            let t = Instant::now();
            while !self.out.text().contains(text) {
                assert!(
                    t.elapsed() < Duration::from_secs(10),
                    "no {text:?} in {:?}; log {:?}",
                    self.out.text(),
                    self.log.text()
                );
                thread::sleep(Duration::from_millis(10));
            }
        }

        fn end(&self) -> Exit {
            self.m.stop(Exit {
                code: 124,
                reason: "test".into(),
            })
        }
    }

    fn ok(r: Answer) -> Arc<Snapshot> {
        match r {
            Ok(s) => s,
            Err(e) => panic!("the snapshot failed: {e:?}"),
        }
    }

    /// The text of a refusal before or at the point, of any kind.
    fn failed(r: Answer) -> String {
        match r {
            Err(
                SnapshotError::Failed(text)
                | SnapshotError::Busy(text)
                | SnapshotError::Ended(text),
            ) => text,
            Err(e) => panic!("not a refusal: {e:?}"),
            Ok(_) => panic!("the snapshot was taken"),
        }
    }

    fn stop() -> SnapshotOptions {
        SnapshotOptions {
            stop: true,
            ..SnapshotOptions::default()
        }
    }

    fn stopped() -> Exit {
        Exit {
            code: 0,
            reason: "stopped after a snapshot".into(),
        }
    }

    fn ended_text(reason: &str) -> String {
        format!("snapshot: the kernel ended before its consistent point ({reason})")
    }

    #[test]
    fn a_point_without_a_request_answers_ebusy() {
        let r = start(
            &kernel("", KW_RESUME, "(call $answer (call $snap))", ""),
            |_, _| {},
        );
        r.wait_for("point=-16\n");
        r.end();
    }

    #[test]
    fn a_park_failure_gives_nodes_text() {
        let cases = [
            (0x1970, "snapshot: errno 16, kwfoo did not park"),
            (0x1978, "snapshot: errno 16"),
            (0x1990, "snapshot: errno 16"),
        ];
        for (blocker, want) in cases {
            let at = format!(
                "(call $answer (call $point (i32.const -16) (i64.const {blocker}) (i64.const 0) (i64.const 0)))"
            );
            let r = start(&point_kernel(&at), |_, _| {});
            assert_eq!(failed(r.m.snapshot(SnapshotOptions::default())), want);
            r.wait_for("point=0\n");
            assert_eq!(r.end().code, 124, "it runs on");
        }
    }

    #[test]
    fn a_snapshot_runs_on() {
        let r = start(&point_kernel(POINT), |_, _| {});
        let snap = ok(r.m.snapshot(SnapshotOptions::default()));
        r.wait_for("point=0\nafter\n");
        assert_eq!(snap.memory_bytes(), 64 * MIB);
        assert_eq!(snap.fingerprint(), "");
        assert_eq!(snap.cpus(), 1);
        // The strings of the kernel's data are in chunk 0, which the copy keeps.
        assert!(snap.memory.chunks.contains(&0));
        let back = Snapshot::decode(&snap.encode()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(back.memory, snap.memory);
        assert_eq!(r.end().code, 124, "it runs on");
    }

    #[test]
    fn save_state_answers_within_two_seconds_or_the_point_fails() {
        let dir = TempDir::new();
        let opts = Options {
            vsock: Some(Vsock::closed()),
            ..kernel_options(&dir, &point_kernel(POINT))
        };
        let (l, ctl, out) = (lookup(&opts), Control::new(), Sink::default());
        let (tx, rx) = mpsc::channel();
        let (c, o) = (ctl.clone(), Box::new(out.clone()));
        let cpu = thread::spawn(move || {
            let on_boot = move |b: Result<Boot, StartError>| {
                let _ = tx.send(b.ok().and_then(|b| b.chan));
            };
            run_machine(opts, &l, c, o, Box::new(Sink::default()), on_boot, |_| {})
        });
        let api = rx.recv().unwrap().expect("the machine has its channel");
        // The loop's thread is held 3 s: SaveState waits in its queue.
        assert!(api.send(ChanRequest::Stall(Duration::from_secs(3))));
        let t = Instant::now();
        let text = failed(ctl.snapshot(SnapshotOptions::default()));
        let waited = t.elapsed();
        assert_eq!(text, "snapshot: the guest channel did not answer");
        let bound = Duration::from_secs(2)..Duration::from_millis(2_900);
        assert!(bound.contains(&waited), "{waited:?}");
        // The point answered -EBUSY and the kernel runs on; once the loop answers, it saves.
        while !out.text().contains("point=-16\nafter\n") {
            assert!(t.elapsed() < Duration::from_secs(10), "{:?}", out.text());
            thread::sleep(Duration::from_millis(10));
        }
        thread::sleep(Duration::from_millis(1_200));
        ok(ctl.snapshot(SnapshotOptions::default()));
        ctl.stop(Exit {
            code: 124,
            reason: "test".into(),
        });
        assert_eq!(cpu.join().unwrap().code, 124);
    }

    #[test]
    fn a_request_ends_the_idle_wait() {
        let k = kernel(POLL, KW_RESUME, IDLE_UNTIL_BIT8, POINT);
        let r = start(&k, |_, _| {});
        let t = Instant::now();
        ok(r.m.snapshot(SnapshotOptions::default()));
        assert!(t.elapsed() < Duration::from_secs(10), "{:?}", t.elapsed());
        r.end();
    }

    #[test]
    fn a_stop_snapshot_ends_with_exit_0() {
        let r = start(&point_kernel(POINT), |_, _| {});
        ok(r.m.snapshot(stop()));
        assert_eq!(r.m.wait(), stopped());
        assert!(!r.out.text().contains("point="), "{:?}", r.out.text());
    }

    #[test]
    fn nothing_after_the_copy_reaches_the_console_or_a_disk() {
        let k = kernel(
            SUBMIT,
            &format!("{KW_RESUME} {REQ}"),
            "",
            &format!("{POINT} {WRITE_SECTOR_2}"),
        );
        let disk = |o: &mut Options, dir: &TempDir| {
            let img = dir.0.join("d.img");
            fs::write(&img, vec![0; 64 << 10]).unwrap();
            o.disks = vec![DiskArg {
                path: img.to_string_lossy().into_owned(),
                read_only: false,
            }];
        };
        // Run on: the kernel's output and its write come through.
        let r = start(&k, disk);
        ok(r.m.snapshot(SnapshotOptions::default()));
        r.wait_for("point=0\nafter\n");
        r.end();
        let img = fs::read(r.dir.0.join("d.img")).unwrap();
        assert_eq!(img[1024..1536], [0xa5; 512]);

        // Stop: neither does.
        let r = start(&k, disk);
        let img = r.dir.0.join("d.img");
        let before = sha2::Sha256::digest(fs::read(&img).unwrap());
        ok(r.m.snapshot(stop()));
        assert_eq!(r.m.wait(), stopped());
        let out = r.out.text();
        assert!(!out.contains("after") && !out.contains("point="), "{out:?}");
        assert_eq!(sha2::Sha256::digest(fs::read(&img).unwrap()), before);
    }

    fn null_net(probe: &Probe) -> Net {
        Net {
            backend: NetBackendKind::Null(probe.clone()),
            policy: Policy::open(),
            mtu: None,
            mac: DEFAULT_MAC,
            routes: Vec::new(),
            name_policy: None,
        }
    }

    /// A snapshot's error and the console output with a read waiting, a frame waiting, or both.
    fn busy(read: bool, frame: bool) -> (Option<SnapshotError>, String) {
        let arp: String = nettest::arp_request(GATEWAY)
            .iter()
            .map(|b| format!("\\{b:02x}"))
            .collect();
        let mut imports = String::from(SUBMIT);
        let mut setup = String::new();
        if frame {
            imports += NET;
            setup += FRAME_QUEUED;
        }
        if read {
            setup += PENDING_READ;
        }
        let defs = format!(r#"{KW_RESUME} {REQ} (data (i32.const 0x2800) "{arp}")"#);
        let k = kernel(&imports, &defs, &setup, "(call $answer (call $snap))");
        // Chunk 1 is held until the end.
        let s = Server::new(testhttp::img(512 << 10), &[(1, Reply::Hold)]);
        let probe = Probe::default();
        let r = start(&k, |o, _| {
            if read {
                o.disks = vec![DiskArg {
                    path: s.url(),
                    read_only: true,
                }];
            }
            if frame {
                o.net = Some(null_net(&probe));
            }
        });
        let text = r.m.snapshot(SnapshotOptions::default()).err();
        r.wait_for("point=-16\n");
        assert_eq!(r.end().code, 124, "it runs on");
        s.release();
        (text, r.out.text())
    }

    #[test]
    fn busy_devices_refuse_with_nodes_text() {
        let busy_with = |t: &str| Some(SnapshotError::Busy(t.into()));
        let (e, _) = busy(true, false);
        assert_eq!(e, busy_with("snapshot: block requests in flight"));
        let (e, _) = busy(false, true);
        assert_eq!(e, busy_with("snapshot: network frames in flight"));
        let (e, _) = busy(true, true);
        assert_eq!(
            e,
            busy_with("snapshot: block requests, network frames in flight")
        );
    }

    #[test]
    fn a_second_request_is_refused() {
        // The kernel takes bit 8 and never reaches its point.
        let r = start(&point_kernel(SAY_BIT8), |_, _| {});
        let m = r.m.clone();
        let first = thread::spawn(move || failed(m.snapshot(SnapshotOptions::default())));
        r.wait_for("bit8\n");
        assert_eq!(
            failed(r.m.snapshot(SnapshotOptions::default())),
            "snapshot: one is in progress"
        );
        let exit = r.end();
        assert_eq!(first.join().unwrap(), ended_text(&exit.reason));
    }

    #[test]
    fn a_request_before_the_start_is_refused() {
        let not_running = "snapshot: the kernel is not running";
        let ctl = Control::new();
        assert_eq!(
            failed(ctl.snapshot(SnapshotOptions::default())),
            not_running
        );
        // And once the machine has ended.
        let r = start(&point_kernel(POINT), |_, _| {});
        r.end();
        assert_eq!(
            failed(r.m.snapshot(SnapshotOptions::default())),
            not_running
        );
    }

    #[test]
    fn the_kernel_ending_before_the_point_fails_the_request() {
        let r = start(&point_kernel("(call $exit (i32.const 3))"), |_, _| {});
        let e = r.m.snapshot(SnapshotOptions::default()).err();
        let exit = r.m.wait();
        assert_eq!((exit.code, exit.reason.as_str()), (3, "halt"));
        assert_eq!(e, Some(SnapshotError::Ended(ended_text(&exit.reason))));
    }

    /// Records the name of the thread that drops it.
    struct DroppedOn(Arc<std::sync::Mutex<Vec<String>>>);

    impl Drop for DroppedOn {
        fn drop(&mut self) {
            let name = thread::current().name().unwrap_or("").to_string();
            self.0.lock().unwrap().push(name);
        }
    }

    /// A commit and a hold that are never called, each holding a `DroppedOn` on `seen`.
    fn never_called(seen: &Arc<std::sync::Mutex<Vec<String>>>) -> SnapshotOptions {
        let (c, h) = (DroppedOn(seen.clone()), DroppedOn(seen.clone()));
        SnapshotOptions {
            commit: Some(Box::new(move |_, _| {
                let _c = &c;
                Err("never called".into())
            })),
            hold: Some(Box::new(move |_, _| {
                let _h = &h;
                HoldDecision::Stop
            })),
            ..SnapshotOptions::default()
        }
    }

    /// Refuses `never_called`'s request on `k` with `want`; the threads that dropped its two
    /// closures (within 5 s).
    fn refused_closures_dropped_on(
        k: &[u8],
        tune: impl FnOnce(&mut Options, &TempDir),
        want: &str,
    ) -> Vec<String> {
        let r = start(k, tune);
        let seen = Arc::default();
        let text = failed(r.m.snapshot(never_called(&seen)));
        assert!(text.starts_with(want), "{text:?}");
        let t = Instant::now();
        while seen.lock().unwrap().len() < 2 && t.elapsed() < Duration::from_secs(5) {
            thread::sleep(Duration::from_millis(10));
        }
        r.end();
        seen.lock().unwrap().clone()
    }

    #[test]
    fn a_refused_requests_closures_are_not_dropped_on_a_cpu_thread() {
        let in_flight = || {
            let defs = format!("{KW_RESUME} {REQ}");
            let k = kernel(SUBMIT, &defs, PENDING_READ, "(call $answer (call $snap))");
            let s = Server::new(testhttp::img(512 << 10), &[(1, Reply::Hold)]);
            let disk = |o: &mut Options, _: &TempDir| {
                o.disks = vec![DiskArg {
                    path: s.url(),
                    read_only: true,
                }]
            };
            let names = refused_closures_dropped_on(&k, disk, "snapshot: block requests in flight");
            s.release();
            names
        };
        let park = "(call $answer (call $point (i32.const -16) (i64.const 0x1970) (i64.const 0) (i64.const 0)))";
        // Spins about a second without an import, so CPU 0 never takes the request, then exits.
        let spin = r#"(func $spin (local $n i32)
              (local.set $n (i32.const 1000000000))
              (loop $l
                (local.set $n (i32.sub (local.get $n) (i32.const 1)))
                (br_if $l (local.get $n))))"#;
        let cases = [
            ("in flight", in_flight()),
            (
                "a park failure",
                refused_closures_dropped_on(&point_kernel(park), |_, _| {}, "snapshot: errno 16"),
            ),
            (
                "no kw_resume",
                refused_closures_dropped_on(
                    &kernel("", "", "", SAY_BIT8_POINT),
                    |_, _| {},
                    "snapshot: this kernel cannot resume one",
                ),
            ),
            (
                "the kernel ends at the raise",
                refused_closures_dropped_on(
                    &point_kernel("(call $exit (i32.const 3))"),
                    |_, _| {},
                    "snapshot: the kernel ended before its consistent point",
                ),
            ),
            (
                "the kernel ends before taking it",
                refused_closures_dropped_on(
                    &kernel(
                        "",
                        &format!("{KW_RESUME} {spin}"),
                        "(call $spin) (call $exit (i32.const 3))",
                        "",
                    ),
                    |_, _| {},
                    "snapshot: the kernel ended before its consistent point",
                ),
            ),
        ];
        let on_a_cpu =
            |names: &[String]| names.len() != 2 || names.iter().any(|n| n.starts_with("cpu"));
        let bad: Vec<_> = cases.iter().filter(|(_, n)| on_a_cpu(n)).collect();
        assert!(
            bad.is_empty(),
            "dropped on a CPU thread or not at all: {bad:?}"
        );
        for (what, names) in cases {
            assert_eq!(names, ["snapshot-drop", "snapshot-drop"], "{what}");
        }
    }

    #[test]
    fn what_a_thread_that_cannot_start_would_get_is_leaked_not_dropped_here() {
        let seen = Arc::default();
        // A stack this size cannot be mapped: the spawn fails.
        let b = thread::Builder::new().stack_size(usize::MAX / 2);
        let ran = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let r = ran.clone();
        let work = move |_: DroppedOn| r.store(true, Ordering::Relaxed);
        assert!(hand_over(b, DroppedOn(Arc::clone(&seen)), work).is_err());
        thread::sleep(Duration::from_millis(100));
        assert!(!ran.load(Ordering::Relaxed));
        assert_eq!(*seen.lock().unwrap(), Vec::<String>::new(), "leaked");
        // A thread that starts gets it.
        let b = thread::Builder::new().name("taker".into());
        hand_over(b, DroppedOn(Arc::clone(&seen)), drop).unwrap();
        let t = Instant::now();
        while seen.lock().unwrap().is_empty() && t.elapsed() < Duration::from_secs(5) {
            thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(*seen.lock().unwrap(), ["taker"]);
    }

    #[test]
    fn drop_caches_follows_stop_by_default() {
        let k = point_kernel(&format!("{SAY_DROP} {POINT}"));
        let said = |r: &Running| -> Vec<String> {
            let out = r.out.text();
            let lines = out.lines().filter(|l| *l == "drop" || *l == "nodrop");
            lines.map(String::from).collect()
        };
        let r = start(&k, |_, _| {});
        ok(r.m.snapshot(SnapshotOptions::default()));
        ok(r.m.snapshot(SnapshotOptions {
            drop_caches: Some(true),
            ..SnapshotOptions::default()
        }));
        ok(r.m.snapshot(stop()));
        assert_eq!(r.m.wait(), stopped());
        assert_eq!(said(&r), ["nodrop", "drop", "drop"]);

        let r = start(&k, |_, _| {});
        ok(r.m.snapshot(SnapshotOptions {
            drop_caches: Some(false),
            ..stop()
        }));
        assert_eq!(r.m.wait(), stopped());
        assert_eq!(said(&r), ["nodrop"]);
    }

    #[test]
    fn a_kernel_without_kw_resume_is_refused_before_the_raise() {
        // Were bit 8 raised, the kernel would say so and take the snapshot.
        let r = start(&kernel("", "", "", SAY_BIT8_POINT), |_, _| {});
        assert_eq!(
            failed(r.m.snapshot(SnapshotOptions::default())),
            "snapshot: this kernel cannot resume one (no kw_resume)"
        );
        thread::sleep(Duration::from_millis(200));
        assert_eq!(r.end().code, 124);
        assert!(!r.out.text().contains("bit8"), "{:?}", r.out.text());
    }

    #[test]
    fn a_disk_that_cannot_be_saved_is_refused_before_the_raise() {
        // `--snapshot` keeps the kernel's write in an overlay in memory only.
        let k = kernel(
            SUBMIT,
            &format!("{KW_RESUME} {REQ}"),
            WRITE_SECTOR_2,
            SAY_BIT8_POINT,
        );
        let r = start(&k, |o, dir| {
            let img = dir.0.join("d.img");
            fs::write(&img, vec![0; 64 << 10]).unwrap();
            o.snapshot = true;
            o.disks = vec![DiskArg {
                path: img.to_string_lossy().into_owned(),
                read_only: false,
            }];
        });
        let text = failed(r.m.snapshot(SnapshotOptions::default()));
        let why = "keeps its writes in memory only, and a snapshot does not save them";
        assert!(
            text.starts_with("snapshot: disk wda: ") && text.ends_with(why),
            "{text}"
        );
        thread::sleep(Duration::from_millis(200));
        assert_eq!(r.end().code, 124);
        assert!(!r.out.text().contains("bit8"), "{:?}", r.out.text());
    }

    /// Types `line` every 500 ms until `want` is in `out`, for up to `limit`.
    fn type_until(ctl: &Control, out: &Sink, line: &str, want: &str, limit: Duration) {
        let t = Instant::now();
        while !out.text().contains(want) {
            assert!(t.elapsed() < limit, "no {want:?} after {limit:?}");
            ctl.push_input(line.as_bytes());
            thread::sleep(Duration::from_millis(500));
        }
    }

    #[test]
    fn saves_a_running_machine() {
        let Some(k) = std::env::var_os("UNKERNEL_TEST_KERNEL") else {
            eprintln!("skipped: set UNKERNEL_TEST_KERNEL");
            return;
        };
        let dir = TempDir::new();
        let opts = Options {
            kernel: Some(k.into()),
            cache_dir: Some(dir.cache()),
            vsock: None,
            ..Options::default()
        };
        let (ctl, out, log) = (Control::new(), Sink::default(), Sink::default());
        let l = lookup(&opts);
        let (o, g) = (Box::new(out.clone()), Box::new(log.clone()));
        let m = Machine::start_in(opts, l, ctl.clone(), o, g).expect("the machine starts");
        let limit = Duration::from_secs(180);
        type_until(&ctl, &out, "echo ready-$((6*7))\n", "ready-42", limit);
        let snap = ok(m.snapshot(SnapshotOptions::default()));
        assert!(
            snap.fingerprint().starts_with("Linux version"),
            "{:?}",
            snap.fingerprint()
        );
        assert_eq!(snap.cpus(), 1);
        assert!(snap.free_bytes() > 0);
        assert!(snap.encoded_len() < 64 * MIB, "{}", snap.encoded_len());
        type_until(&ctl, &out, "echo ran-$((1+1))-on\n", "ran-2-on", limit);
        ok(m.snapshot(stop()));
        assert_eq!(m.wait(), stopped(), "{}", log.text());
    }

    #[test]
    fn the_backoff_doubles_to_64_s() {
        let mut b = Backoff::default();
        let mut now = Instant::now();
        assert!(b.allows(now), "no failure yet");
        // A log line at the first failure and when the wait first reaches 64 s.
        let lines = [true, false, false, false, false, false, true, false];
        for (secs, line) in [1, 2, 4, 8, 16, 32, 64, 64].into_iter().zip(lines) {
            let told = b.failed(now);
            let wait = Duration::from_secs(secs);
            assert_eq!(told, line.then_some(wait), "+{secs} s");
            let just_before = now + wait - Duration::from_millis(1);
            assert!(!b.allows(just_before), "+{secs} s: allowed early");
            assert!(b.allows(now + wait), "+{secs} s: not allowed");
            now += wait;
        }
        assert_eq!(
            (RESET_BACKOFF_FIRST, RESET_BACKOFF_MAX),
            (Duration::from_secs(1), Duration::from_secs(64))
        );
    }
}
