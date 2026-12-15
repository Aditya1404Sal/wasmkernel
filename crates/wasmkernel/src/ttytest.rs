// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A kwtty end for tests: frames built by hand (not with `tty.rs`'s encoder), a rig playing
//! kwtty on port 1022 over `Wire`, and a fake kwtty behind a `Machine` on a channel thread.

use std::collections::{HashMap, VecDeque};
use std::io;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::api::Machine;
use crate::chanloop::{self, ChanHandle, ChanLoop, Request};
use crate::commands::CommandSpec;
use crate::console::{Control, Exit, Wake};
use crate::limits::ChannelLimits;
use crate::mounts::MountSpec;
use crate::p9::{
    NOFID, NOTAG, P9_PORT, R_ATTACH, R_GETATTR, R_VERSION, T_ATTACH, T_GETATTR, T_VERSION, VERSION,
};
use crate::p9test::Enc;
use crate::stream::{Completer, PipeRx, PipeTx, Waiter, WakeFn, oneshot, pipe};
use crate::tty::{
    Cmd, Detachable, End, Ends, Exec, FEAT_CONNECT, FEAT_DETACH, FEAT_PIPES, FEAT_USER, Frame,
    FrameParser, Input, Mode, O_ARG, O_ATTACH, O_CRITICAL, O_DETACH, O_PIPES, O_REPLAY, O_TERM,
    OPEN_TIMEOUT, OpenSpec, Opening, Output, Session, SessionError, Sink, Size, T_DATA, T_EOF,
    T_ERROR, T_OPEN, T_SIGNAL, T_STDERR, TTY_PORT,
};
use crate::vsock::VsockShared;
use crate::vsockhost::{
    HEADER, HostStats, MAX_PAYLOAD, OP_CREDIT_REQUEST, OP_CREDIT_UPDATE, OP_REQUEST, OP_RESPONSE,
    OP_RST, OP_RW, OP_SHUTDOWN, SHUT_RCV, SHUT_SEND,
};
use crate::vsocktest::{GuestSock, Pkt, Wire, kept_log};

/// Turns of `step` (and timer firings of `advance`) before a rig calls it a spin.
const STEP_LIMIT: usize = 10_000;

/// A frame: type, flags, little-endian length, payload.
pub(crate) fn frame(kind: u8, flags: u8, payload: &[u8]) -> Vec<u8> {
    let n = payload.len() as u16;
    let mut f = vec![kind, flags, n as u8, (n >> 8) as u8];
    f.extend_from_slice(payload);
    f
}

/// A frame the host sent: type, flags, payload.
pub(crate) type Sent = (u8, u8, Vec<u8>);

/// The input bytes of the DATA `frames`, and each other frame with the input offset it came at.
pub(crate) fn places(frames: &[Frame]) -> (Vec<u8>, Vec<(u64, Sent)>) {
    let mut input = Vec::new();
    let mut others = Vec::new();
    for f in frames {
        if f.kind == T_DATA {
            input.extend_from_slice(&f.payload);
        } else {
            others.push((input.len() as u64, (f.kind, f.flags, f.payload.clone())));
        }
    }
    (input, others)
}

/// OPENED of version 1.
pub(crate) fn opened(features: u32, pid: u32, pts: u32) -> Vec<u8> {
    let mut p = vec![1, 0];
    for v in [features, pid, pts] {
        p.extend_from_slice(&v.to_le_bytes());
    }
    frame(1, 0, &p)
}

pub(crate) fn exit(how: u8, code: u8, core: u8) -> Vec<u8> {
    frame(4, 0, &[how, code, core])
}

/// An OPEN payload: version 1, the size (rows first), then the options.
pub(crate) fn open_payload(size: Size, options: &[(u8, &[u8])]) -> Vec<u8> {
    let mut p = vec![1, 0];
    for v in [size.rows, size.cols, size.xpixel, size.ypixel] {
        p.extend_from_slice(&v.to_le_bytes());
    }
    for (tag, v) in options {
        p.push(*tag);
        p.extend_from_slice(&(v.len() as u16).to_le_bytes());
        p.extend_from_slice(v);
    }
    p
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct OpenSeen {
    pub size: Size,
    pub options: Vec<(u8, Vec<u8>)>,
}

impl OpenSeen {
    /// The value of the first option tagged `tag`.
    pub(crate) fn option(&self, tag: u8) -> Option<&[u8]> {
        let found = self.options.iter().find(|(t, _)| *t == tag);
        found.map(|(_, v)| v.as_slice())
    }
}

/// An OPEN payload read back: None unless it is version 1 and whole.
fn open_seen(p: &[u8]) -> Option<OpenSeen> {
    let u16_at = |i: usize| p.get(i..i + 2).map(|b| u16::from_le_bytes([b[0], b[1]]));
    if u16_at(0)? != 1 {
        return None;
    }
    let size = Size {
        rows: u16_at(2)?,
        cols: u16_at(4)?,
        xpixel: u16_at(6)?,
        ypixel: u16_at(8)?,
    };
    let mut options = Vec::new();
    let mut i = 10;
    while i < p.len() {
        let n = usize::from(u16_at(i + 1)?);
        options.push((p[i], p.get(i + 3..i + 3 + n)?.to_vec()));
        i += 3 + n;
    }
    Some(OpenSeen { size, options })
}

/// A session on `mode` to kwtty, whose OPEN has TERM "xterm", with the default timeout.
pub(crate) fn spec(mode: Mode) -> OpenSpec {
    OpenSpec {
        mode,
        payload: open_payload(Size::default(), &[(O_TERM, b"xterm")]),
        port: TTY_PORT,
        timeout: OPEN_TIMEOUT,
        size: Size::default(),
        detach_id: None,
        exec: None,
    }
}

/// An exec's spec on pipes with the output cap `cap`.
pub(crate) fn exec_spec(cap: usize, run_timeout: Option<Duration>) -> OpenSpec {
    OpenSpec {
        exec: Some(Exec { cap, run_timeout }),
        ..spec(Mode::Pipes)
    }
}

/// The caller's side of a session's ends.
pub(crate) struct Handles {
    pub opened: Waiter<Result<Opening, SessionError>>,
    pub ended: Waiter<Result<End, SessionError>>,
    pub input: PipeTx,
    pub out: PipeRx,
    pub err: PipeRx,
}

/// Ends on pipes of `pipe_cap` bytes each; no exec parts.
pub(crate) fn ends(pipe_cap: usize) -> (Ends, Handles) {
    let (opened, opened_w) = oneshot();
    let (ended, ended_w) = oneshot();
    let (input_tx, input_rx) = pipe(pipe_cap);
    let (out_tx, out_rx) = pipe(pipe_cap);
    let (err_tx, err_rx) = pipe(pipe_cap);
    let ends = Ends {
        opened,
        ended,
        input: Input::Pipe(input_rx),
        out: Sink::Pipe(out_tx),
        err: Sink::Pipe(err_tx),
        collected: None,
    };
    let handles = Handles {
        opened: opened_w,
        ended: ended_w,
        input: input_tx,
        out: out_rx,
        err: err_rx,
    };
    (ends, handles)
}

/// The caller's side of an exec's ends.
pub(crate) struct ExecHandles {
    pub collected: Waiter<Result<Output, SessionError>>,
    pub ended: Waiter<Result<End, SessionError>>,
}

/// One session against a kwtty that the test plays by hand, over `Wire` and one `GuestSock`.
/// The session is pumped only on its events, commands and pipe hooks, as the loop does.
pub(crate) struct Rig {
    pub wire: Wire,
    pub sock: Option<GuestSock>,
    /// Frames the host sent on the current connection, as they arrived.
    pub seen: Vec<Frame>,
    /// The bytes of those packets: after CONNECT's OPEN, the raw stream.
    pub bytes: Vec<u8>,
    /// The op and flags of each packet the host sent on the current connection.
    pub ops: Vec<(u16, u32)>,
    /// When each REQUEST came, and its host port.
    pub requests: Vec<(Instant, u32)>,
    refuse: usize,
    hang: bool,
    parser: FrameParser,
    /// kwtty's bytes that wait for the host's credit.
    to_host: Vec<u8>,
    woken: Arc<AtomicBool>,
}

impl Rig {
    pub(crate) fn new(limits: ChannelLimits) -> Rig {
        let mut wire = Wire::new(limits);
        wire.host.device_ready(3, (HEADER + MAX_PAYLOAD) as u32);
        Rig {
            wire,
            sock: None,
            seen: Vec::new(),
            bytes: Vec::new(),
            ops: Vec::new(),
            requests: Vec::new(),
            refuse: 0,
            hang: false,
            parser: FrameParser::default(),
            to_host: Vec::new(),
            woken: Arc::new(AtomicBool::new(false)),
        }
    }

    /// The next `n` REQUESTs get an RST (kwtty is not up yet).
    pub(crate) fn refuse_next(&mut self, n: usize) {
        self.refuse = n;
    }

    /// REQUESTs get no answer.
    pub(crate) fn hang(&mut self) {
        self.hang = true;
    }

    /// Starts a session whose pipe hooks wake this rig, and steps.
    pub(crate) fn start(&mut self, spec: OpenSpec, ends: Ends) -> Session {
        let w = self.woken.clone();
        let hook: WakeFn = Arc::new(move || w.store(true, SeqCst));
        ends.on_move(&hook);
        let mut s = Session::start(spec, ends, &mut self.wire.host, self.wire.now);
        self.step(&mut s);
        s
    }

    /// A command to the session, then a step.
    pub(crate) fn command(&mut self, s: &mut Session, cmd: Cmd) {
        s.command(cmd, &mut self.wire.host, self.wire.now);
        self.step(s);
    }

    /// Packets both ways, events and pump, until nothing moves.
    pub(crate) fn step(&mut self, s: &mut Session) {
        for _ in 0..STEP_LIMIT {
            let mut moved = self.guest_side();
            let events = self.wire.events();
            moved |= !events.is_empty();
            for e in &events {
                s.on_event(e, &mut self.wire.host, self.wire.now);
            }
            if self.woken.swap(false, SeqCst) {
                moved = true;
                s.pump(&mut self.wire.host, self.wire.now);
            }
            if !moved {
                return;
            }
        }
        panic!("the session and the guest do not settle within {STEP_LIMIT} turns");
    }

    /// The clock moves on by `d`, every timer due on the way fires in order, and the rig steps.
    pub(crate) fn advance(&mut self, s: &mut Session, d: Duration) {
        let end = self.wire.now + d;
        for _ in 0..STEP_LIMIT {
            let next = [self.wire.host.next_deadline(), s.next_deadline()]
                .into_iter()
                .flatten()
                .min();
            match next {
                Some(at) if at <= end => self.tick(s, at.max(self.wire.now)),
                _ => return self.tick(s, end),
            }
        }
        panic!("timers keep firing at {:?}", self.wire.now);
    }

    fn tick(&mut self, s: &mut Session, at: Instant) {
        self.wire.now = at;
        self.wire.host.on_timer(at);
        s.on_timer(&mut self.wire.host, at);
        self.step(s);
    }

    /// kwtty's bytes, as RW packets within the host's credit; the rest waits for credit.
    pub(crate) fn guest_sends(&mut self, s: &mut Session, bytes: &[u8]) {
        self.to_host.extend_from_slice(bytes);
        self.step(s);
    }

    /// kwtty's bytes still waiting for the host's credit.
    pub(crate) fn unsent(&self) -> usize {
        self.to_host.len()
    }

    /// kwtty takes `n` of the host's bytes; the host hears of the credit with the next step.
    pub(crate) fn guest_reads(&mut self, n: usize) {
        let Some(g) = &mut self.sock else {
            return;
        };
        if !g.app_read(n).is_empty() && g.established {
            let p = g.pkt(OP_CREDIT_UPDATE, 0, &[]);
            self.wire.host.input(&p, self.wire.now);
        }
    }

    /// A packet of `op` from kwtty's socket (SHUTDOWN with `flags`, RST, ...), then a step.
    pub(crate) fn guest_op(&mut self, s: &mut Session, op: u16, flags: u32) {
        if let Some(g) = &mut self.sock {
            let p = g.pkt(op, flags, &[]);
            if op == OP_RST {
                g.established = false;
                self.to_host.clear();
            }
            self.wire.host.input(&p, self.wire.now);
        }
        self.step(s);
    }

    /// The OPEN the host sent: the first frame of the connection.
    pub(crate) fn open_seen(&self) -> Option<OpenSeen> {
        open_seen(&self.seen.first().filter(|f| f.kind == T_OPEN)?.payload)
    }

    /// The host's packets to kwtty and kwtty's answers, until neither side has more; true if any.
    fn guest_side(&mut self) -> bool {
        let mut moved = false;
        loop {
            let mut answers = Vec::new();
            for p in self.wire.sent() {
                moved = true;
                self.on_host_packet(&p, &mut answers);
            }
            self.send_queued(&mut answers);
            if answers.is_empty() {
                return moved;
            }
            moved = true;
            for a in answers {
                self.wire.host.input(&a, self.wire.now);
            }
        }
    }

    /// One packet of the host, as kwtty's Linux socket takes it.
    fn on_host_packet(&mut self, p: &Pkt, answers: &mut Vec<Vec<u8>>) {
        if p.h.op == OP_REQUEST {
            self.requests.push((self.wire.now, p.h.src_port));
            if p.h.dst_port != TTY_PORT || self.refuse > 0 {
                self.refuse = self.refuse.saturating_sub(1);
                let no = GuestSock::new(p.h.dst_port, p.h.src_port);
                answers.push(no.pkt(OP_RST, 0, &[]));
                return;
            }
            let mut g = GuestSock::new(TTY_PORT, p.h.src_port);
            g.take(p);
            if !self.hang {
                answers.push(g.pkt(OP_RESPONSE, 0, &[]));
                g.established = true;
            }
            self.sock = Some(g);
            self.seen.clear();
            self.bytes.clear();
            self.ops = vec![(p.h.op, p.h.flags)];
            self.parser = FrameParser::default();
            self.to_host.clear();
            return;
        }
        let Some(g) = &mut self.sock else {
            return;
        };
        if (p.h.dst_port, p.h.src_port) != (g.local, g.peer) {
            return;
        }
        g.take(p);
        self.ops.push((p.h.op, p.h.flags));
        match p.h.op {
            OP_RW => {
                self.bytes.extend_from_slice(&p.data);
                self.parser.push(&p.data);
                self.seen.extend(std::iter::from_fn(|| self.parser.next()));
            }
            OP_CREDIT_REQUEST => answers.push(g.pkt(OP_CREDIT_UPDATE, 0, &[])),
            // Linux answers a peer that shut both ways with RST; kwtty closes on the hangup.
            OP_SHUTDOWN if g.peer_shut == SHUT_RCV | SHUT_SEND && g.established => {
                answers.push(g.pkt(OP_RST, 0, &[]));
                g.established = false;
                self.to_host.clear();
            }
            OP_RST => self.to_host.clear(),
            _ => {}
        }
    }

    /// kwtty's queued bytes, as far as the host's credit goes.
    fn send_queued(&mut self, answers: &mut Vec<Vec<u8>>) {
        let Some(g) = &mut self.sock else {
            return;
        };
        while !self.to_host.is_empty() && g.established && g.credit() > 0 {
            let n = self.to_host.len().min(g.credit() as usize).min(MAX_PAYLOAD);
            answers.push(g.data(&self.to_host[..n]));
            self.to_host.drain(..n);
        }
    }
}

/// Where a raw guest socket's end is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum GuestEndState {
    Connecting,
    Open,
    /// The host answered a connect with RST.
    Refused,
    /// The host's RST.
    Reset,
    /// Both sides shut down and the guest answered RST.
    Closed,
}

#[derive(Default)]
struct EndInner {
    /// Bytes the guest's program wrote, not sent yet.
    out: Vec<u8>,
    shut: bool,
    shut_read: bool,
    reset: bool,
    /// Bytes the host sent, taken by the program.
    inbox: VecDeque<u8>,
    /// The program takes no more of the host's bytes, so the host's credit runs out.
    held: bool,
    eof: bool,
    state: Option<GuestEndState>,
}

/// The program side of a raw guest socket: its queues are shared with the rig's guest thread.
pub(crate) struct GuestEnd {
    m: Mutex<EndInner>,
    cv: Condvar,
}

/// How long `io::Read for &GuestEnd` waits for a byte.
const END_READ: Duration = Duration::from_secs(10);

impl GuestEnd {
    fn new(state: GuestEndState) -> Arc<GuestEnd> {
        let inner = EndInner {
            state: Some(state),
            ..EndInner::default()
        };
        Arc::new(GuestEnd {
            m: Mutex::new(inner),
            cv: Condvar::new(),
        })
    }

    fn inner(&self) -> MutexGuard<'_, EndInner> {
        lock(&self.m)
    }

    /// Queues `data` for the host; the rig's guest sends it as the credit allows.
    pub(crate) fn write(&self, data: &[u8]) {
        self.inner().out.extend_from_slice(data);
    }

    /// SHUTDOWN(SEND) once what was written is out.
    pub(crate) fn shutdown_write(&self) {
        self.inner().shut = true;
    }

    /// SHUTDOWN(RCV): the host's later writes fail.
    pub(crate) fn shutdown_read(&self) {
        self.inner().shut_read = true;
    }

    /// An RST to the host.
    pub(crate) fn reset(&self) {
        self.inner().reset = true;
    }

    /// Takes no more of the host's bytes from now: a host write then waits for credit.
    pub(crate) fn hold(&self) {
        self.inner().held = true;
    }

    pub(crate) fn state(&self) -> GuestEndState {
        self.inner().state.unwrap_or(GuestEndState::Closed)
    }

    /// Waits until `done` holds of the end, or `limit` passes.
    fn wait_for(&self, limit: Duration, done: impl Fn(&EndInner) -> bool) -> bool {
        let end = Instant::now() + limit;
        let mut g = self.inner();
        while !done(&g) {
            let now = Instant::now();
            if now >= end {
                return false;
            }
            g = self
                .cv
                .wait_timeout(g, end - now)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
        true
    }

    fn terminal(g: &EndInner) -> bool {
        g.eof
            || matches!(
                g.state,
                Some(GuestEndState::Refused | GuestEndState::Reset | GuestEndState::Closed)
            )
    }

    /// Exactly `n` bytes, or None when the end or `limit` comes first.
    pub(crate) fn read_exact(&self, n: usize, limit: Duration) -> Option<Vec<u8>> {
        let ok = self.wait_for(limit, |g| g.inbox.len() >= n || GuestEnd::terminal(g));
        let mut g = self.inner();
        if !ok || g.inbox.len() < n {
            return None;
        }
        Some(g.inbox.drain(..n).collect())
    }

    /// Everything until the host's SHUTDOWN SEND or RST; None past `limit`.
    pub(crate) fn read_to_end(&self, limit: Duration) -> Option<Vec<u8>> {
        if !self.wait_for(limit, GuestEnd::terminal) {
            return None;
        }
        Some(self.inner().inbox.drain(..).collect())
    }
}

impl io::Read for &GuestEnd {
    /// `Ok(0)` at the host's end; TimedOut after 10 s.
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        if !self.wait_for(END_READ, |g| !g.inbox.is_empty() || GuestEnd::terminal(g)) {
            return Err(io::Error::new(io::ErrorKind::TimedOut, "no byte in 10 s"));
        }
        let mut g = self.inner();
        let n = buf.len().min(g.inbox.len());
        for (b, v) in buf.iter_mut().zip(g.inbox.drain(..n)) {
            *b = v;
        }
        Ok(n)
    }
}

impl io::Write for &GuestEnd {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        GuestEnd::write(self, buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// A raw guest socket of the fake: its counters and the program's end.
struct RawSock {
    sock: GuestSock,
    end: Arc<GuestEnd>,
    /// A dialled socket's REQUEST is not out yet.
    dial: bool,
    shut_sent: bool,
    shut_read_sent: bool,
}

impl RawSock {
    /// One packet from the host for this socket.
    fn packet(&mut self, p: &Pkt, out: &mut Vec<Vec<u8>>) {
        self.sock.take(p);
        let mut g = self.end.inner();
        match p.h.op {
            OP_RESPONSE => g.state = Some(GuestEndState::Open),
            OP_RW if !g.held => {
                let n = self.sock.rx.len();
                g.inbox.extend(self.sock.app_read(n));
                out.push(self.sock.pkt(OP_CREDIT_UPDATE, 0, &[]));
            }
            OP_CREDIT_REQUEST => out.push(self.sock.pkt(OP_CREDIT_UPDATE, 0, &[])),
            OP_SHUTDOWN => {
                g.eof |= p.h.flags & SHUT_SEND != 0;
                // As Linux: a peer that shut both ways gets RST.
                if self.sock.peer_shut == SHUT_RCV | SHUT_SEND && self.sock.established {
                    out.push(self.sock.pkt(OP_RST, 0, &[]));
                    self.sock.established = false;
                    g.state = Some(GuestEndState::Closed);
                }
            }
            OP_RST => {
                g.eof = true;
                g.state = Some(if g.state == Some(GuestEndState::Connecting) {
                    GuestEndState::Refused
                } else {
                    GuestEndState::Reset
                });
            }
            _ => {}
        }
        drop(g);
        self.end.cv.notify_all();
    }

    /// What the program queued, as the host's credit allows; false once the socket is done.
    fn tick(&mut self, out: &mut Vec<Vec<u8>>) -> bool {
        if std::mem::take(&mut self.dial) {
            out.push(self.sock.request());
        }
        let mut g = self.end.inner();
        let live = !matches!(
            g.state,
            Some(GuestEndState::Refused | GuestEndState::Reset | GuestEndState::Closed)
        );
        if live && g.reset {
            out.push(self.sock.pkt(OP_RST, 0, &[]));
            self.sock.established = false;
            g.state = Some(GuestEndState::Reset);
            g.eof = true;
        }
        while self.sock.established && !g.out.is_empty() && self.sock.credit() > 0 {
            let n = g
                .out
                .len()
                .min(self.sock.credit() as usize)
                .min(MAX_PAYLOAD);
            let chunk: Vec<u8> = g.out.drain(..n).collect();
            out.push(self.sock.data(&chunk));
        }
        if g.shut && g.out.is_empty() && self.sock.established && !self.shut_sent {
            out.push(self.sock.pkt(OP_SHUTDOWN, SHUT_SEND, &[]));
            self.shut_sent = true;
        }
        if g.shut_read && self.sock.established && !self.shut_read_sent {
            out.push(self.sock.pkt(OP_SHUTDOWN, SHUT_RCV, &[]));
            self.shut_read_sent = true;
        }
        let done = matches!(
            g.state,
            Some(GuestEndState::Refused | GuestEndState::Reset | GuestEndState::Closed)
        );
        drop(g);
        self.end.cv.notify_all();
        !done
    }
}

/// What a fake kwtty session runs.
pub(crate) enum Prog {
    /// DATA comes back as DATA; EOF: EXIT 0.
    Cat,
    /// Both sent in frames of 16_384 in turn, then EXIT.
    Print {
        out: Vec<u8>,
        err: Vec<u8>,
        how: u8,
        code: u8,
    },
    /// DATA without end, as credit allows, until a SIGNAL or a hangup.
    Flood,
    /// Reads frames, sends nothing; SIGNAL NAME: EXIT by that signal.
    Sleep,
    /// Takes no byte after OPEN (kwtty behind a full stdin): never reads a SIGNAL.
    Deaf,
    /// Flood's output, and Deaf: a program that floods and never reads its stdin.
    DeafFlood,
    /// ERROR with this text in place of OPENED.
    Refuse(String),
    /// CONNECT: OPENED and these bytes in one packet, then an echo of the raw bytes; it
    /// half-closes once the host has and the echo is out.
    Tcp(Vec<u8>),
    /// CONNECT: Tcp's echo, without a greeting, that never half-closes: only a close ends it.
    Echo,
    /// CONNECT: reads the raw bytes and counts them in `drained`; it sends nothing.
    Drain,
    /// CONNECT: OPENED and these bytes, then a half-close; it reads on as Drain.
    Say(Vec<u8>),
    /// No OPENED.
    Mute,
    /// kw9p: after `delay` a guest connection to port 564 does Tversion and Tattach of the NAME
    /// in its arguments and stays open; then EXIT 0.
    Kw9p { delay: Duration },
    /// umount: closes the 9p connection of the path in its arguments, then EXIT 0.
    Umount,
    /// `kwbox cmd sync NAMES...`: records the names; EXIT 0, or the code with the text on stderr.
    CmdSync { fail: Option<(u8, String)> },
}

/// kwtty's largest output frame.
pub(crate) const KW_FRAME: usize = 16_384;
/// OPENED's features of today's kwtty: PIPES, CONNECT, USER and DETACH.
const FEATURES: u32 = FEAT_PIPES | FEAT_CONNECT | FEAT_USER | FEAT_DETACH;
/// A fake program's output that waits for the host's credit, at most.
const KW_QUEUE: usize = 65_536;

/// What a fake connection's program does with what it reads.
#[derive(Clone, Copy, PartialEq)]
enum Run {
    Cat,
    Flood,
    /// Reads and drops what it reads: Print, Sleep, and every program that ended.
    Reads,
    Deaf,
    DeafFlood,
    /// Raw bytes after OPEN, echoed; true: it half-closes after the host.
    Tcp(bool),
    /// Raw bytes after OPEN, counted; true: it half-closes once its greeting is out.
    Drain(bool),
}

/// One connection of the fake kwtty and its program.
struct KwConn {
    sock: GuestSock,
    parser: FrameParser,
    /// None until OPEN.
    run: Option<Run>,
    /// Frames the program has yet to write (EXIT last), then the bytes that wait for credit.
    pending: VecDeque<Vec<u8>>,
    to_host: Vec<u8>,
    /// The program ended: its EXIT is queued.
    exited: bool,
    /// Tcp and Say: its SHUTDOWN(SEND) went out.
    shut: bool,
    /// The detachable session it serves.
    id: Option<String>,
}

impl KwConn {
    fn queued(&self) -> usize {
        self.pending.iter().map(Vec::len).sum::<usize>() + self.to_host.len()
    }

    /// After CONNECT's OPEN: the bytes are the stream's.
    fn raw(&self) -> bool {
        matches!(self.run, Some(Run::Tcp(_) | Run::Drain(_)))
    }

    /// Reads before OPEN, then unless deaf; cat only while its output has room.
    fn reads(&self) -> bool {
        match self.run {
            None => true,
            Some(Run::Deaf | Run::DeafFlood) => false,
            Some(Run::Cat | Run::Tcp(_)) => self.queued() < KW_QUEUE,
            Some(_) => true,
        }
    }

    /// The program ends now with EXIT (`how`, `code`); what it had yet to write is dropped.
    fn end(&mut self, how: u8, code: u8) {
        if !self.exited {
            self.pending.clear();
            self.pending.push_back(exit(how, code, 0));
            self.exited = true;
            self.run = Some(Run::Reads);
        }
    }
}

/// A 9p connection of the guest to the host's port 564, as kw9p's mount makes it.
struct P9Link {
    path: String,
    name: String,
    sock: GuestSock,
    /// The host's port of the kwtty connection of the kw9p that owns it.
    kw_port: u32,
    /// When it connects.
    due: Option<Instant>,
    /// Whole R frames the host sent.
    replies: Vec<Vec<u8>>,
    buf: Vec<u8>,
    to_host: Vec<u8>,
    attached: bool,
}

impl P9Link {
    /// The next whole frame of what the host sent.
    fn next_frame(&mut self) -> Option<Vec<u8>> {
        let size = u32::from_le_bytes(self.buf.get(..4)?.try_into().ok()?) as usize;
        if size < 7 || self.buf.len() < size {
            return None;
        }
        Some(self.buf.drain(..size).collect())
    }

    /// What the host's credit lets go.
    fn flush(&mut self, out: &mut Vec<Vec<u8>>) {
        while !self.to_host.is_empty() && self.sock.established && self.sock.credit() > 0 {
            let n = self
                .to_host
                .len()
                .min(self.sock.credit() as usize)
                .min(MAX_PAYLOAD);
            out.push(self.sock.data(&self.to_host[..n]));
            self.to_host.drain(..n);
        }
    }
}

/// The output a kept session holds for REPLAY: one of kwtty's frames (kwtty keeps 64 KiB).
const RING: usize = KW_FRAME;

/// A detachable session the fake keeps by its id: its connection now, pid, pts and last output.
struct Kept {
    port: u32,
    pid: u32,
    pts: u32,
    ring: Vec<u8>,
}

/// Linux's numbers of the signal names the tests send.
fn signum(name: &str) -> u8 {
    let known = [("HUP", 1), ("INT", 2), ("KILL", 9), ("TERM", 15)];
    known
        .iter()
        .find(|(n, _)| *n == name)
        .map_or(0, |(_, s)| *s)
}

/// A stand-in for kwtty on guest port 1022, with Linux's credit counting (GuestSock).
pub(crate) struct FakeKwtty {
    pub opens: Vec<OpenSeen>,
    /// Every frame the host sent after an OPEN.
    pub frames: Vec<Frame>,
    pub signals: Vec<String>,
    /// Sessions the host hung up while their program ran.
    pub hangups: usize,
    /// The SHUTDOWN and RST packets the host sent to port 1022, with their flags, in order.
    pub closes: Vec<(u16, u32)>,
    pub requests: usize,
    /// Raw bytes that Drain and Say read.
    pub drained: usize,
    /// The names of each `kwbox cmd sync` it ran.
    synced: Vec<Vec<String>>,
    socks: HashMap<u32, KwConn>,
    /// The 9p connections of the guest's kw9p runs.
    links: Vec<P9Link>,
    /// Packets the guest sends unasked, with the next tick.
    queued: Vec<Vec<u8>>,
    next_local: u32,
    /// Sessions opened with DETACH, until the host hangs up the connection that has one.
    kept: HashMap<String, Kept>,
    /// The raw guest sockets: dialled, or accepted on a `listen_guest` port.
    raws: Vec<RawSock>,
    guest_listens: Vec<u32>,
    /// Accepted ends, until `accepted_guest` takes them.
    accepted: Vec<(u32, Arc<GuestEnd>)>,
    next_dial: u32,
    pick: Box<dyn FnMut(&OpenSeen) -> Prog + Send>,
    refuse: usize,
    pid: u32,
    pts: u32,
}

impl FakeKwtty {
    pub(crate) fn new(pick: Box<dyn FnMut(&OpenSeen) -> Prog + Send>) -> FakeKwtty {
        FakeKwtty {
            opens: Vec::new(),
            frames: Vec::new(),
            signals: Vec::new(),
            hangups: 0,
            closes: Vec::new(),
            requests: 0,
            drained: 0,
            synced: Vec::new(),
            socks: HashMap::new(),
            links: Vec::new(),
            queued: Vec::new(),
            next_local: 6_000,
            kept: HashMap::new(),
            raws: Vec::new(),
            guest_listens: Vec::new(),
            accepted: Vec::new(),
            next_dial: 20_000,
            pick,
            refuse: 0,
            pid: 100,
            pts: 0,
        }
    }

    /// The names of each `kwbox cmd sync` that ran, in order.
    pub fn synced(&self) -> &[Vec<String>] {
        &self.synced
    }

    /// The guest connects to the host's `port`; its REQUEST goes at the next tick.
    pub(crate) fn dial(&mut self, port: u32) -> Arc<GuestEnd> {
        self.next_dial += 1;
        let end = GuestEnd::new(GuestEndState::Connecting);
        self.raws.push(RawSock {
            sock: GuestSock::new(self.next_dial, port),
            end: end.clone(),
            dial: true,
            shut_sent: false,
            shut_read_sent: false,
        });
        end
    }

    /// The guest accepts the host's connects to `port`.
    pub(crate) fn listen_guest(&mut self, port: u32) {
        self.guest_listens.push(port);
    }

    /// The oldest connection the host made to a `listen_guest` `port`, once.
    pub(crate) fn accepted_guest(&mut self, port: u32) -> Option<Arc<GuestEnd>> {
        let i = self.accepted.iter().position(|(p, _)| *p == port)?;
        Some(self.accepted.remove(i).1)
    }

    /// The next `n` REQUESTs get an RST (kwtty is not up yet).
    pub(crate) fn refuse_next(&mut self, n: usize) {
        self.refuse = n;
    }

    /// Every connection resets: its RST, and it is forgotten.
    pub(crate) fn reset_all(&mut self) -> Vec<Vec<u8>> {
        let socks = std::mem::take(&mut self.socks);
        socks
            .into_values()
            .map(|c| c.sock.pkt(OP_RST, 0, &[]))
            .collect()
    }

    /// The guest drops the 9p connection of the mount at `path` without the host asking.
    pub(crate) fn unmount_9p(&mut self, path: &str) {
        if let Some(i) = self.links.iter().position(|l| l.path == path) {
            let l = self.links.remove(i);
            self.queued.push(l.sock.pkt(OP_RST, 0, &[]));
        }
    }

    /// The whole R frames the host sent on the 9p connection of `path`, so far.
    pub(crate) fn p9_replies(&self, path: &str) -> Vec<Vec<u8>> {
        let found = self.links.iter().find(|l| l.path == path);
        found.map(|l| l.replies.clone()).unwrap_or_default()
    }

    /// Sends `frame` (a whole 9p T message) on the 9p connection of `path`.
    pub(crate) fn p9_send(&mut self, path: &str, frame: &[u8]) {
        if let Some(l) = self.links.iter_mut().find(|l| l.path == path) {
            l.to_host.extend_from_slice(frame);
        }
    }

    /// One packet of a 9p connection: its counters and bytes; Tversion, then Tattach, then the
    /// kw9p run that owns it ends with EXIT 0.
    fn link_packet(&mut self, i: usize, p: &Pkt, out: &mut Vec<Vec<u8>>) {
        let l = &mut self.links[i];
        l.sock.take(p);
        let mut attached = false;
        match p.h.op {
            OP_RESPONSE => {
                let v = Enc::new().u32(65_536).str(VERSION).frame(T_VERSION, NOTAG);
                l.to_host.extend(v);
            }
            OP_CREDIT_REQUEST => out.push(l.sock.pkt(OP_CREDIT_UPDATE, 0, &[])),
            OP_RST => {
                self.links.remove(i);
                return;
            }
            OP_SHUTDOWN if l.sock.peer_shut == SHUT_RCV | SHUT_SEND => {
                out.push(l.sock.pkt(OP_RST, 0, &[]));
                self.links.remove(i);
                return;
            }
            OP_RW => {
                let n = l.sock.rx.len();
                let bytes = l.sock.app_read(n);
                l.buf.extend(bytes);
                out.push(l.sock.pkt(OP_CREDIT_UPDATE, 0, &[]));
                while let Some(f) = l.next_frame() {
                    match f[4] {
                        R_VERSION => {
                            let body = Enc::new().u32(0).u32(NOFID).str("root").str(&l.name).u32(0);
                            l.to_host.extend(body.frame(T_ATTACH, 1));
                        }
                        // Then the kernel's first look at the root, as a real mount has.
                        R_ATTACH => {
                            let body = Enc::new().u32(0).u64(0x7ff);
                            l.to_host.extend(body.frame(T_GETATTR, 2));
                        }
                        R_GETATTR => attached = !std::mem::replace(&mut l.attached, true),
                        _ => {}
                    }
                    l.replies.push(f);
                }
            }
            _ => {}
        }
        l.flush(out);
        let kw_port = l.kw_port;
        if attached && let Some(c) = self.socks.get_mut(&kw_port) {
            c.pending.push_back(exit(0, 0, 0));
            self.serve(kw_port, out);
        }
    }

    /// One packet from the host; the guest's packets in answer.
    pub(crate) fn packet(&mut self, p: &Pkt) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        if p.h.src_port == P9_PORT {
            if let Some(i) = self.links.iter().position(|l| l.sock.local == p.h.dst_port) {
                self.link_packet(i, p, &mut out);
            }
            return out;
        }
        let pair = (p.h.dst_port, p.h.src_port);
        if let Some(r) = self
            .raws
            .iter_mut()
            .find(|r| (r.sock.local, r.sock.peer) == pair)
        {
            r.packet(p, &mut out);
            return out;
        }
        if p.h.op == OP_REQUEST && self.guest_listens.contains(&p.h.dst_port) {
            let mut sock = GuestSock::new(p.h.dst_port, p.h.src_port);
            sock.take(p);
            out.push(sock.pkt(OP_RESPONSE, 0, &[]));
            sock.established = true;
            let end = GuestEnd::new(GuestEndState::Open);
            self.accepted.push((p.h.dst_port, end.clone()));
            self.raws.push(RawSock {
                sock,
                end,
                dial: false,
                shut_sent: false,
                shut_read_sent: false,
            });
            return out;
        }
        let port = p.h.src_port;
        if p.h.dst_port == TTY_PORT && matches!(p.h.op, OP_SHUTDOWN | OP_RST) {
            self.closes.push((p.h.op, p.h.flags));
        }
        if p.h.op == OP_REQUEST {
            self.requests += 1;
            if p.h.dst_port != TTY_PORT || self.refuse > 0 {
                self.refuse = self.refuse.saturating_sub(1);
                out.push(GuestSock::new(p.h.dst_port, port).pkt(OP_RST, 0, &[]));
                return out;
            }
            let mut sock = GuestSock::new(TTY_PORT, port);
            sock.take(p);
            out.push(sock.pkt(OP_RESPONSE, 0, &[]));
            sock.established = true;
            let c = KwConn {
                sock,
                parser: FrameParser::default(),
                run: None,
                pending: VecDeque::new(),
                to_host: Vec::new(),
                exited: false,
                shut: false,
                id: None,
            };
            self.socks.insert(port, c);
            return out;
        }
        let Some(c) = self
            .socks
            .get_mut(&port)
            .filter(|_| p.h.dst_port == TTY_PORT)
        else {
            return out;
        };
        c.sock.take(p);
        match p.h.op {
            OP_CREDIT_REQUEST => out.push(c.sock.pkt(OP_CREDIT_UPDATE, 0, &[])),
            // Linux answers a peer that shut both ways with RST; kwtty ends the session.
            OP_SHUTDOWN if c.sock.peer_shut == SHUT_RCV | SHUT_SEND => {
                out.push(c.sock.pkt(OP_RST, 0, &[]));
                self.hangups += usize::from(c.run.is_some() && !c.exited);
                self.socks.remove(&port);
                self.kept.retain(|_, k| k.port != port);
                return out;
            }
            OP_RST => {
                self.socks.remove(&port);
                return out;
            }
            _ => {}
        }
        self.serve(port, &mut out);
        out
    }

    /// What its programs send unasked, within credit.
    pub(crate) fn tick(&mut self) -> Vec<Vec<u8>> {
        let mut out = std::mem::take(&mut self.queued);
        self.raws.retain_mut(|r| r.tick(&mut out));
        for l in &mut self.links {
            if l.due.is_some_and(|d| Instant::now() >= d) {
                l.due = None;
                out.push(l.sock.request());
            }
            l.flush(&mut out);
        }
        let ports: Vec<u32> = self.socks.keys().copied().collect();
        for port in ports {
            self.serve(port, &mut out);
        }
        out
    }

    /// One connection: its program reads what it takes and writes; what the credit lets go is sent.
    fn serve(&mut self, port: u32, out: &mut Vec<Vec<u8>>) {
        let Some(mut c) = self.socks.remove(&port) else {
            return;
        };
        let mut read = false;
        while c.reads() && !c.sock.rx.is_empty() {
            let n = c.sock.rx.len();
            let bytes = c.sock.app_read(n);
            read = true;
            if c.raw() {
                self.take_raw(&mut c, bytes);
                continue;
            }
            c.parser.push(&bytes);
            while !c.raw()
                && let Some(f) = c.parser.next()
            {
                self.frame(&mut c, f, out);
            }
            if c.raw() {
                let rest = c.parser.rest();
                self.take_raw(&mut c, rest);
            }
        }
        if read && c.sock.established {
            out.push(c.sock.pkt(OP_CREDIT_UPDATE, 0, &[]));
        }
        let floods = matches!(c.run, Some(Run::Flood | Run::DeafFlood));
        if floods && c.pending.is_empty() && c.to_host.len() < KW_QUEUE {
            c.pending.push_back(frame(T_DATA, 0, &[b'f'; KW_FRAME]));
        }
        while c.to_host.len() < KW_QUEUE
            && let Some(f) = c.pending.pop_front()
        {
            c.to_host.extend(f);
        }
        while !c.to_host.is_empty() && c.sock.established && c.sock.credit() > 0 {
            let n = c
                .to_host
                .len()
                .min(c.sock.credit() as usize)
                .min(MAX_PAYLOAD);
            out.push(c.sock.data(&c.to_host[..n]));
            c.to_host.drain(..n);
        }
        let host_done = c.sock.peer_shut & SHUT_SEND != 0 && c.sock.rx.is_empty();
        let half_close = match c.run {
            Some(Run::Tcp(true)) => host_done,
            Some(Run::Drain(true)) => true,
            _ => false,
        };
        if half_close && c.queued() == 0 && !c.shut {
            out.push(c.sock.pkt(OP_SHUTDOWN, SHUT_SEND, &[]));
            c.shut = true;
        }
        self.socks.insert(port, c);
    }

    /// CONNECT's raw bytes: Tcp echoes them, Drain counts them.
    fn take_raw(&mut self, c: &mut KwConn, bytes: Vec<u8>) {
        match c.run {
            Some(Run::Tcp(_)) if !bytes.is_empty() => c.pending.push_back(bytes),
            _ => self.drained += bytes.len(),
        }
    }

    fn frame(&mut self, c: &mut KwConn, f: Frame, out: &mut Vec<Vec<u8>>) {
        let Some(run) = c.run else {
            if f.kind == T_OPEN
                && let Some(seen) = open_seen(&f.payload)
            {
                self.open(c, seen, out);
            }
            return;
        };
        self.frames.push(f.clone());
        match f.kind {
            T_SIGNAL => {
                let name = String::from_utf8_lossy(&f.payload).into_owned();
                c.end(1, signum(&name));
                self.signals.push(name);
            }
            T_DATA if run == Run::Cat => {
                self.keep(c, &f.payload);
                c.pending.push_back(frame(T_DATA, 0, &f.payload));
            }
            T_EOF if run == Run::Cat => c.end(0, 0),
            _ => {}
        }
    }

    /// Output of a kept session goes into its ring too.
    fn keep(&mut self, c: &KwConn, bytes: &[u8]) {
        if let Some(k) = c.id.as_ref().and_then(|id| self.kept.get_mut(id)) {
            k.ring.extend_from_slice(bytes);
            let over = k.ring.len().saturating_sub(RING);
            k.ring.drain(..over);
        }
    }

    /// OPEN: an ATTACH takes a kept session over; else the program the test picks starts (kept
    /// with DETACH), or the open is refused.
    fn open(&mut self, c: &mut KwConn, seen: OpenSeen, out: &mut Vec<Vec<u8>>) {
        if let Some(id) = seen.option(O_ATTACH | O_CRITICAL) {
            let id = String::from_utf8_lossy(id).into_owned();
            let replay = seen.option(O_REPLAY).is_some();
            self.opens.push(seen);
            return self.attach(c, id, replay, out);
        }
        let prog = (self.pick)(&seen);
        let pts = if seen.option(O_PIPES | O_CRITICAL).is_some() {
            u32::MAX
        } else {
            self.pts += 1;
            self.pts
        };
        self.pid += 1;
        if let Some(id) = seen.option(O_DETACH).and_then(|v| v.get(4..)) {
            let id = String::from_utf8_lossy(id).into_owned();
            let k = Kept {
                port: c.sock.peer,
                pid: self.pid,
                pts,
                ring: Vec::new(),
            };
            self.kept.insert(id.clone(), k);
            c.id = Some(id);
        }
        let args: Vec<String> = seen
            .options
            .iter()
            .filter(|(t, _)| *t == O_ARG | O_CRITICAL)
            .map(|(_, v)| String::from_utf8_lossy(v).into_owned())
            .collect();
        self.opens.push(seen);
        let opened = opened(FEATURES, self.pid, pts);
        let (run, first) = match prog {
            Prog::Refuse(text) => (Run::Reads, frame(T_ERROR, 0, text.as_bytes())),
            Prog::Mute => (Run::Reads, Vec::new()),
            Prog::Kw9p { delay } => {
                let arg = |i: usize| args.get(i).cloned().unwrap_or_default();
                let (name, path) = (arg(2), arg(3));
                self.next_local += 1;
                self.links.push(P9Link {
                    path,
                    name,
                    sock: GuestSock::new(self.next_local, P9_PORT),
                    kw_port: c.sock.peer,
                    due: Some(Instant::now() + delay),
                    replies: Vec::new(),
                    buf: Vec::new(),
                    to_host: Vec::new(),
                    attached: false,
                });
                (Run::Reads, opened)
            }
            Prog::Umount => {
                let path = args.get(1);
                if let Some(i) = self.links.iter().position(|l| Some(&l.path) == path) {
                    let l = self.links.remove(i);
                    out.push(l.sock.pkt(OP_RST, 0, &[]));
                }
                c.pending.push_back(exit(0, 0, 0));
                (Run::Reads, opened)
            }
            Prog::CmdSync { fail } => {
                self.synced.push(args.iter().skip(3).cloned().collect());
                match fail {
                    Some((code, text)) => {
                        c.pending.push_back(frame(T_STDERR, 0, text.as_bytes()));
                        c.pending.push_back(exit(0, code, 0));
                    }
                    None => c.pending.push_back(exit(0, 0, 0)),
                }
                (Run::Reads, opened)
            }
            Prog::Cat => (Run::Cat, opened),
            Prog::Flood => (Run::Flood, opened),
            Prog::Sleep => (Run::Reads, opened),
            Prog::Deaf => (Run::Deaf, opened),
            Prog::DeafFlood => (Run::DeafFlood, opened),
            Prog::Tcp(greet) => {
                let first = [self::opened(FEAT_CONNECT, 0, u32::MAX), greet].concat();
                (Run::Tcp(true), first)
            }
            Prog::Echo => (Run::Tcp(false), self::opened(FEAT_CONNECT, 0, u32::MAX)),
            Prog::Drain => (Run::Drain(false), self::opened(FEAT_CONNECT, 0, u32::MAX)),
            Prog::Say(greet) => {
                let first = [self::opened(FEAT_CONNECT, 0, u32::MAX), greet].concat();
                (Run::Drain(true), first)
            }
            Prog::Print {
                out,
                err,
                how,
                code,
            } => {
                let (mut o, mut e) = (out.chunks(KW_FRAME), err.chunks(KW_FRAME));
                loop {
                    let (a, b) = (o.next(), e.next());
                    if a.is_none() && b.is_none() {
                        break;
                    }
                    c.pending.extend(a.map(|a| frame(T_DATA, 0, a)));
                    c.pending.extend(b.map(|b| frame(T_STDERR, 0, b)));
                }
                c.pending.push_back(exit(how, code, 0));
                (Run::Reads, opened)
            }
        };
        c.run = Some(run);
        c.pending.push_front(first);
    }

    /// ATTACH: kwtty closes the connection that had the session (its host sees it lost) and goes
    /// on with the program here: OPENED with its pid and pts, then with REPLAY its last output.
    fn attach(&mut self, c: &mut KwConn, id: String, replay: bool, out: &mut Vec<Vec<u8>>) {
        let Some(k) = self.kept.get_mut(&id) else {
            let text = format!("ENOENT: no detachable session {id}");
            c.run = Some(Run::Reads);
            c.pending.push_front(frame(T_ERROR, 0, text.as_bytes()));
            return;
        };
        let old = self.socks.remove(&k.port);
        if let Some(old) = &old {
            out.push(old.sock.pkt(OP_SHUTDOWN, SHUT_RCV | SHUT_SEND, &[]));
        }
        k.port = c.sock.peer;
        let mut first = opened(FEATURES, k.pid, k.pts);
        if replay && !k.ring.is_empty() {
            first.extend(frame(T_DATA, 0, &k.ring));
        }
        c.run = old.and_then(|o| o.run).or(Some(Run::Reads));
        c.id = Some(id);
        c.pending.push_front(first);
    }
}

/// How long the rig's guest waits for a wake before it looks again.
const GUEST_POLL: Duration = Duration::from_millis(2);

/// A `Machine` on a real channel thread, with a thread that plays the guest with `FakeKwtty`.
pub(crate) struct ApiRig {
    pub machine: Machine,
    pub kw: Arc<Mutex<FakeKwtty>>,
    pub shared: Arc<VsockShared>,
    pub lines: Arc<Mutex<Vec<String>>>,
    chan: Mutex<Option<ChanHandle>>,
    exit: Mutex<Option<Completer<Exit>>>,
    paused_until: Arc<Mutex<Option<Instant>>>,
    guest: Option<(Arc<AtomicBool>, JoinHandle<()>)>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

impl ApiRig {
    pub(crate) fn new(
        limits: ChannelLimits,
        pick: impl FnMut(&OpenSeen) -> Prog + Send + 'static,
    ) -> ApiRig {
        ApiRig::with_boot(limits, Vec::new(), pick)
    }

    /// `new`, with the machine's own `mounts` started before the guest takes a packet.
    pub(crate) fn with_boot(
        limits: ChannelLimits,
        mounts: Vec<MountSpec>,
        pick: impl FnMut(&OpenSeen) -> Prog + Send + 'static,
    ) -> ApiRig {
        ApiRig::with_boot_both(limits, mounts, Vec::new(), pick)
    }

    /// `new`, with the machine's own host `commands` linked before any exec runs.
    pub(crate) fn with_boot_commands(
        limits: ChannelLimits,
        commands: Vec<CommandSpec>,
        pick: impl FnMut(&OpenSeen) -> Prog + Send + 'static,
    ) -> ApiRig {
        ApiRig::with_boot_both(limits, Vec::new(), commands, pick)
    }

    /// `new`, with boot mounts and boot commands.
    pub(crate) fn with_boot_both(
        limits: ChannelLimits,
        mounts: Vec<MountSpec>,
        commands: Vec<CommandSpec>,
        pick: impl FnMut(&OpenSeen) -> Prog + Send + 'static,
    ) -> ApiRig {
        ApiRig::with_boot_held(limits, mounts, commands, None, pick)
    }

    /// `with_boot_both`, the guest taking nothing for `hold` from the start, so a call spawned
    /// next is queued at the boot gate before the boot work can finish.
    pub(crate) fn with_boot_held(
        limits: ChannelLimits,
        mounts: Vec<MountSpec>,
        commands: Vec<CommandSpec>,
        hold: Option<Duration>,
        pick: impl FnMut(&OpenSeen) -> Prog + Send + 'static,
    ) -> ApiRig {
        ApiRig::with_boot_watched(limits, mounts, commands, hold, false, pick)
    }

    /// `new` on a distro machine: the default-user check is on, and its warning goes to `lines`.
    pub(crate) fn watching(
        limits: ChannelLimits,
        pick: impl FnMut(&OpenSeen) -> Prog + Send + 'static,
    ) -> ApiRig {
        ApiRig::with_boot_watched(limits, Vec::new(), Vec::new(), None, true, pick)
    }

    fn with_boot_watched(
        limits: ChannelLimits,
        mounts: Vec<MountSpec>,
        commands: Vec<CommandSpec>,
        hold: Option<Duration>,
        watch: bool,
        pick: impl FnMut(&OpenSeen) -> Prog + Send + 'static,
    ) -> ApiRig {
        let (mut rig, control) = ApiRig::build(limits, mounts, commands, watch);
        if let Some(d) = hold {
            rig.pause_guest(d);
        }
        *lock(&rig.kw) = FakeKwtty::new(Box::new(pick));
        let done = Arc::new(AtomicBool::new(false));
        let (shared, kw, paused) = (rig.shared.clone(), rig.kw.clone(), rig.paused_until.clone());
        let d = done.clone();
        let t = thread::spawn(move || guest(&shared, &kw, &paused, &control, &d));
        rig.guest = Some((done, t));
        rig
    }

    /// A guest that takes no packet at all.
    pub(crate) fn deaf_guest(limits: ChannelLimits) -> ApiRig {
        ApiRig::build(limits, Vec::new(), Vec::new(), false).0
    }

    /// The channel thread and the machine, with the device's driver up; no guest yet.
    fn build(
        limits: ChannelLimits,
        mounts: Vec<MountSpec>,
        commands: Vec<CommandSpec>,
        watch: bool,
    ) -> (ApiRig, Arc<Control>) {
        let control = Control::new();
        let (log, lines) = kept_log();
        let watch_log = log.clone();
        let (mut lp, shared, api) = ChanLoop::new(&limits, control.clone(), log).unwrap();
        lp.boot_mounts(mounts);
        lp.boot_commands(commands);
        shared.init(3, (HEADER + MAX_PAYLOAD) as i32);
        let handle = chanloop::start(lp).unwrap();
        let (done, exit) = oneshot();
        let machine = if watch {
            Machine::for_test_watching(control.clone(), Some(api), exit, watch_log)
        } else {
            Machine::for_test(control.clone(), Some(api), exit)
        };
        let rig = ApiRig {
            machine,
            kw: Arc::new(Mutex::new(FakeKwtty::new(Box::new(|_| Prog::Mute)))),
            shared,
            lines,
            chan: Mutex::new(Some(handle)),
            exit: Mutex::new(Some(done)),
            paused_until: Arc::new(Mutex::new(None)),
            guest: None,
        };
        (rig, control)
    }

    /// The guest takes nothing for `d` (a kernel before init).
    pub(crate) fn pause_guest(&self, d: Duration) {
        *lock(&self.paused_until) = Some(Instant::now() + d);
    }

    /// Ends the channel as the machine's end does, and sets the exit.
    pub(crate) fn stop(&self) {
        if let Some(mut h) = lock(&self.chan).take() {
            h.stop();
        }
        if let Some(done) = lock(&self.exit).take() {
            done.complete(Exit {
                code: 0,
                reason: "the kernel exited".into(),
            });
        }
    }

    /// The protocol end's counts, through `Request::Stats`; None once the channel has ended.
    pub(crate) fn stats(&self) -> Option<HostStats> {
        self.ask(Request::Stats)
    }

    /// The loop's live detachable sessions, through `Request::Detachables`.
    pub(crate) fn detachables(&self) -> Option<Vec<Detachable>> {
        self.ask(Request::Detachables)
    }

    /// How many opens wait at the gate, through `Request::Gated`.
    pub(crate) fn gated(&self) -> Option<usize> {
        self.ask(Request::Gated)
    }

    /// The answer to the request `r` makes; None once the channel has ended.
    fn ask<T: Clone>(&self, r: impl FnOnce(Completer<T>) -> Request) -> Option<T> {
        let (c, w) = oneshot();
        let chan = self.machine.chan().expect("the rig's channel");
        if !chan.send(r(c)) {
            return None;
        }
        w.wait(Some(Duration::from_secs(5)))?.ok()
    }
}

impl Drop for ApiRig {
    fn drop(&mut self) {
        if let Some((done, t)) = self.guest.take() {
            done.store(true, SeqCst);
            let _ = t.join();
        }
        self.stop();
    }
}

/// The rig's guest: takes the host's packets, answers with the fake's, and queues them as the
/// kernel's `send` does, holding what the from-guest queue refuses.
fn guest(
    shared: &VsockShared,
    kw: &Mutex<FakeKwtty>,
    paused: &Mutex<Option<Instant>>,
    control: &Control,
    done: &AtomicBool,
) {
    let mut held: VecDeque<Vec<u8>> = VecDeque::new();
    while !done.load(SeqCst) {
        let pause = *lock(paused);
        if pause.is_some_and(|t| Instant::now() < t) {
            thread::sleep(Duration::from_millis(1));
            continue;
        }
        shared.take_irq();
        {
            let mut kw = lock(kw);
            while let Some(p) = shared.take_to_guest() {
                held.extend(kw.packet(&Pkt::parse(&p)));
            }
            held.extend(kw.tick());
        }
        while let Some(p) = held.front() {
            if !shared.queue_from_guest(p.clone()) {
                break;
            }
            held.pop_front();
        }
        if control.wait_idle(Some(GUEST_POLL)) == Wake::Stop {
            thread::sleep(GUEST_POLL);
        }
    }
}
