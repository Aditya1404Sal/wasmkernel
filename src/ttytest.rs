// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A kwtty end for tests: frames built by hand (never with `tty.rs`'s encoder), a session's
//! ends, and a rig that plays kwtty on guest port 1022 over `Wire`.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::time::{Duration, Instant};

use crate::limits::ChannelLimits;
use crate::stream::{PipeRx, PipeTx, Waiter, WakeFn, oneshot, pipe};
use crate::tty::{
    Cmd, End, Ends, Frame, FrameParser, Input, OpenSpec, Opening, Session, SessionError, Sink,
    Size, T_OPEN, TTY_PORT,
};
use crate::vsockhost::{
    HEADER, MAX_PAYLOAD, OP_CREDIT_REQUEST, OP_CREDIT_UPDATE, OP_REQUEST, OP_RESPONSE, OP_RST,
    OP_RW, OP_SHUTDOWN, SHUT_RCV, SHUT_SEND,
};
use crate::vsocktest::{GuestSock, Pkt, Wire};

/// Turns of `step` (and timer firings of `advance`) before a rig calls it a spin.
const STEP_LIMIT: usize = 10_000;

/// A frame: type, flags, little-endian length, payload.
pub(crate) fn frame(kind: u8, flags: u8, payload: &[u8]) -> Vec<u8> {
    let n = payload.len() as u16;
    let mut f = vec![kind, flags, n as u8, (n >> 8) as u8];
    f.extend_from_slice(payload);
    f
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

/// One session against a kwtty that the test plays by hand, over `Wire` and one `GuestSock`.
/// The session is pumped only on its events, commands and pipe hooks, as the loop does.
pub(crate) struct Rig {
    pub wire: Wire,
    pub sock: Option<GuestSock>,
    /// Frames the host sent on the current connection, as they arrived.
    pub seen: Vec<Frame>,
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
        if let Input::Pipe(rx) = &ends.input {
            rx.on_data(hook.clone());
        }
        for sink in [&ends.out, &ends.err] {
            if let Sink::Pipe(tx) = sink {
                tx.on_room(hook.clone());
            }
        }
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
        let p = &self.seen.first().filter(|f| f.kind == T_OPEN)?.payload;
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
        match p.h.op {
            OP_RW => {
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
