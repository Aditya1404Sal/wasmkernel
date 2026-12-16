// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The raw vsock API (Node's `vm.vsock`): listeners and streams as blocking handles on the loop's
//! bounded pipes, and the loop's end of them: the listeners, the raw connections and their pumps.

use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::io::{self, Read, Write};
use std::net::Shutdown;
use std::sync::{Arc, Mutex, PoisonError, Weak};
use std::time::{Duration, Instant};

use crate::api::{Connection, SessionHandle};
use crate::chanloop::{ChanApi, Request, SessionKey};
use crate::stream::{Completer, Lost, PipeEnd, PipeRx, PipeTx, Waiter, WakeFn, oneshot, pipe};
use crate::tty::{Cmd, End};
use crate::vsockhost::{
    CLOSE_WAIT, ConnId, ConnState, Event, Got, HostStats, MAX_PAYLOAD, VsockCode, VsockError,
    VsockHost,
};

/// Node's `VsockStats`, as of one moment.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VsockStats {
    /// Connections that are not closed, and closed ones that still owe a packet.
    pub open: u64,
    pub accepted: u64,
    pub connected: u64,
    pub refused: u64,
    pub resets: u64,
    pub bytes_in: u64,
    pub bytes_out: u64,
    pub violations: u64,
}

impl From<HostStats> for VsockStats {
    fn from(s: HostStats) -> VsockStats {
        VsockStats {
            open: s.open,
            accepted: s.accepted,
            connected: s.connected,
            refused: s.refused,
            resets: s.resets,
            bytes_in: s.bytes_in,
            bytes_out: s.bytes_out,
            violations: s.violations,
        }
    }
}

/// How a raw connection ended: both sides closed in order, or a reset by either side or the end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VsockClose {
    Closed,
    Reset,
}

/// A listener's name on the loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ListenerId(pub(crate) u64);

/// A raw connection's handle ends: what `VsockStream` is made of.
pub(crate) struct RawParts {
    pub key: SessionKey,
    pub rx: PipeRx,
    pub tx: PipeTx,
    pub local: u32,
    pub peer: u32,
    pub closed: Waiter<VsockClose>,
}

/// A service's hand-off of the connections to its port; it runs on the loop, so it must not block.
pub(crate) type ConnSink = Box<dyn FnMut(RawParts) + Send>;

/// The text of every failure the machine's end causes.
fn exited_text() -> &'static str {
    "vsock: the kernel exited"
}

pub(crate) fn kernel_exited_error() -> VsockError {
    VsockError::new(VsockCode::Econnaborted, exited_text())
}

/// A listener on a host vsock port; the guest's connections wait in the host's backlog until
/// `accept` takes them. Dropped, it closes.
pub struct VsockListener {
    id: ListenerId,
    port: u32,
    api: ChanApi,
}

impl VsockListener {
    pub(crate) fn new(id: ListenerId, port: u32, api: ChanApi) -> VsockListener {
        VsockListener { id, port, api }
    }

    pub fn port(&self) -> u32 {
        self.port
    }

    /// Waits for the next connection; None once the listener is closed or the machine has ended.
    /// Never `Err`: the `Result` is `accept_timeout`'s, whose `Err` is ETIMEDOUT.
    pub fn accept(&self) -> Result<Option<VsockStream>, VsockError> {
        let Some(w) = self.ask() else {
            return Ok(None);
        };
        match w.take(None) {
            Some(Ok(Some(parts))) => Ok(Some(self.stream(parts))),
            _ => Ok(None),
        }
    }

    /// `accept` for at most `d`: ETIMEDOUT past it. A connection that arrives as the time runs out
    /// is returned, or stays for the next accept; none is lost.
    pub fn accept_timeout(&self, d: Duration) -> Result<Option<VsockStream>, VsockError> {
        let Some(w) = self.ask() else {
            return Ok(None);
        };
        match w.take(Some(d)) {
            Some(Ok(Some(parts))) => return Ok(Some(self.stream(parts))),
            Some(_) => return Ok(None),
            None => {}
        }
        match w.cancel() {
            Some(Some(parts)) => Ok(Some(self.stream(parts))),
            Some(None) => Ok(None),
            None if self.api.is_down() => Ok(None),
            None => Err(VsockError::new(
                VsockCode::Etimedout,
                format!(
                    "accept on vsock port {}: no connection within {} ms",
                    self.port,
                    d.as_millis()
                ),
            )),
        }
    }

    /// Stops listening: waiting accepts end with None, and the connections not accepted yet are
    /// reset.
    pub fn close(&self) {
        if !self.api.is_down() {
            self.api.send(Request::Unlisten(self.id));
        }
    }

    fn ask(&self) -> Option<Waiter<Option<RawParts>>> {
        let (done, w) = oneshot();
        let listener = self.id;
        if self.api.is_down() || !self.api.send(Request::Accept { listener, done }) {
            return None;
        }
        Some(w)
    }

    fn stream(&self, parts: RawParts) -> VsockStream {
        VsockStream::from_parts(parts, self.api.clone())
    }
}

impl Drop for VsockListener {
    fn drop(&mut self) {
        self.close();
    }
}

impl fmt::Debug for VsockListener {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VsockListener")
            .field("port", &self.port)
            .finish_non_exhaustive()
    }
}

/// Resets a connection without a stream of it (`VsockStream::resetter`).
pub(crate) struct Resetter(Weak<Connection>);

impl Resetter {
    pub(crate) fn reset(&self) {
        if let Some(c) = self.0.upgrade() {
            c.session.iter().for_each(|s| s.command(Cmd::Reset));
        }
    }
}

/// A raw vsock connection with the shape of std's `TcpStream`; the last clone's drop closes it.
pub struct VsockStream {
    conn: Arc<Connection>,
    local: u32,
    peer: u32,
    closed: Waiter<VsockClose>,
}

impl VsockStream {
    pub(crate) fn from_parts(parts: RawParts, api: ChanApi) -> VsockStream {
        VsockStream::from_parts_with(parts, api, None)
    }

    /// `from_parts`, and `on_closed` runs once the connection has ended (on the loop: it must not
    /// block).
    pub(crate) fn from_parts_with(
        parts: RawParts,
        api: ChanApi,
        on_closed: Option<WakeFn>,
    ) -> VsockStream {
        let RawParts {
            key,
            rx,
            tx,
            local,
            peer,
            closed,
        } = parts;
        // The session handle's `ended` is the connection's `closed`, in the shape it expects.
        let (ended, ended_w) = oneshot();
        let slot = Mutex::new(Some(ended));
        closed.on_done(Arc::new(move || {
            let c = slot.lock().unwrap_or_else(PoisonError::into_inner).take();
            if let Some(c) = c {
                c.complete(Ok(End::Closed));
            }
            if let Some(f) = &on_closed {
                f();
            }
        }));
        let count = tx.written_count();
        let session = SessionHandle {
            key,
            api,
            ended: ended_w,
            count,
        };
        let conn = Connection::new(session, rx, tx, u16::try_from(peer).unwrap_or(0));
        VsockStream {
            conn: Arc::new(conn),
            local,
            peer,
            closed,
        }
    }

    /// The host's port: the listener's, or the one a connect picked.
    pub fn local_port(&self) -> u32 {
        self.local
    }

    /// The guest's port.
    pub fn peer_port(&self) -> u32 {
        self.peer
    }

    /// Write: a half-close after what was written; Read: the guest's later bytes are dropped;
    /// Both: a close, which still sends what was written for 8 s at most, then hangs up.
    pub fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        self.conn.shutdown(how)
    }

    /// An RST: later reads and writes fail with `ConnectionReset`.
    pub fn reset(&self) {
        self.conn.session.iter().for_each(|s| s.command(Cmd::Reset));
    }

    /// A handle that resets the connection while one of its streams lives; it keeps none alive.
    pub(crate) fn resetter(&self) -> Resetter {
        Resetter(Arc::downgrade(&self.conn))
    }

    /// Another handle of the same connection; the timeouts are shared.
    pub fn try_clone(&self) -> io::Result<VsockStream> {
        Ok(VsockStream {
            conn: self.conn.clone(),
            local: self.local,
            peer: self.peer,
            closed: self.closed.clone(),
        })
    }

    /// A read that waits longer than `d` fails with `TimedOut`; None waits without end.
    pub fn set_read_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        self.conn.set_read_timeout(d)
    }

    /// A write that waits longer than `d` for room fails with `TimedOut`; None waits without end.
    pub fn set_write_timeout(&self, d: Option<Duration>) -> io::Result<()> {
        self.conn.set_write_timeout(d)
    }

    /// How the connection ended, once it has; None while it runs past `timeout`.
    pub fn wait_closed(&self, timeout: Option<Duration>) -> Option<VsockClose> {
        match self.closed.wait(timeout)? {
            Ok(c) => Some(c),
            Err(Lost) => Some(VsockClose::Reset),
        }
    }
}

impl Read for &VsockStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        self.conn.read(buf)
    }
}

impl Write for &VsockStream {
    /// `BrokenPipe` after `shutdown(Write)` or a close, or once the guest shut its reading side.
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.conn.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Read for VsockStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        (&*self).read(buf)
    }
}

impl Write for VsockStream {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        (&*self).write(buf)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl fmt::Debug for VsockStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VsockStream")
            .field("local_port", &self.local)
            .field("peer_port", &self.peer)
            .finish_non_exhaustive()
    }
}

// The loop's side.

/// What a listener does with the connections to its port.
enum Kind {
    /// `accept` takes them: the accepts that wait, and a connection a cancelled accept gave back
    /// (at most one: an accept serves it before it takes another from the host).
    Accept {
        waiters: VecDeque<Completer<Option<RawParts>>>,
        held: VecDeque<RawParts>,
    },
    /// A service's sink gets them at once; None while it runs.
    Sink(Option<ConnSink>),
}

struct Listener {
    port: u32,
    kind: Kind,
}

/// What a connect waits for: its result, and the handle ends it will give.
type Connecting = (Completer<Result<RawParts, VsockError>>, RawParts);

/// One raw connection on the loop: the guest's bytes into the handle's pipe, the handle's bytes
/// to the host.
struct RawConn {
    id: ConnId,
    connecting: Option<Connecting>,
    /// Guest bytes to the handle; None once its end of file went, or it let go (bytes are dropped).
    out: Option<PipeTx>,
    /// The handle's bytes; None once the connection ended.
    input: Option<PipeRx>,
    /// The guest's bytes that the pipe had no room for yet.
    held: Vec<u8>,
    held_at: usize,
    /// The handle's bytes that the host took only in part.
    tx: Vec<u8>,
    tx_at: usize,
    input_over: bool,
    read_eof: bool,
    write_shut: bool,
    send_failed: bool,
    /// Close came: the input written so far still goes, until CLOSE_WAIT.
    closing: bool,
    hang_up_at: Option<Instant>,
    ended: bool,
    released: bool,
    closed: Option<Completer<VsockClose>>,
}

impl RawConn {
    /// The connection and the handle's ends; the pipes mark `key` when they move.
    fn new(key: SessionKey, id: ConnId, ports: (u32, u32), api: &ChanApi) -> (RawConn, RawParts) {
        let cap = api.limits().pipe;
        let (out, rx) = pipe(cap);
        let (tx, input) = pipe(cap);
        let a = api.clone();
        let hook: Arc<dyn Fn() + Send + Sync> = Arc::new(move || a.mark(key));
        input.on_data(hook.clone());
        out.on_room(hook);
        let (closed, closed_w) = oneshot();
        let conn = RawConn {
            id,
            connecting: None,
            out: Some(out),
            input: Some(input),
            held: Vec::new(),
            held_at: 0,
            tx: Vec::new(),
            tx_at: 0,
            input_over: false,
            read_eof: false,
            write_shut: false,
            send_failed: false,
            closing: false,
            hang_up_at: None,
            ended: false,
            released: false,
            closed: Some(closed),
        };
        let parts = RawParts {
            key,
            rx,
            tx,
            local: ports.0,
            peer: ports.1,
            closed: closed_w,
        };
        (conn, parts)
    }

    fn is_over(&self) -> bool {
        self.ended && self.released
    }

    fn on_event(&mut self, ev: &Event, host: &mut VsockHost, now: Instant) {
        match ev {
            Event::Established(_) if self.connecting.is_some() => {
                if let Some((done, parts)) = self.connecting.take()
                    && done.offer(Ok(parts)).is_err()
                {
                    self.reset(host, now);
                }
            }
            Event::ConnectFailed(_, e) if self.connecting.is_some() => {
                let e = if e.code == VsockCode::Econnaborted {
                    kernel_exited_error()
                } else {
                    e.clone()
                };
                if let Some((done, _)) = self.connecting.take() {
                    done.complete(Err(e));
                }
                // The host closed it before it told of the failure.
                host.release(self.id);
                self.ended = true;
                self.released = true;
                return;
            }
            _ => {}
        }
        self.pump(host, now);
    }

    /// Moves what can move, both ways.
    fn pump(&mut self, host: &mut VsockHost, now: Instant) {
        if self.connecting.is_some() {
            return;
        }
        if !self.ended {
            self.pump_in(host, now);
        }
        if !self.ended {
            self.pump_out(host, now);
        }
        if !self.ended {
            self.settle(host, now);
        }
        self.release_if_closed(host);
    }

    /// The guest's bytes into the handle's pipe while it has room, then its end of file.
    fn pump_in(&mut self, host: &mut VsockHost, now: Instant) {
        while !self.ended && !self.read_eof {
            if !self.flush_held() {
                // The short write armed the room hook.
                return;
            }
            let room = match &self.out {
                Some(out) if out.room() == 0 => {
                    out.want_room();
                    return;
                }
                Some(out) => out.room(),
                None => MAX_PAYLOAD,
            };
            match host.read(self.id, room.min(MAX_PAYLOAD), now) {
                Got::Bytes(b) => {
                    self.held = b;
                    self.held_at = 0;
                }
                Got::Wait => return,
                Got::Eof => {
                    self.read_eof = true;
                    if let Some(out) = self.out.take() {
                        out.end(PipeEnd::Eof);
                    }
                }
                Got::Reset(e) => return self.guest_reset(&e, host, now),
            }
        }
    }

    /// Writes what fits of the held bytes; true when none is left.
    fn flush_held(&mut self) -> bool {
        if self.held_at < self.held.len() {
            match &self.out {
                Some(out) => match out.try_write(&self.held[self.held_at..]) {
                    Ok(n) => self.held_at += n,
                    // The reader is gone: what comes is dropped.
                    Err(_) => {
                        self.out = None;
                        self.drop_held();
                    }
                },
                None => self.drop_held(),
            }
        }
        self.held_at >= self.held.len()
    }

    fn drop_held(&mut self) {
        self.held = Vec::new();
        self.held_at = 0;
    }

    /// The handle's bytes to the host as its credit allows, then the input's end.
    fn pump_out(&mut self, host: &mut VsockHost, now: Instant) {
        loop {
            if self.tx_at < self.tx.len() {
                match host.write(self.id, &self.tx[self.tx_at..], now) {
                    Ok(n) => self.tx_at += n,
                    Err(e) if e.code == VsockCode::Econnaborted => {
                        return self.kernel_exited(host);
                    }
                    Err(e) if e.code == VsockCode::Econnreset => {
                        return self.guest_reset(&e, host, now);
                    }
                    Err(e) => return self.stop_sending(&e),
                }
                if self.tx_at < self.tx.len() {
                    // Writable comes with the credit.
                    return;
                }
                self.tx = Vec::new();
                self.tx_at = 0;
            }
            if self.input_over || self.send_failed {
                return;
            }
            let Some(input) = &self.input else {
                return;
            };
            match input.try_read(MAX_PAYLOAD) {
                crate::stream::Read::Bytes(b) => {
                    self.tx = b;
                    self.tx_at = 0;
                }
                crate::stream::Read::Empty => return,
                // A failed end counts as the end, as a close's does.
                crate::stream::Read::End(_) => self.input_over = true,
            }
        }
    }

    /// The input's end goes as SHUTDOWN(SEND) after its bytes; both ways done (on a close: the
    /// input sent) ends the connection.
    fn settle(&mut self, host: &mut VsockHost, now: Instant) {
        // After the guest's end of file no read is left to meet a reset or the end.
        if self.read_eof
            && let Some(e) = host.reset_error(self.id)
        {
            return self.guest_reset(&e, host, now);
        }
        let sent = self.input_over;
        if sent && !self.closing && !self.write_shut {
            host.shutdown_write(self.id, now);
            self.write_shut = true;
        }
        let writing = !(sent || self.send_failed) && host.state(self.id) == ConnState::Established;
        if (self.read_eof || self.closing) && !writing {
            self.finish();
            host.close(self.id, now);
        }
    }

    /// The connection takes no more (`e` says why, as Node's EPIPE): the handle's writer hears
    /// of it.
    fn stop_sending(&mut self, e: &VsockError) {
        self.send_failed = true;
        if let Some(input) = &self.input {
            input.fail(io::ErrorKind::BrokenPipe, &format!("vsock: {}", e.message));
        }
        self.tx = Vec::new();
        self.tx_at = 0;
    }

    /// Both pipes fail with `kind` and `msg`: the reader after its bytes, the writer at once.
    fn fail_ends(&mut self, kind: io::ErrorKind, msg: &str) {
        if let Some(out) = self.out.take() {
            out.end(PipeEnd::Failed(kind, msg.to_string()));
        }
        if let Some(input) = &self.input {
            input.fail(kind, msg);
        }
    }

    /// The ends are done: the pipes end and what waits is dropped.
    fn finish(&mut self) {
        if self.ended {
            return;
        }
        self.ended = true;
        if let Some(out) = self.out.take() {
            out.end(PipeEnd::Eof);
        }
        self.input = None;
        self.drop_held();
        self.tx = Vec::new();
        self.tx_at = 0;
        self.hang_up_at = None;
    }

    /// The guest reset the connection, or the machine's end did.
    fn guest_reset(&mut self, e: &VsockError, host: &mut VsockHost, now: Instant) {
        if e.code == VsockCode::Econnaborted {
            return self.kernel_exited(host);
        }
        self.fail_ends(
            io::ErrorKind::ConnectionReset,
            &format!("vsock: {}", e.message),
        );
        self.finish();
        host.close(self.id, now);
    }

    /// An RST by the host; both pipes fail with `ConnectionReset`.
    fn reset(&mut self, host: &mut VsockHost, now: Instant) {
        if self.ended {
            return;
        }
        self.fail_ends(
            io::ErrorKind::ConnectionReset,
            "vsock: the connection was reset",
        );
        self.finish();
        host.reset(self.id, now);
        self.release_if_closed(host);
    }

    /// The machine ended: both pipes fail with ECONNABORTED and the connection is let go.
    fn kernel_exited(&mut self, host: &mut VsockHost) {
        if let Some((done, _)) = self.connecting.take() {
            done.complete(Err(kernel_exited_error()));
        }
        if !self.ended {
            self.fail_ends(io::ErrorKind::ConnectionAborted, exited_text());
            self.finish();
        }
        if !self.released {
            host.release(self.id);
            self.released = true;
        }
        if let Some(c) = self.closed.take() {
            c.complete(VsockClose::Reset);
        }
    }

    fn command(&mut self, cmd: Cmd, host: &mut VsockHost, now: Instant) {
        match cmd {
            Cmd::Reset => self.reset(host, now),
            Cmd::Close if !self.ended && !self.closing => {
                self.closing = true;
                self.drop_held();
                if let Some(out) = self.out.take() {
                    out.end(PipeEnd::Eof);
                }
                if let Some(input) = &self.input {
                    input.fail(io::ErrorKind::BrokenPipe, "vsock: the stream was closed");
                }
                self.hang_up_at = now.checked_add(CLOSE_WAIT);
            }
            Cmd::ShutRead if !self.ended && !self.read_eof && !self.closing => {
                self.read_eof = true;
                self.drop_held();
                if let Some(out) = self.out.take() {
                    out.end(PipeEnd::Eof);
                }
                host.stop_reading(self.id, now);
            }
            _ => {}
        }
        self.pump(host, now);
    }

    /// A close still sending at CLOSE_WAIT is hung up: reset.
    fn on_timer(&mut self, host: &mut VsockHost, now: Instant) {
        if !self.ended && self.hang_up_at.is_some_and(|t| now >= t) {
            self.finish();
            host.reset(self.id, now);
        }
        self.release_if_closed(host);
    }

    /// An ended connection lets its record go once the host has closed it; `closed` says how.
    fn release_if_closed(&mut self, host: &mut VsockHost) {
        if !self.ended || self.released || host.state(self.id) != ConnState::Closed {
            return;
        }
        let how = if host.reset_error(self.id).is_some() {
            VsockClose::Reset
        } else {
            VsockClose::Closed
        };
        host.release(self.id);
        self.released = true;
        if let Some(c) = self.closed.take() {
            c.complete(how);
        }
    }
}

/// The raw listeners and connections of one loop.
#[derive(Default)]
pub(crate) struct RawConns {
    conns: HashMap<SessionKey, RawConn>,
    by_conn: HashMap<ConnId, SessionKey>,
    listeners: HashMap<ListenerId, Listener>,
    by_port: HashMap<u32, ListenerId>,
    next_listener: u64,
}

impl RawConns {
    /// Listens for `accept`, or for `sink` when there is one. The host's listen came first.
    pub(crate) fn add_listener(&mut self, port: u32, sink: Option<ConnSink>) -> ListenerId {
        self.next_listener += 1;
        let id = ListenerId(self.next_listener);
        let kind = match sink {
            Some(s) => Kind::Sink(Some(s)),
            None => Kind::Accept {
                waiters: VecDeque::new(),
                held: VecDeque::new(),
            },
        };
        self.listeners.insert(id, Listener { port, kind });
        self.by_port.insert(port, id);
        id
    }

    /// Whether a raw listener or a sink has `port`.
    pub(crate) fn owns_port(&self, port: u32) -> bool {
        self.by_port.contains_key(&port)
    }

    pub(crate) fn has(&self, key: SessionKey) -> bool {
        self.conns.contains_key(&key)
    }

    /// Whether the host connection `id` is one of the raw connections.
    pub(crate) fn owns(&self, id: ConnId) -> bool {
        self.by_conn.contains_key(&id)
    }

    /// An event of a raw connection.
    pub(crate) fn on_event(&mut self, ev: &Event, host: &mut VsockHost, now: Instant) {
        let (Event::Established(id)
        | Event::ConnectFailed(id, _)
        | Event::Readable(id)
        | Event::Writable(id)
        | Event::Closed(id)) = ev
        else {
            return;
        };
        let Some(&key) = self.by_conn.get(id) else {
            return;
        };
        if let Some(c) = self.conns.get_mut(&key) {
            c.on_event(ev, host, now);
        }
        self.reap(key);
    }

    /// The connection `key` pumps; the handle's pipes moved.
    pub(crate) fn pump(&mut self, key: SessionKey, host: &mut VsockHost, now: Instant) {
        if let Some(c) = self.conns.get_mut(&key) {
            c.pump(host, now);
        }
        self.reap(key);
    }

    /// A command of the handle to its connection.
    pub(crate) fn command(
        &mut self,
        key: SessionKey,
        cmd: Cmd,
        host: &mut VsockHost,
        now: Instant,
    ) {
        if let Some(c) = self.conns.get_mut(&key) {
            c.command(cmd, host, now);
        }
        self.reap(key);
    }

    /// Forgets a connection that is over.
    fn reap(&mut self, key: SessionKey) {
        if self.conns.get(&key).is_some_and(RawConn::is_over)
            && let Some(c) = self.conns.remove(&key)
        {
            self.by_conn.remove(&c.id);
        }
    }

    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        self.conns.values().filter_map(|c| c.hang_up_at).min()
    }

    /// The connections whose hang-up time has come.
    pub(crate) fn on_timers(&mut self, host: &mut VsockHost, now: Instant) {
        let due: Vec<SessionKey> = self
            .conns
            .iter()
            .filter(|(_, c)| c.hang_up_at.is_some_and(|t| now >= t))
            .map(|(&k, _)| k)
            .collect();
        for key in due {
            if let Some(c) = self.conns.get_mut(&key) {
                c.on_timer(host, now);
            }
            self.reap(key);
        }
    }

    /// Takes the host connection `id` as a raw connection of the handle ends it returns.
    fn adopt(&mut self, id: ConnId, host: &mut VsockHost, api: &ChanApi, now: Instant) -> RawParts {
        let key = api.next_key();
        let ports = host.ports(id).unwrap_or((0, 0));
        let (conn, parts) = RawConn::new(key, id, ports, api);
        self.by_conn.insert(id, key);
        self.conns.insert(key, conn);
        // Bytes and an end of file may have come before the accept.
        self.pump(key, host, now);
        parts
    }

    /// Starts a connect to the guest's `port`; `done` gets the handle ends once it is established.
    pub(crate) fn connect(
        &mut self,
        port: u32,
        timeout: Duration,
        done: Completer<Result<RawParts, VsockError>>,
        host: &mut VsockHost,
        api: &ChanApi,
        now: Instant,
    ) {
        let id = match host.connect(port, timeout, now) {
            Ok(id) => id,
            Err(e) => {
                let _ = done.offer(Err(e));
                return;
            }
        };
        let key = api.next_key();
        let ports = host.ports(id).unwrap_or((0, port));
        let (mut conn, parts) = RawConn::new(key, id, ports, api);
        conn.connecting = Some((done, parts));
        self.by_conn.insert(id, key);
        self.conns.insert(key, conn);
    }

    /// Connections that wait on `port` go to the listener's sink, or to its accepts.
    pub(crate) fn incoming(
        &mut self,
        port: u32,
        host: &mut VsockHost,
        api: &ChanApi,
        now: Instant,
    ) {
        let Some(&lid) = self.by_port.get(&port) else {
            return;
        };
        let sink = match self.listeners.get_mut(&lid).map(|l| &mut l.kind) {
            Some(Kind::Sink(s)) => s.take(),
            _ => return self.serve_accepts(lid, host, api, now),
        };
        let Some(mut sink) = sink else {
            return;
        };
        while let Some(id) = host.accept(port) {
            sink(self.adopt(id, host, api, now));
        }
        if let Some(Listener {
            kind: Kind::Sink(slot),
            ..
        }) = self.listeners.get_mut(&lid)
        {
            *slot = Some(sink);
        }
    }

    /// An accept: served now when a connection waits, else it waits for an `Incoming`.
    pub(crate) fn accept(
        &mut self,
        lid: ListenerId,
        done: Completer<Option<RawParts>>,
        host: &mut VsockHost,
        api: &ChanApi,
        now: Instant,
    ) {
        match self.listeners.get_mut(&lid).map(|l| &mut l.kind) {
            Some(Kind::Accept { waiters, .. }) => {
                // The accepts that gave up are not waiting any more.
                waiters.retain(|w| !w.is_cancelled());
                waiters.push_back(done);
            }
            _ => {
                let _ = done.offer(None);
                return;
            }
        }
        self.serve_accepts(lid, host, api, now);
    }

    /// Hands connections to the accepts that wait: the one a cancelled accept gave back first.
    fn serve_accepts(
        &mut self,
        lid: ListenerId,
        host: &mut VsockHost,
        api: &ChanApi,
        now: Instant,
    ) {
        loop {
            let Some(Listener {
                port,
                kind: Kind::Accept { waiters, held },
            }) = self.listeners.get_mut(&lid)
            else {
                return;
            };
            waiters.retain(|w| !w.is_cancelled());
            if waiters.is_empty() {
                return;
            }
            let port = *port;
            let parts = match held.pop_front() {
                Some(p) => p,
                None => match host.accept(port) {
                    Some(id) => self.adopt(id, host, api, now),
                    None => return,
                },
            };
            let Some(Listener {
                kind: Kind::Accept { waiters, held },
                ..
            }) = self.listeners.get_mut(&lid)
            else {
                return;
            };
            let Some(w) = waiters.pop_front() else {
                held.push_front(parts);
                return;
            };
            if let Err(Some(back)) = w.offer(Some(parts)) {
                // It gave up as the connection came: the connection stays first in line.
                held.push_front(back);
            }
        }
    }

    /// Stops listening: the waiting accepts end with None, and the connections not accepted yet
    /// are reset.
    pub(crate) fn remove_listener(&mut self, lid: ListenerId, host: &mut VsockHost, now: Instant) {
        let Some(l) = self.listeners.remove(&lid) else {
            return;
        };
        self.by_port.remove(&l.port);
        host.unlisten(l.port);
        if let Kind::Accept { waiters, held } = l.kind {
            for w in waiters {
                let _ = w.offer(None);
            }
            for parts in held {
                self.command(parts.key, Cmd::Reset, host, now);
            }
        }
    }

    /// The machine ended: connections fail with ECONNABORTED, accepts end with None.
    pub(crate) fn kernel_exited(&mut self, host: &mut VsockHost) {
        for (_, mut c) in std::mem::take(&mut self.conns) {
            c.kernel_exited(host);
        }
        self.by_conn.clear();
        for (_, l) in std::mem::take(&mut self.listeners) {
            if let Kind::Accept { waiters, .. } = l.kind {
                for w in waiters {
                    let _ = w.offer(None);
                }
            }
        }
        self.by_port.clear();
    }
}
