// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Port forwards: TCP listeners and their connections on the channel loop. Each connection is a
//! CONNECT session whose two handle-side pipe ends stay here, so it costs no thread.

use std::collections::{HashMap, HashSet};
use std::io::{self, ErrorKind, Read as _, Write as _};
use std::net::{Shutdown, SocketAddr};
use std::os::fd::AsRawFd;
use std::sync::Arc;
use std::time::{Duration, Instant};

use mio::event::Event;
use mio::net::{TcpListener, TcpStream};
use mio::{Interest, Registry, Token};

use crate::chanloop::SessionKey;
use crate::disk::Log;
use crate::limits::ChannelLimits;
use crate::netstack::escape;
use crate::stream::{Lost, PipeEnd, PipeRx, PipeTx, Read, Waiter, WakeFn, pipe};
use crate::tty::{Cmd, Ends, OPEN_TIMEOUT, OpenSpec, Opening, SessionError, Sink, TTY_PORT};
use crate::vsock::ForwardSpec;

/// The most one socket read takes, and the guest's chunk that waits for the socket.
const CHUNK: usize = 65_536;
/// After an accept error (EMFILE) the listener tries again this often: no new event may come.
const ACCEPT_RETRY: Duration = Duration::from_millis(100);

/// The loop's `mark`: a pipe of this session moved.
pub(crate) type MarkFn = Arc<dyn Fn(SessionKey) + Send + Sync>;
/// Starts an accepted connection's CONNECT session: its key.
pub(crate) type OpenFn<'a> = dyn FnMut(OpenSpec, Ends) -> SessionKey + 'a;

/// A forward's name on the loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct ForwardId(pub u32);

impl ForwardId {
    /// Its listener's token: even and above 0, which is the waker's.
    fn token(self) -> Token {
        Token((self.0 as usize) << 1)
    }
}

/// The token of the `n`th connection: odd.
fn conn_token(n: usize) -> Token {
    Token(n << 1 | 1)
}

struct Listener {
    sock: TcpListener,
    guest_port: u16,
    /// Its connections that are open.
    conns: usize,
    /// The cap's line went out.
    capped: bool,
    /// An accept error's line went out.
    failed: bool,
    /// When to accept again after an error.
    retry_at: Option<Instant>,
}

/// One forwarded connection: its socket and its CONNECT session's two pipe ends.
struct Conn {
    sock: TcpStream,
    listener: Token,
    guest_port: u16,
    key: SessionKey,
    /// Until OPENED: the open's result.
    opening: Option<Waiter<Result<Opening, SessionError>>>,
    /// The client's bytes to the guest; None after the client's end of file.
    to_guest: Option<PipeTx>,
    from_guest: PipeRx,
    /// The guest's chunk that the socket has not taken all of, and how much it took.
    held: Vec<u8>,
    held_at: usize,
    /// The client sent a byte.
    spoke: bool,
    /// The guest's end of file shut the socket's writing side.
    write_done: bool,
}

/// What a connection's pump left.
enum Step {
    Open,
    /// Both ways ended: the socket closes.
    Done,
    /// The socket and the session are reset, with this log line if any.
    Reset(Option<String>),
}

impl Conn {
    /// Moves what can move, the guest's way first.
    fn pump(&mut self, buf: &mut [u8]) -> Step {
        if let Some(w) = &self.opening {
            match w.peek() {
                None => {}
                Some(Ok(Ok(_))) => self.opening = None,
                Some(Ok(Err(e))) => {
                    let why = escape(e.message.as_bytes());
                    let line = format!("[host] forward to guest port {}: {why}", self.guest_port);
                    return Step::Reset(Some(line));
                }
                Some(Err(Lost)) => return Step::Reset(None),
            }
        }
        if !self.guest_to_client() || !self.client_to_guest(buf) {
            return Step::Reset(None);
        }
        if self.write_done && self.to_guest.is_none() {
            Step::Done
        } else {
            Step::Open
        }
    }

    /// The guest's bytes to the socket a chunk at a time, its end of file as the socket's
    /// half-close; false when the socket or the guest's side failed.
    fn guest_to_client(&mut self) -> bool {
        while !self.write_done {
            if self.held_at < self.held.len() {
                match self.sock.write(&self.held[self.held_at..]) {
                    Ok(0) => return false,
                    Ok(n) => self.held_at += n,
                    Err(e) if e.kind() == ErrorKind::WouldBlock => return true,
                    Err(e) if e.kind() == ErrorKind::Interrupted => {}
                    Err(_) => return false,
                }
                continue;
            }
            match self.from_guest.try_read(CHUNK) {
                Read::Bytes(b) => (self.held, self.held_at) = (b, 0),
                Read::Empty => {
                    // An idle connection keeps no chunk.
                    (self.held, self.held_at) = (Vec::new(), 0);
                    return true;
                }
                Read::End(PipeEnd::Eof) => {
                    self.write_done = true;
                    return self.sock.shutdown(Shutdown::Write).is_ok();
                }
                Read::End(PipeEnd::Failed(..)) => return false,
            }
        }
        true
    }

    /// The client's bytes to the guest while their pipe has room, at most that many; false
    /// when the client failed or left before the guest answered.
    fn client_to_guest(&mut self, buf: &mut [u8]) -> bool {
        while let Some(tx) = &self.to_guest {
            let room = tx.room();
            if room == 0 {
                tx.want_room();
                return true;
            }
            let max = room.min(buf.len());
            match self.sock.read(&mut buf[..max]) {
                // An end before OPENED without a byte is a client that went, not a half-close.
                Ok(0) if self.opening.is_some() && !self.spoke => return false,
                Ok(0) => {
                    tx.end(PipeEnd::Eof);
                    self.to_guest = None;
                }
                Ok(n) => match tx.try_write(&buf[..n]) {
                    Ok(m) if m == n => self.spoke = true,
                    // The session reads its input no more.
                    _ => return false,
                },
                Err(e) if e.kind() == ErrorKind::WouldBlock => return true,
                Err(e) if e.kind() == ErrorKind::Interrupted => {}
                Err(_) => return false,
            }
        }
        true
    }
}

/// The forwards of one loop: listeners and their connections, on the loop's poll.
pub(crate) struct Forwards {
    registry: Registry,
    listeners: HashMap<Token, Listener>,
    conns: HashMap<Token, Conn>,
    /// The connection of each session.
    by_key: HashMap<SessionKey, Token>,
    /// Connections to pump: their socket had an event or a pipe of theirs moved.
    dirty: HashSet<Token>,
    next_id: u32,
    next_conn: usize,
    /// Connections per forward.
    cap: usize,
    pipe: usize,
    log: Log,
    mark: MarkFn,
    buf: Vec<u8>,
    /// Accepts that fail with EMFILE before the socket is asked.
    #[cfg(test)]
    fail_accepts: usize,
}

impl Forwards {
    /// `limits` as the loop clamped them; the pipe hooks call `mark` with their session's key.
    pub(crate) fn new(
        registry: Registry,
        limits: &ChannelLimits,
        log: Log,
        mark: MarkFn,
    ) -> Forwards {
        Forwards {
            registry,
            listeners: HashMap::new(),
            conns: HashMap::new(),
            by_key: HashMap::new(),
            dirty: HashSet::new(),
            next_id: 0,
            next_conn: 0,
            cap: limits.forward_conns,
            pipe: limits.pipe,
            log,
            mark,
            buf: vec![0; CHUNK],
            #[cfg(test)]
            fail_accepts: 0,
        }
    }

    /// Binds and listens now; the address has the port it picked. Guest port 0 is
    /// `InvalidInput`.
    pub(crate) fn listen(&mut self, spec: &ForwardSpec) -> io::Result<(ForwardId, SocketAddr)> {
        connect_spec(spec.guest_port)?;
        let mut sock = TcpListener::bind(spec.host)?;
        let addr = sock.local_addr()?;
        let next = self.next_id.checked_add(1);
        self.next_id = next.ok_or_else(|| io::Error::other("no forward ids left"))?;
        let id = ForwardId(self.next_id);
        self.registry
            .register(&mut sock, id.token(), Interest::READABLE)?;
        let l = Listener {
            sock,
            guest_port: spec.guest_port,
            conns: 0,
            capped: false,
            failed: false,
            retry_at: None,
        };
        self.listeners.insert(id.token(), l);
        Ok((id, addr))
    }

    /// Stops accepting; its connections go on.
    pub(crate) fn unlisten(&mut self, id: ForwardId) {
        if let Some(mut l) = self.listeners.remove(&id.token()) {
            let _ = self.registry.deregister(&mut l.sock);
        }
    }

    /// A socket event: a listener accepts, and `open` starts each connection's CONNECT session;
    /// a connection is pumped at the next `pump`.
    pub(crate) fn ready(&mut self, ev: &Event, now: Instant, open: &mut OpenFn<'_>) {
        let t = ev.token();
        if self.conns.contains_key(&t) {
            self.dirty.insert(t);
        } else if self.listeners.contains_key(&t) {
            self.accept(t, now, open);
        }
    }

    /// The earliest retry of a listener whose accept failed.
    pub(crate) fn next_deadline(&self) -> Option<Instant> {
        self.listeners.values().filter_map(|l| l.retry_at).min()
    }

    /// The listeners whose retry has come accept again.
    pub(crate) fn on_timer(&mut self, now: Instant, open: &mut OpenFn<'_>) {
        let due: Vec<Token> = self
            .listeners
            .iter()
            .filter(|(_, l)| l.retry_at.is_some_and(|at| at <= now))
            .map(|(&t, _)| t)
            .collect();
        for t in due {
            self.accept(t, now, open);
        }
    }

    /// Takes every connection that waits on the listener `t`; one past the cap is reset.
    fn accept(&mut self, t: Token, now: Instant, open: &mut OpenFn<'_>) {
        while let Some(l) = self.listeners.get_mut(&t) {
            #[cfg(test)]
            let fault = self.fail_accepts.checked_sub(1).map(|n| {
                self.fail_accepts = n;
                io::Error::from_raw_os_error(libc::EMFILE)
            });
            #[cfg(not(test))]
            let fault = None;
            let accepted = match fault {
                Some(e) => Err(e),
                None => l.sock.accept(),
            };
            let mut sock = match accepted {
                Ok((sock, _)) => sock,
                Err(e)
                    if matches!(
                        e.kind(),
                        ErrorKind::Interrupted | ErrorKind::ConnectionAborted
                    ) =>
                {
                    continue;
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    l.retry_at = None;
                    return;
                }
                // EMFILE: the clients waiting now may raise no new event.
                Err(e) => {
                    if !std::mem::replace(&mut l.failed, true) {
                        let g = l.guest_port;
                        (self.log)(&format!("[host] forward to guest port {g}: accept: {e}"));
                    }
                    l.retry_at = now.checked_add(ACCEPT_RETRY);
                    return;
                }
            };
            if l.conns >= self.cap {
                if !std::mem::replace(&mut l.capped, true) {
                    let (g, n) = (l.guest_port, self.cap);
                    (self.log)(&format!(
                        "[host] forward to guest port {g}: more than {n} connections; \
                         resetting new ones"
                    ));
                }
                reset(sock);
                continue;
            }
            let ct = conn_token(self.next_conn);
            let both = Interest::READABLE | Interest::WRITABLE;
            // `listen` checked the port.
            let Ok(spec) = connect_spec(l.guest_port) else {
                reset(sock);
                continue;
            };
            if self.registry.register(&mut sock, ct, both).is_err() {
                reset(sock);
                continue;
            }
            self.next_conn += 1;
            let (out, from_guest) = pipe(self.pipe);
            let (ends, side) = Ends::streams(self.pipe, Sink::Pipe(out), Sink::Discard);
            let key = open(spec, ends);
            let mark = self.mark.clone();
            let hook: WakeFn = Arc::new(move || mark(key));
            side.input.on_room(hook.clone());
            from_guest.on_data(hook);
            l.conns += 1;
            let c = Conn {
                sock,
                listener: t,
                guest_port: l.guest_port,
                key,
                opening: Some(side.opened),
                to_guest: Some(side.input),
                from_guest,
                held: Vec::new(),
                held_at: 0,
                spoke: false,
                write_done: false,
            };
            self.conns.insert(ct, c);
            self.by_key.insert(key, ct);
            // What the session did before the hooks were set is seen at the first pump.
            self.dirty.insert(ct);
        }
    }

    /// A pipe of `key`'s session moved: its connection is pumped at the next `pump`.
    pub(crate) fn mark(&mut self, key: SessionKey) {
        if let Some(&t) = self.by_key.get(&key) {
            self.dirty.insert(t);
        }
    }

    /// Moves bytes between the sockets and the pipes of the connections that moved, and ends
    /// what ended; `cmd` gets the reset of each session whose connection is reset.
    pub(crate) fn pump(&mut self, cmd: &mut dyn FnMut(SessionKey, Cmd)) {
        for t in std::mem::take(&mut self.dirty) {
            let Some(c) = self.conns.get_mut(&t) else {
                continue;
            };
            match c.pump(&mut self.buf) {
                Step::Open => {}
                Step::Done => drop(self.remove(t)),
                Step::Reset(line) => {
                    if let Some(line) = line {
                        (self.log)(&line);
                    }
                    if let Some(c) = self.remove(t) {
                        cmd(c.key, Cmd::Reset);
                        reset(c.sock);
                    }
                }
            }
        }
    }

    /// Forgets the connection `t`: its socket leaves the poll and its forward's count.
    fn remove(&mut self, t: Token) -> Option<Conn> {
        let mut c = self.conns.remove(&t)?;
        self.by_key.remove(&c.key);
        if let Some(l) = self.listeners.get_mut(&c.listener) {
            l.conns -= 1;
        }
        let _ = self.registry.deregister(&mut c.sock);
        Some(c)
    }

    /// Resets every connection's socket and closes every listener.
    pub(crate) fn shut(&mut self) {
        for (_, mut c) in self.conns.drain() {
            let _ = self.registry.deregister(&mut c.sock);
            reset(c.sock);
        }
        for (_, mut l) in self.listeners.drain() {
            let _ = self.registry.deregister(&mut l.sock);
        }
        self.by_key.clear();
        self.dirty.clear();
    }

    /// The next `n` accepts fail with EMFILE.
    #[cfg(test)]
    pub(crate) fn fail_accepts(&mut self, n: usize) {
        self.fail_accepts = n;
    }

    /// Listeners and connections.
    #[cfg(test)]
    pub(crate) fn sockets(&self) -> usize {
        self.listeners.len() + self.conns.len()
    }

    /// Each connection's bytes in its pipe to the guest and in its pipe from the guest.
    #[cfg(test)]
    pub(crate) fn pipe_lens(&self) -> Vec<(usize, usize)> {
        let to = |c: &Conn| c.to_guest.as_ref().map_or(0, PipeTx::len);
        self.conns
            .values()
            .map(|c| (to(c), c.from_guest.len()))
            .collect()
    }
}

/// The CONNECT session of a connection to `guest_port`: kwtty's port, 30 s to open. Port 0 is
/// `InvalidInput`.
pub(crate) fn connect_spec(guest_port: u16) -> io::Result<OpenSpec> {
    OpenSpec::connect(guest_port, TTY_PORT, OPEN_TIMEOUT)
        .map_err(|e| io::Error::new(ErrorKind::InvalidInput, e))
}

/// Closes `sock` with an RST.
fn reset(sock: TcpStream) {
    let _ = linger_zero(&sock);
}

/// SO_LINGER 0: a close of the socket sends an RST.
fn linger_zero(s: &impl AsRawFd) -> io::Result<()> {
    let l = libc::linger {
        l_onoff: 1,
        l_linger: 0,
    };
    let len = std::mem::size_of::<libc::linger>() as libc::socklen_t;
    // SAFETY: `l` is a valid `linger` of `len` bytes that outlives the call; the fd is open.
    let r = unsafe {
        libc::setsockopt(
            s.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_LINGER,
            (&raw const l).cast(),
            len,
        )
    };
    if r == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

#[cfg(test)]
mod tests {
    use std::io::{ErrorKind, Read, Write};
    use std::net::{Shutdown, TcpListener as StdListener, TcpStream as StdStream};
    use std::thread;
    use std::time::{Duration, Instant};

    use super::*;
    use crate::chanloop::Request;
    use crate::limits::ChannelLimits;
    use crate::tty::{O_CONNECT, O_CRITICAL};
    use crate::ttytest::{FakeKwtty, Prog};
    use crate::vsockhost::{OP_RST, OP_SHUTDOWN, SHUT_SEND};
    use crate::vsocktest::{LoopRig, local};

    const SEC: Duration = Duration::from_secs(1);
    /// The most a test waits for a condition; it goes on as soon as the condition holds.
    const BOUND: Duration = Duration::from_secs(10);

    /// A loop whose guest runs `prog` in every session, and a forward of a free port to
    /// `guest_port`.
    fn forwarded(
        limits: ChannelLimits,
        guest_port: u16,
        prog: impl Fn() -> Prog + Send + 'static,
    ) -> (LoopRig, ForwardId, SocketAddr) {
        let mut r = LoopRig::with_guest(limits, FakeKwtty::new(Box::new(move |_| prog())));
        let spec = ForwardSpec {
            host: local(0),
            guest_port,
        };
        let (id, addr) = r.lp.forward(&spec).expect("a forward");
        (r, id, addr)
    }

    /// A client of `addr` whose reads never hold the loop's thread.
    fn client(addr: SocketAddr) -> StdStream {
        let c = StdStream::connect(addr).expect("connected");
        c.set_nonblocking(true).unwrap();
        c
    }

    /// Turns the loop until `c` has given `n` bytes or more, its end of file, or an error.
    fn read_from(r: &mut LoopRig, c: &mut StdStream, n: usize) -> io::Result<Vec<u8>> {
        let (mut got, mut failed, mut buf) = (Vec::new(), None, [0; 4096]);
        let mut take = |_: &mut LoopRig| loop {
            match c.read(&mut buf) {
                Ok(0) => return true,
                Ok(k) => {
                    got.extend_from_slice(&buf[..k]);
                    if got.len() >= n {
                        return true;
                    }
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => return false,
                Err(e) => {
                    failed = Some(e);
                    return true;
                }
            }
        };
        r.turn_until(&mut take, 5 * SEC);
        failed.map_or(Ok(got), Err)
    }

    /// `bytes` to the guest's echo and back.
    fn echoed(r: &mut LoopRig, c: &mut StdStream, bytes: &[u8]) {
        c.write_all(bytes).unwrap();
        assert_eq!(read_from(r, c, bytes.len()).unwrap(), bytes);
    }

    fn reset_kind(r: &mut LoopRig, c: &mut StdStream) -> ErrorKind {
        read_from(r, c, 1).expect_err("a reset").kind()
    }

    /// Only the listener is left, with no session and no vsock connection.
    fn only_the_listener(r: &mut LoopRig) -> bool {
        r.lp.forwards().sockets() == 1 && r.lp.sessions() == 0 && r.lp.host.conn_count() == 0
    }

    fn rsts(r: &mut LoopRig) -> usize {
        r.kw().closes.iter().filter(|c| c.0 == OP_RST).count()
    }

    #[test]
    fn a_forwarded_connection_carries_bytes_both_ways() {
        let (mut r, _, addr) = forwarded(ChannelLimits::closed(), 80, || Prog::Tcp(b"hi".into()));
        let mut c = client(addr);
        assert_eq!(read_from(&mut r, &mut c, 2).unwrap(), b"hi");
        echoed(&mut r, &mut c, b"ping");
        // Node's CONNECT: size 0x0 and only the critical port.
        let open = r.kw().opens[0].clone();
        let connect = vec![(O_CONNECT | O_CRITICAL, 80u16.to_le_bytes().to_vec())];
        assert_eq!(
            (open.size.cols, open.size.rows, open.options),
            (0, 0, connect)
        );
        c.shutdown(Shutdown::Write).unwrap();
        // The fake half-closes after the host: the guest's end of file is the client's.
        assert_eq!(read_from(&mut r, &mut c, 1).unwrap(), b"");
        assert!(r.kw().closes.contains(&(OP_SHUTDOWN, SHUT_SEND)));
        // Both ways done: the socket, the session and its connection go.
        r.turn_until(only_the_listener, BOUND);
        assert!(r.lines.lock().unwrap().is_empty());
    }

    #[test]
    fn a_listener_whose_accept_failed_tries_again_and_logs_once() {
        let (mut r, _, addr) = forwarded(ChannelLimits::closed(), 80, || Prog::Tcp(b"hi".into()));
        r.lp.forwards_mut().fail_accepts(3);
        let mut c = client(addr);
        // No second client comes to raise another event.
        assert_eq!(read_from(&mut r, &mut c, 2).unwrap(), b"hi");
        let want = "[host] forward to guest port 80: accept: Too many open files (os error 24)";
        assert_eq!(*r.lines.lock().unwrap(), [want]);
    }

    #[test]
    fn the_guests_half_close_comes_first_and_the_client_still_writes() {
        let (mut r, _, addr) = forwarded(ChannelLimits::closed(), 80, || Prog::Say(b"hi".into()));
        let mut c = client(addr);
        assert_eq!(read_from(&mut r, &mut c, usize::MAX).unwrap(), b"hi");
        c.write_all(b"more").unwrap();
        r.turn_until(|r| r.kw().drained == 4, BOUND);
        c.shutdown(Shutdown::Write).unwrap();
        r.turn_until(only_the_listener, BOUND);
    }

    #[test]
    fn a_connection_stalled_by_a_full_pipe_goes_on_from_its_room_hook() {
        // The pipe holds no whole number of chunks, so its room cuts a read short.
        let limits = ChannelLimits {
            pipe: 150_000,
            vsock_buffer: 0,
            ..ChannelLimits::closed()
        };
        let (mut r, _, addr) = forwarded(limits, 80, || Prog::Drain);
        let pipe = r.api.limits().pipe;
        let total = pipe + 65_536;
        let mut c = StdStream::connect(addr).unwrap();
        // It stays open and idle after its bytes: no socket event wakes the forward again.
        let writer = thread::spawn(move || c.write_all(&vec![7; total]).map(|()| c));
        // The guest takes nothing yet: the forward fills the pipe and stops reading.
        let end = Instant::now() + 5 * SEC;
        while !(writer.is_finished() && r.lp.forwards().pipe_lens() == [(pipe, 0)]) {
            assert!(Instant::now() < end, "{:?}", r.lp.forwards().pipe_lens());
            r.lp.turn(Some(Duration::from_millis(2)));
        }
        let _client = writer.join().unwrap().expect("all written");
        r.turn_until(|r| r.kw().drained == total, 5 * SEC);
    }

    #[test]
    fn a_half_close_before_the_guest_answers_still_passes_through() {
        let (mut r, _, addr) = forwarded(ChannelLimits::closed(), 80, || Prog::Tcp(b"hi".into()));
        let mut c = client(addr);
        // Before the loop turns: the forward reads the bytes and the end before OPENED.
        c.write_all(b"ping").unwrap();
        c.shutdown(Shutdown::Write).unwrap();
        assert_eq!(read_from(&mut r, &mut c, usize::MAX).unwrap(), b"hiping");
        r.turn_until(only_the_listener, BOUND);
    }

    #[test]
    fn one_megabyte_each_way_holds_within_the_pipes() {
        let limits = ChannelLimits::closed();
        let (mut r, _, addr) = forwarded(limits.clone(), 80, || Prog::Tcp(Vec::new()));
        let data: Vec<u8> = (0..1 << 20).map(|i| (i % 251) as u8).collect();
        let mut wr = StdStream::connect(addr).unwrap();
        let mut rd = wr.try_clone().unwrap();
        rd.set_read_timeout(Some(20 * SEC)).unwrap();
        let sent = data.clone();
        let writer = thread::spawn(move || {
            wr.write_all(&sent).unwrap();
            wr.shutdown(Shutdown::Write).unwrap();
        });
        // 16 KiB at most per read and 1 ms after each: the pipes fill behind it.
        let reader = thread::spawn(move || {
            let (mut got, mut buf) = (Vec::new(), vec![0; 16_384]);
            loop {
                match rd.read(&mut buf).expect("the echo") {
                    0 => return got,
                    n => got.extend_from_slice(&buf[..n]),
                }
                thread::sleep(Duration::from_millis(1));
            }
        });
        let mut most = 0;
        let mut sample = |r: &mut LoopRig| {
            for (to, from) in r.lp.forwards().pipe_lens() {
                most = most.max(to).max(from);
            }
            reader.is_finished()
        };
        r.turn_until(&mut sample, 60 * SEC);
        writer.join().unwrap();
        let got = reader.join().unwrap();
        assert!(got == data, "{} bytes came back, not equal", got.len());
        assert!(most > 0 && most <= limits.pipe, "{most}");
        r.turn_until(only_the_listener, BOUND);
    }

    #[test]
    fn a_failed_connect_logs_and_resets_the_client() {
        let refuse = || Prog::Refuse("ECONNREFUSED: 127.0.0.1:81".into());
        let (mut r, _, addr) = forwarded(ChannelLimits::closed(), 81, refuse);
        let mut c = client(addr);
        assert_eq!(reset_kind(&mut r, &mut c), ErrorKind::ConnectionReset);
        let want = "[host] forward to guest port 81: kwtty: ECONNREFUSED: 127.0.0.1:81";
        assert_eq!(*r.lines.lock().unwrap(), [want]);
        r.turn_until(only_the_listener, BOUND);
        // The guest's text is escaped.
        let (mut r, _, addr) = forwarded(ChannelLimits::closed(), 82, || {
            Prog::Refuse("no\x1b[2Jway".into())
        });
        let mut c = client(addr);
        assert_eq!(reset_kind(&mut r, &mut c), ErrorKind::ConnectionReset);
        let want = "[host] forward to guest port 82: kwtty: no\\x1b[2Jway";
        assert_eq!(*r.lines.lock().unwrap(), [want]);
    }

    #[test]
    fn resets_pass_through_both_ways() {
        let (mut r, _, addr) = forwarded(ChannelLimits::closed(), 80, || Prog::Echo);
        let mut c = client(addr);
        echoed(&mut r, &mut c, b"x");
        for p in r.kw().reset_all() {
            assert!(r.guest(p));
        }
        assert_eq!(reset_kind(&mut r, &mut c), ErrorKind::ConnectionReset);
        r.turn_until(only_the_listener, BOUND);
        // A client that leaves with a reset: the guest gets an RST and the session goes.
        let mut c = client(addr);
        echoed(&mut r, &mut c, b"y");
        let before = rsts(&mut r);
        linger_zero(&c).unwrap();
        drop(c);
        r.turn_until(|r| rsts(r) == before + 1 && only_the_listener(r), BOUND);
        assert!(r.lines.lock().unwrap().is_empty());
    }

    #[test]
    fn a_client_that_leaves_before_the_guest_answers_leaves_nothing_behind() {
        // Both batches below are taken in one accept, before the first is seen to have left.
        let limits = ChannelLimits {
            forward_conns: 100,
            ..ChannelLimits::closed()
        };
        // A guest that never answers OPEN, then a kwtty that is never up.
        for refuse in [false, true] {
            let (mut r, _, addr) = forwarded(limits.clone(), 80, || Prog::Mute);
            if refuse {
                r.kw().refuse_next(usize::MAX);
            }
            // Fifty that close before the loop accepts them, then fifty that close once the guest
            // has their REQUESTs; connections are accepted in order.
            for _ in 0..50 {
                drop(StdStream::connect(addr).unwrap());
            }
            let held: Vec<StdStream> = (0..50).map(|_| StdStream::connect(addr).unwrap()).collect();
            let opening = |r: &mut LoopRig| {
                r.lp.forwards().sockets() == 51 && r.lp.sessions() == 50 && r.kw().requests >= 50
            };
            r.turn_until(opening, BOUND);
            drop(held);
            r.turn_until(only_the_listener, BOUND);
            assert!(r.lines.lock().unwrap().is_empty(), "refuse {refuse}");
        }
    }

    #[test]
    fn connections_past_the_cap_are_reset() {
        let limits = ChannelLimits {
            forward_conns: 4,
            ..ChannelLimits::closed()
        };
        let (mut r, _, addr) = forwarded(limits, 80, || Prog::Tcp(b"hi".into()));
        let mut held = Vec::new();
        for _ in 0..4 {
            let mut c = client(addr);
            assert_eq!(read_from(&mut r, &mut c, 2).unwrap(), b"hi");
            held.push(c);
        }
        for _ in 0..2 {
            let mut c = client(addr);
            assert_eq!(reset_kind(&mut r, &mut c), ErrorKind::ConnectionReset);
        }
        let line = "[host] forward to guest port 80: more than 4 connections; resetting new ones";
        assert_eq!(*r.lines.lock().unwrap(), [line]);
        // One of the four closes; once it has gone a new client is served.
        drop(held.pop());
        r.turn_until(|r| r.lp.forwards().sockets() == 1 + 3, BOUND);
        let mut c = client(addr);
        assert_eq!(read_from(&mut r, &mut c, 2).unwrap(), b"hi");
        assert_eq!(r.lines.lock().unwrap().len(), 1);
    }

    #[test]
    fn a_taken_port_fails_listen() {
        let taken = StdListener::bind(local(0)).unwrap();
        let mut r = LoopRig::with_guest(
            ChannelLimits::closed(),
            FakeKwtty::new(Box::new(|_| Prog::Mute)),
        );
        let host = taken.local_addr().unwrap();
        let e = r.lp.forward(&ForwardSpec {
            host,
            guest_port: 80,
        });
        assert_eq!(e.unwrap_err().kind(), ErrorKind::AddrInUse);
        let e = r.lp.forward(&ForwardSpec {
            host: local(0),
            guest_port: 0,
        });
        assert_eq!(e.unwrap_err().kind(), ErrorKind::InvalidInput);
        assert_eq!(r.lp.forwards().sockets(), 0);
    }

    #[test]
    fn unlisten_stops_accepting_and_keeps_open_connections() {
        let (mut r, id, addr) = forwarded(ChannelLimits::closed(), 80, || Prog::Echo);
        let mut c = client(addr);
        echoed(&mut r, &mut c, b"a");
        assert!(r.api.send(Request::Unforward(id)));
        r.turn_until(|r| r.lp.forwards().sockets() == 1, BOUND);
        let refused = StdStream::connect(addr).unwrap_err();
        assert_eq!(refused.kind(), ErrorKind::ConnectionRefused);
        echoed(&mut r, &mut c, b"b");
        assert_eq!(r.lp.sessions(), 1);
    }

    #[test]
    fn shut_resets_every_socket() {
        let (mut r, _, addr) = forwarded(ChannelLimits::closed(), 80, || Prog::Echo);
        let mut open = Vec::new();
        for b in [b"a", b"b"] {
            let mut c = client(addr);
            echoed(&mut r, &mut c, b);
            open.push(c);
        }
        let t = Instant::now();
        r.lp.shut("the kernel exited");
        assert_eq!((r.lp.sessions(), r.lp.forwards().sockets()), (0, 0));
        // No turn: the resets are out. (macOS refuses socket options after one, so no timeout.)
        for c in &mut open {
            let e = loop {
                match c.read(&mut [0; 1]) {
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        assert!(t.elapsed() < BOUND, "no reset within 10 s");
                        thread::sleep(Duration::from_millis(1));
                    }
                    other => break other.expect_err("a reset"),
                }
            };
            assert_eq!(e.kind(), ErrorKind::ConnectionReset);
        }
    }
}
