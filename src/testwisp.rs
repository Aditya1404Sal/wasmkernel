// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A Wisp v1 server on 127.0.0.1 for the tests: Node's `withWisp` (test/net-helpers.ts), one
//! that never ends its handshake, and a proxy to the host's TCP.

use std::collections::{HashMap, HashSet};
use std::io::{self, ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError, mpsc};
use std::thread;
use std::time::Duration;

use tungstenite::protocol::Role;
use tungstenite::{Message, WebSocket};

const CONNECT: u8 = 0x01;
const DATA: u8 = 0x02;
const CONTINUE: u8 = 0x03;
const CLOSE: u8 = 0x04;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Mode {
    /// Node's `withWisp`: credit 2; a CONNECT to echo.test is taken, others get CLOSE 0x44; each
    /// TCP DATA comes back, then CONTINUE 2, and CLOSE 0x02 after data that ends in "bye"; each
    /// UDP DATA comes back.
    Echo,
    /// Takes the WebSocket and never sends the first CONTINUE.
    Silent,
    /// Credit 64, again after every 32 DATA of a stream; TCP to the named host's IPv4 address;
    /// UDP is refused (CLOSE 0x41).
    Proxy,
    /// Credit 2^20, then reads nothing more.
    Deaf,
}

#[derive(Default)]
struct Seen {
    hosts: Mutex<Vec<String>>,
    packets: AtomicUsize,
    connections: AtomicUsize,
    /// The open WebSockets' sockets, by connection number.
    socks: Mutex<HashMap<usize, TcpStream>>,
    stop: AtomicBool,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

pub(crate) struct WispServer {
    /// `ws://127.0.0.1:PORT/`.
    pub url: String,
    addr: SocketAddr,
    seen: Arc<Seen>,
}

impl WispServer {
    pub(crate) fn start(mode: Mode) -> WispServer {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = l.local_addr().unwrap();
        let seen = Arc::new(Seen::default());
        let s = seen.clone();
        thread::spawn(move || {
            for sock in l.incoming() {
                if s.stop.load(SeqCst) {
                    break;
                }
                let Ok(sock) = sock else { continue };
                let n = s.connections.fetch_add(1, SeqCst);
                if let Ok(c) = sock.try_clone() {
                    lock(&s.socks).insert(n, c);
                }
                let s = s.clone();
                thread::spawn(move || {
                    serve(mode, sock, &s);
                    if let Some(c) = lock(&s.socks).remove(&n) {
                        let _ = c.shutdown(Shutdown::Both);
                    }
                });
            }
        });
        WispServer {
            url: format!("ws://{addr}/"),
            addr,
            seen,
        }
    }

    /// Every CONNECT's `HOST:PORT`, `udp:HOST:PORT` for UDP, as `withWisp`'s `seen.hosts`.
    pub(crate) fn hosts(&self) -> Vec<String> {
        lock(&self.seen.hosts).clone()
    }

    /// DATA packets from clients.
    pub(crate) fn packets(&self) -> usize {
        self.seen.packets.load(SeqCst)
    }

    /// TCP connections accepted.
    pub(crate) fn connections(&self) -> usize {
        self.seen.connections.load(SeqCst)
    }

    /// Closes every open WebSocket's socket.
    pub(crate) fn drop_all(&self) {
        for (_, c) in lock(&self.seen.socks).drain() {
            let _ = c.shutdown(Shutdown::Both);
        }
    }
}

impl Drop for WispServer {
    fn drop(&mut self) {
        self.seen.stop.store(true, SeqCst);
        self.drop_all();
        // Ends the accept loop.
        let _ = TcpStream::connect(self.addr);
    }
}

type Writer = Arc<Mutex<WebSocket<TcpStream>>>;

fn packet(ty: u8, id: u32, payload: &[u8]) -> Vec<u8> {
    let mut p = Vec::with_capacity(5 + payload.len());
    p.push(ty);
    p.extend_from_slice(&id.to_le_bytes());
    p.extend_from_slice(payload);
    p
}

fn send(w: &Mutex<WebSocket<TcpStream>>, p: Vec<u8>) -> bool {
    lock(w).send(Message::Binary(p.into())).is_ok()
}

/// One WebSocket: its reads here, its writes through a second WebSocket on a clone of the socket,
/// which the proxy's threads share.
fn serve(mode: Mode, sock: TcpStream, seen: &Seen) {
    let Ok(out) = sock.try_clone() else { return };
    let Ok(mut ws) = tungstenite::accept(sock) else {
        return;
    };
    let w = Arc::new(Mutex::new(WebSocket::from_raw_socket(
        out,
        Role::Server,
        None,
    )));
    match mode {
        Mode::Echo => echo(&mut ws, &w, seen),
        Mode::Silent => while ws.read().is_ok() {},
        Mode::Proxy => proxy(&mut ws, &w, seen),
        Mode::Deaf => {
            send(&w, packet(CONTINUE, 0, &(1u32 << 20).to_le_bytes()));
            while !seen.stop.load(SeqCst) {
                thread::sleep(Duration::from_millis(20));
            }
        }
    }
}

/// A client packet: (type, stream, payload); None under 5 bytes.
fn split(m: &[u8]) -> Option<(u8, u32, &[u8])> {
    let id = u32::from_le_bytes(m.get(1..5)?.try_into().ok()?);
    Some((m[0], id, &m[5..]))
}

/// A CONNECT's (type, port, host), recorded in `seen`.
fn connect_of(p: &[u8], seen: &Seen) -> Option<(u8, u16, String)> {
    let (&ty, rest) = p.split_first()?;
    let port = u16::from_le_bytes(rest.get(..2)?.try_into().ok()?);
    let host = String::from_utf8_lossy(&rest[2..]).into_owned();
    let udp = if ty == 2 { "udp:" } else { "" };
    lock(&seen.hosts).push(format!("{udp}{host}:{port}"));
    Some((ty, port, host))
}

fn echo(ws: &mut WebSocket<TcpStream>, w: &Writer, seen: &Seen) {
    let credit = 2u32.to_le_bytes();
    send(w, packet(CONTINUE, 0, &credit));
    let mut udp = HashSet::new();
    while let Ok(m) = ws.read() {
        let Message::Binary(m) = m else { continue };
        let Some((ty, id, p)) = split(&m) else {
            continue;
        };
        match ty {
            CONNECT => {
                let Some((kind, _, host)) = connect_of(p, seen) else {
                    continue;
                };
                if kind == 2 {
                    udp.insert(id);
                }
                if host != "echo.test" {
                    send(w, packet(CLOSE, id, &[0x44]));
                }
            }
            DATA => {
                seen.packets.fetch_add(1, SeqCst);
                send(w, packet(DATA, id, p));
                if udp.contains(&id) {
                    continue;
                }
                send(w, packet(CONTINUE, id, &credit));
                if p.ends_with(b"bye") {
                    send(w, packet(CLOSE, id, &[0x02]));
                }
            }
            _ => {}
        }
    }
}

/// A proxied TCP stream: the guest's data goes to `to`, a writer thread's queue.
struct Upstream {
    to: mpsc::Sender<Vec<u8>>,
    taken: u32,
    /// The stream is closed: no more packets for it.
    done: Arc<AtomicBool>,
    sock: Arc<Mutex<Option<TcpStream>>>,
}

impl Upstream {
    fn close(&self) {
        self.done.store(true, SeqCst);
        if let Some(s) = lock(&self.sock).as_ref() {
            let _ = s.shutdown(Shutdown::Both);
        }
    }
}

fn proxy(ws: &mut WebSocket<TcpStream>, w: &Writer, seen: &Seen) {
    let credit = 64u32.to_le_bytes();
    send(w, packet(CONTINUE, 0, &credit));
    let mut ups: HashMap<u32, Upstream> = HashMap::new();
    while let Ok(m) = ws.read() {
        let Message::Binary(m) = m else { continue };
        let Some((ty, id, p)) = split(&m) else {
            continue;
        };
        match ty {
            CONNECT => match connect_of(p, seen) {
                Some((1, port, host)) if id != 0 && !ups.contains_key(&id) => {
                    ups.insert(id, upstream(id, host, port, w.clone()));
                }
                _ => {
                    send(w, packet(CLOSE, id, &[0x41]));
                }
            },
            DATA => {
                seen.packets.fetch_add(1, SeqCst);
                if let Some(u) = ups.get_mut(&id) {
                    let _ = u.to.send(p.to_vec());
                    u.taken += 1;
                    if u.taken % 32 == 0 {
                        send(w, packet(CONTINUE, id, &credit));
                    }
                }
            }
            CLOSE => {
                if let Some(u) = ups.remove(&id) {
                    u.close();
                }
            }
            _ => {}
        }
    }
    for u in ups.values() {
        u.close();
    }
}

/// Connects to `host:port` on a thread of its own, then copies the host's bytes to DATA packets
/// until its end (CLOSE 0x02) or an error (0x03; a refused connect 0x44).
fn upstream(id: u32, host: String, port: u16, w: Writer) -> Upstream {
    let (to, from) = mpsc::channel::<Vec<u8>>();
    let done = Arc::new(AtomicBool::new(false));
    let sock = Arc::new(Mutex::new(None));
    let (d, s) = (done.clone(), sock.clone());
    thread::spawn(move || {
        let close = |reason: u8| {
            if !d.swap(true, SeqCst) {
                send(&w, packet(CLOSE, id, &[reason]));
            }
        };
        let c = match connect_v4(&host, port) {
            Ok(c) => c,
            Err(e) if e.kind() == ErrorKind::ConnectionRefused => return close(0x44),
            Err(_) => return close(0x03),
        };
        let _ = c.set_nodelay(true);
        let (Ok(mut rd), Ok(mut wr)) = (c.try_clone(), c.try_clone()) else {
            return close(0x03);
        };
        *lock(&s) = Some(c);
        // A CLOSE that came during the connect found no socket to shut.
        if d.load(SeqCst) {
            let _ = rd.shutdown(Shutdown::Both);
            return;
        }
        thread::spawn(move || {
            for b in from {
                if wr.write_all(&b).is_err() {
                    return;
                }
            }
        });
        let mut b = vec![0; 64 * 1024];
        loop {
            match rd.read(&mut b) {
                Ok(0) => return close(0x02),
                Ok(n) => {
                    if d.load(SeqCst) || !send(&w, packet(DATA, id, &b[..n])) {
                        return;
                    }
                }
                Err(_) => return close(0x03),
            }
        }
    });
    Upstream {
        to,
        taken: 0,
        done,
        sock,
    }
}

/// The first IPv4 address of `host` that takes the connection, as Node's `family: 4`.
fn connect_v4(host: &str, port: u16) -> io::Result<TcpStream> {
    let mut last = io::Error::new(ErrorKind::NotFound, "no IPv4 address");
    for a in (host, port).to_socket_addrs()?.filter(SocketAddr::is_ipv4) {
        match TcpStream::connect(a) {
            Ok(s) => return Ok(s),
            Err(e) => last = e,
        }
    }
    Err(last)
}
