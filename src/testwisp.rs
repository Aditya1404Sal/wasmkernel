// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A Wisp v1 server on 127.0.0.1 for the tests: Node's `withWisp` (test/net-helpers.ts), also
//! over TLS, one that never ends its handshake, a proxy to the host's TCP, and one the test
//! drives.

use std::collections::{HashMap, HashSet};
use std::io::{self, ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, mpsc};
use std::thread;
use std::time::Duration;

use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, ServerConnection, StreamOwned};
use tungstenite::protocol::Role;
use tungstenite::{Message, WebSocket};

const CONNECT: u8 = 0x01;
const DATA: u8 = 0x02;
const CONTINUE: u8 = 0x03;
const CLOSE: u8 = 0x04;

// openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -days 36525 -subj /CN=localhost -addext subjectAltName=DNS:localhost,IP:127.0.0.1 -addext basicConstraints=critical,CA:FALSE -addext extendedKeyUsage=serverAuth -outform DER -out cert.der -keyout key.pem && openssl pkcs8 -topk8 -nocrypt -in key.pem -outform DER -out key.der
/// The TLS mode's certificate (DER), which test builds' `tls_config` also trusts.
pub(crate) const CERT: &[u8] = &[
    0x30, 0x82, 0x01, 0x8c, 0x30, 0x82, 0x01, 0x32, 0xa0, 0x03, 0x02, 0x01, 0x02, 0x02, 0x14, 0x45,
    0x2e, 0x90, 0x7d, 0x6b, 0x9a, 0xa3, 0x84, 0xa8, 0xca, 0xfc, 0xb5, 0x43, 0xed, 0x0d, 0x69, 0x37,
    0x40, 0xe1, 0x2d, 0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02, 0x30,
    0x14, 0x31, 0x12, 0x30, 0x10, 0x06, 0x03, 0x55, 0x04, 0x03, 0x0c, 0x09, 0x6c, 0x6f, 0x63, 0x61,
    0x6c, 0x68, 0x6f, 0x73, 0x74, 0x30, 0x20, 0x17, 0x0d, 0x32, 0x36, 0x31, 0x31, 0x33, 0x30, 0x32,
    0x30, 0x33, 0x30, 0x35, 0x32, 0x5a, 0x18, 0x0f, 0x32, 0x31, 0x32, 0x36, 0x31, 0x32, 0x30, 0x31,
    0x32, 0x30, 0x33, 0x30, 0x35, 0x32, 0x5a, 0x30, 0x14, 0x31, 0x12, 0x30, 0x10, 0x06, 0x03, 0x55,
    0x04, 0x03, 0x0c, 0x09, 0x6c, 0x6f, 0x63, 0x61, 0x6c, 0x68, 0x6f, 0x73, 0x74, 0x30, 0x59, 0x30,
    0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce,
    0x3d, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00, 0x04, 0xe3, 0x6c, 0x06, 0x9a, 0x82, 0x4b, 0x80, 0xc2,
    0x8e, 0x42, 0x58, 0x72, 0x33, 0x89, 0xcd, 0xdb, 0x5f, 0x5b, 0x11, 0x61, 0x54, 0x89, 0x7f, 0xa3,
    0x22, 0x18, 0x67, 0x52, 0xe8, 0xe3, 0x4b, 0x60, 0x3a, 0x05, 0x0f, 0xb4, 0xcf, 0x90, 0x09, 0x57,
    0x14, 0x6c, 0x6a, 0x67, 0x3d, 0xe5, 0x6e, 0x32, 0xcf, 0x34, 0x2c, 0x25, 0xac, 0xcf, 0xa6, 0xec,
    0x46, 0x02, 0xb8, 0x7e, 0x75, 0x3f, 0x27, 0xb2, 0xa3, 0x60, 0x30, 0x5e, 0x30, 0x1d, 0x06, 0x03,
    0x55, 0x1d, 0x0e, 0x04, 0x16, 0x04, 0x14, 0x59, 0x43, 0x2d, 0x37, 0x60, 0xc2, 0xd2, 0xf2, 0x20,
    0x9c, 0xba, 0xa2, 0xac, 0x56, 0x49, 0x9b, 0x42, 0x1b, 0xe3, 0x2e, 0x30, 0x1a, 0x06, 0x03, 0x55,
    0x1d, 0x11, 0x04, 0x13, 0x30, 0x11, 0x82, 0x09, 0x6c, 0x6f, 0x63, 0x61, 0x6c, 0x68, 0x6f, 0x73,
    0x74, 0x87, 0x04, 0x7f, 0x00, 0x00, 0x01, 0x30, 0x0c, 0x06, 0x03, 0x55, 0x1d, 0x13, 0x01, 0x01,
    0xff, 0x04, 0x02, 0x30, 0x00, 0x30, 0x13, 0x06, 0x03, 0x55, 0x1d, 0x25, 0x04, 0x0c, 0x30, 0x0a,
    0x06, 0x08, 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01, 0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86,
    0x48, 0xce, 0x3d, 0x04, 0x03, 0x02, 0x03, 0x48, 0x00, 0x30, 0x45, 0x02, 0x20, 0x27, 0xdd, 0x20,
    0x41, 0xc0, 0x88, 0xe6, 0xf5, 0x71, 0x43, 0xee, 0x76, 0x09, 0xa0, 0xa1, 0xa7, 0x2c, 0x7c, 0x6d,
    0xc2, 0x9b, 0x00, 0x94, 0xe6, 0x70, 0x4a, 0x2c, 0xf6, 0x87, 0x3a, 0xac, 0xd8, 0x02, 0x21, 0x00,
    0xdb, 0x4f, 0xf2, 0x10, 0xb3, 0xaa, 0x18, 0x58, 0x58, 0xfc, 0xc3, 0x4f, 0xfc, 0x48, 0x93, 0x5b,
    0xe9, 0xdb, 0xf5, 0x62, 0xd2, 0x2b, 0xac, 0xe5, 0x25, 0xed, 0x3d, 0x60, 0xcb, 0xbd, 0x03, 0x08,
];

/// Its PKCS#8 key (DER).
pub(crate) const KEY: &[u8] = &[
    0x30, 0x81, 0x87, 0x02, 0x01, 0x00, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02,
    0x01, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, 0x04, 0x6d, 0x30, 0x6b, 0x02,
    0x01, 0x01, 0x04, 0x20, 0x82, 0x48, 0x88, 0x2f, 0x59, 0x1e, 0x70, 0x6d, 0xba, 0x05, 0xae, 0x61,
    0xc6, 0x69, 0xe8, 0x6b, 0x67, 0xa0, 0xe1, 0xc8, 0xea, 0x9e, 0x98, 0x74, 0xe1, 0xb4, 0xcf, 0xff,
    0xcc, 0xd0, 0xc6, 0x1f, 0xa1, 0x44, 0x03, 0x42, 0x00, 0x04, 0xe3, 0x6c, 0x06, 0x9a, 0x82, 0x4b,
    0x80, 0xc2, 0x8e, 0x42, 0x58, 0x72, 0x33, 0x89, 0xcd, 0xdb, 0x5f, 0x5b, 0x11, 0x61, 0x54, 0x89,
    0x7f, 0xa3, 0x22, 0x18, 0x67, 0x52, 0xe8, 0xe3, 0x4b, 0x60, 0x3a, 0x05, 0x0f, 0xb4, 0xcf, 0x90,
    0x09, 0x57, 0x14, 0x6c, 0x6a, 0x67, 0x3d, 0xe5, 0x6e, 0x32, 0xcf, 0x34, 0x2c, 0x25, 0xac, 0xcf,
    0xa6, 0xec, 0x46, 0x02, 0xb8, 0x7e, 0x75, 0x3f, 0x27, 0xb2,
];

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Mode {
    /// Node's `withWisp`: credit 2; a CONNECT to echo.test is taken, others get CLOSE 0x44; each
    /// TCP DATA comes back, then CONTINUE 2, and CLOSE 0x02 after data that ends in "bye"; each
    /// UDP DATA comes back.
    Echo,
    /// `Echo` over TLS (`wss://`) with `CERT`.
    TlsEcho,
    /// Takes the WebSocket and never sends the first CONTINUE.
    Silent,
    /// Credit 64, again after every 32 DATA of a stream; TCP to the named host's IPv4 address;
    /// UDP is refused (CLOSE 0x41).
    Proxy,
    /// Credit 2^20, then reads nothing more.
    Deaf,
    /// `Deaf` over TLS.
    TlsDeaf,
    /// Credit 2^20; reads one message per 2 ms and keeps each DATA's stream and bytes.
    Slow,
    /// Credit `n`; keeps each DATA's stream and bytes, counts CLOSEs, and sends what the test
    /// hands to `send`.
    Manual(u32),
}

#[derive(Default)]
struct Seen {
    hosts: Mutex<Vec<String>>,
    packets: AtomicUsize,
    closes: AtomicUsize,
    /// `Slow`'s and `Manual`'s DATA packets in order: (stream, bytes).
    data: Mutex<Vec<(u32, Vec<u8>)>>,
    /// `Manual`'s writer of the last WebSocket.
    writer: Mutex<Option<Writer>>,
    connections: AtomicUsize,
    /// The open WebSockets' sockets, by connection number.
    socks: Mutex<HashMap<usize, TcpStream>>,
    stop: AtomicBool,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

pub(crate) struct WispServer {
    /// `ws://127.0.0.1:PORT/`, `wss://` for the TLS modes.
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
        let tls = matches!(mode, Mode::TlsEcho | Mode::TlsDeaf);
        let scheme = if tls { "wss" } else { "ws" };
        WispServer {
            url: format!("{scheme}://{addr}/"),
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

    /// CLOSE packets from clients (`Echo`, `TlsEcho` and `Manual`).
    pub(crate) fn closes(&self) -> usize {
        self.seen.closes.load(SeqCst)
    }

    /// `Slow`'s and `Manual`'s DATA packets in order: (stream, bytes).
    pub(crate) fn data(&self) -> Vec<(u32, Vec<u8>)> {
        lock(&self.seen.data).clone()
    }

    /// `Manual`: sends a packet on the last WebSocket; false when there is none.
    pub(crate) fn send(&self, ty: u8, stream: u32, payload: &[u8]) -> bool {
        let w = lock(&self.seen.writer).clone();
        w.is_some_and(|w| send(&w, packet(ty, stream, payload)))
    }

    /// The bytes of `Slow`'s and `Manual`'s DATA packets.
    pub(crate) fn data_bytes(&self) -> usize {
        lock(&self.seen.data).iter().map(|(_, b)| b.len()).sum()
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

/// One WebSocket. The proxy writes through a second WebSocket on a clone of the socket, which
/// its threads share; the other modes answer on the one they read.
fn serve(mode: Mode, sock: TcpStream, seen: &Seen) {
    if matches!(mode, Mode::TlsEcho | Mode::TlsDeaf) {
        let Some(mut ws) = accept_tls(sock) else {
            return;
        };
        if mode == Mode::TlsEcho {
            echo(&mut ws, seen);
        } else {
            deaf(&mut ws, seen);
        }
        return;
    }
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
        // The TLS modes are served above.
        Mode::Echo | Mode::TlsEcho => echo(&mut ws, seen),
        Mode::Silent => while ws.read().is_ok() {},
        Mode::Proxy => proxy(&mut ws, &w, seen),
        Mode::Deaf | Mode::TlsDeaf => deaf(&mut ws, seen),
        Mode::Slow => slow(&mut ws, seen),
        Mode::Manual(credit) => manual(&mut ws, &w, credit, seen),
    }
}

fn manual(ws: &mut WebSocket<TcpStream>, w: &Writer, credit: u32, seen: &Seen) {
    *lock(&seen.writer) = Some(w.clone());
    send(w, packet(CONTINUE, 0, &credit.to_le_bytes()));
    while let Ok(m) = ws.read() {
        let Message::Binary(m) = m else { continue };
        match split(&m) {
            Some((CONNECT, _, p)) => {
                connect_of(p, seen);
            }
            Some((DATA, id, p)) => lock(&seen.data).push((id, p.to_vec())),
            Some((CLOSE, ..)) => {
                seen.closes.fetch_add(1, SeqCst);
            }
            _ => {}
        }
    }
}

fn slow(ws: &mut WebSocket<TcpStream>, seen: &Seen) {
    let credit = packet(CONTINUE, 0, &(1u32 << 20).to_le_bytes());
    let _ = ws.send(Message::Binary(credit.into()));
    while let Ok(m) = ws.read() {
        if let Message::Binary(m) = m
            && let Some((DATA, id, p)) = split(&m)
        {
            lock(&seen.data).push((id, p.to_vec()));
        }
        thread::sleep(Duration::from_millis(2));
    }
}

fn deaf<S: Read + Write>(ws: &mut WebSocket<S>, seen: &Seen) {
    let credit = packet(CONTINUE, 0, &(1u32 << 20).to_le_bytes());
    let _ = ws.send(Message::Binary(credit.into()));
    while !seen.stop.load(SeqCst) {
        thread::sleep(Duration::from_millis(20));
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

/// The TLS mode's server side of `sock`, and the WebSocket handshake over it.
fn accept_tls(sock: TcpStream) -> Option<WebSocket<StreamOwned<ServerConnection, TcpStream>>> {
    static CONFIG: OnceLock<Option<Arc<ServerConfig>>> = OnceLock::new();
    let make = || {
        let provider = Arc::new(rustls::crypto::ring::default_provider());
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(KEY));
        let cfg = ServerConfig::builder_with_provider(provider)
            .with_protocol_versions(rustls::ALL_VERSIONS)
            .ok()?
            .with_no_client_auth()
            .with_single_cert(vec![CertificateDer::from(CERT)], key)
            .ok()?;
        Some(Arc::new(cfg))
    };
    let conn = ServerConnection::new(CONFIG.get_or_init(make).clone()?).ok()?;
    tungstenite::accept(StreamOwned::new(conn, sock)).ok()
}

/// One thread reads and answers, so that it works over TLS too.
fn echo<S: Read + Write>(ws: &mut WebSocket<S>, seen: &Seen) {
    let send = |ws: &mut WebSocket<S>, p: Vec<u8>| {
        let _ = ws.send(Message::Binary(p.into()));
    };
    let credit = 2u32.to_le_bytes();
    send(ws, packet(CONTINUE, 0, &credit));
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
                    send(ws, packet(CLOSE, id, &[0x44]));
                }
            }
            DATA => {
                seen.packets.fetch_add(1, SeqCst);
                send(ws, packet(DATA, id, p));
                if udp.contains(&id) {
                    continue;
                }
                send(ws, packet(CONTINUE, id, &credit));
                if p.ends_with(b"bye") {
                    send(ws, packet(CLOSE, id, &[0x02]));
                }
            }
            CLOSE => {
                seen.closes.fetch_add(1, SeqCst);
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
