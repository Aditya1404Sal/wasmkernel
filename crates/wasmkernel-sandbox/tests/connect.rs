// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! `Sandbox::connect`: a byte stream to a TCP port in the guest, with no host port opened.

mod common;

use std::io::{Read, Write};
use std::path::Path;
use std::thread;
use std::time::{Duration, Instant};

use common::{TempDir, TestSet, config, eventually, slack, test_set};
use wasmkernel_sandbox::{
    Config, Error, Exit, Idle, IdleAction, Limits, Opened, Sandbox, SandboxStream, Sandboxes, State,
};

/// An HTTP server from BusyBox alone, detached so it outlives the command that starts it.
const SERVER: &str = r#"setsid nc -lk -p 8080 -e sh -c 'while read -r l && [ -n "${l%?}" ]; do :; done; printf "HTTP/1.0 200 OK\r\nContent-Length: 3\r\n\r\nok\n"' >/dev/null 2>&1 < /dev/null &"#;
/// The same answer from a server that takes one connection at a time: the next `nc` listens only
/// once the last connection's handler has ended.
const SERIAL: &str = r#"printf '%s\n' 'while read -r l && [ -n "${l%?}" ]; do :; done' 'printf "HTTP/1.0 200 OK\r\nContent-Length: 3\r\n\r\nok\n"' > /tmp/answer.sh && setsid sh -c 'while :; do nc -l -p 8080 -e sh /tmp/answer.sh; done' >/dev/null 2>&1 < /dev/null &"#;
const PORT: u16 = 8080;
const CONNECT: Duration = Duration::from_secs(5);

fn sandboxes(set: &TestSet, dir: Option<&Path>, edit: impl FnOnce(&mut Config)) -> Sandboxes {
    let mut c = config(set);
    c.save_dir = dir.map(Path::to_path_buf);
    edit(&mut c);
    Sandboxes::new(c).unwrap()
}

fn start_server(sb: &Sandbox) {
    start(sb, SERVER);
}

fn start(sb: &Sandbox, server: &str) {
    let out = sb
        .run(server, Limits::time(Duration::from_secs(10)))
        .unwrap();
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
}

/// A stream to `PORT`, retried while nothing listens there yet, for up to `slack(5 s)`.
fn connect(sb: &Sandbox) -> SandboxStream {
    connect_within(sb, Duration::from_secs(5))
}

/// A stream to `PORT`, retried while nothing listens there yet, for up to `slack(within)`.
fn connect_within(sb: &Sandbox, within: Duration) -> SandboxStream {
    let until = Instant::now() + slack(within);
    loop {
        match sb.connect(PORT, CONNECT) {
            Err(Error::ConnectRefused(_)) if Instant::now() < until => {
                thread::sleep(Duration::from_millis(50));
            }
            other => return other.unwrap(),
        }
    }
}

/// The server's answer to one request on `stream`.
fn get(mut stream: SandboxStream) -> String {
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    stream.write_all(b"GET / HTTP/1.0\r\n\r\n").unwrap();
    let mut answer = Vec::new();
    stream.read_to_end(&mut answer).unwrap();
    String::from_utf8_lossy(&answer).into_owned()
}

#[track_caller]
fn assert_ok(answer: &str) {
    assert!(
        answer.starts_with("HTTP/1.") && answer.contains(" 200 "),
        "{answer:?}"
    );
}

#[test]
fn a_sandbox_stream_is_send() {
    fn send<T: Send>() {}
    send::<SandboxStream>();
}

#[test]
fn connect_reaches_a_detached_server() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let sb = sbs.open("a").unwrap();
    start_server(&sb);
    assert_ok(&get(connect(&sb)));
    // A second connection to the same server.
    assert_ok(&get(connect(&sb)));
    sbs.shutdown();
}

#[test]
fn a_port_with_no_listener_is_connect_refused() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let sb = sbs.open("a").unwrap();
    let refused = sb.connect(8081, CONNECT).unwrap_err();
    assert_eq!(refused, Error::ConnectRefused(8081));
    assert_eq!(refused.to_string(), "nothing listens on port 8081");
    sbs.shutdown();
}

#[test]
fn a_connect_past_its_timeout_names_the_port_and_the_timeout() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let sb = sbs.open("a").unwrap();
    // Too short to reach the guest: the open's own deadline passes first.
    let at_once = Duration::from_micros(1);
    let late = sb.connect(PORT, at_once).unwrap_err();
    assert_eq!(late, Error::ConnectTimedOut(PORT, at_once));
    assert_eq!(
        late.to_string(),
        "connecting to port 8080 timed out after 1µs"
    );
    sbs.shutdown();
}

#[test]
fn an_open_stream_keeps_the_sandbox_awake() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |c| {
        c.idle = Idle {
            timeout: Some(Duration::from_secs(2)),
            action: IdleAction::Suspend,
        };
    });
    let sb = sbs.open("a").unwrap();
    start_server(&sb);
    let stream = connect(&sb);
    thread::sleep(Duration::from_secs(3));
    assert_ne!(sb.state().unwrap(), State::Suspended);
    // The stream still reaches the same machine.
    assert_ok(&get(stream));
    let limit = Duration::from_secs(4);
    assert!(
        eventually(limit, || sb.state() == Ok(State::Suspended)),
        "not suspended within {limit:?} of the stream's drop: {:?}",
        sb.state()
    );
    sbs.shutdown();
}

#[test]
fn a_detached_server_survives_save_and_restore() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let first = sandboxes(&set, Some(&dir.0), |_| {});
    let sb = first.open("a").unwrap();
    start_server(&sb);
    assert_ok(&get(connect(&sb)));
    sb.save().unwrap();
    first.shutdown();
    drop(sb);
    drop(first);

    let second = sandboxes(&set, Some(&dir.0), |_| {});
    let sb = second.open("a").unwrap();
    assert_eq!(sb.opened(), Some(Opened::Restored));
    assert_ok(&get(connect(&sb)));
    second.shutdown();
}

/// A connection to the serial server with half a request sent: its handler waits for the rest.
fn half_a_request(sb: &Sandbox) -> SandboxStream {
    let mut stream = connect(sb);
    stream.write_all(b"GET / HTTP/1.0\r\n").unwrap();
    // The handler has taken the connection and reads, so nothing listens meanwhile.
    thread::sleep(Duration::from_millis(500));
    assert_eq!(
        sb.connect(PORT, CONNECT).unwrap_err(),
        Error::ConnectRefused(PORT)
    );
    stream
}

#[test]
fn a_save_with_an_open_stream_restores_a_working_server() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let first = sandboxes(&set, Some(&dir.0), |_| {});
    let sb = first.open("a").unwrap();
    start(&sb, SERIAL);
    assert_ok(&get(connect(&sb)));
    let open = half_a_request(&sb);
    sb.save().unwrap();
    drop(open);
    first.shutdown();
    drop(sb);
    drop(first);

    let second = sandboxes(&set, Some(&dir.0), |_| {});
    let sb = second.open("a").unwrap();
    assert_eq!(sb.opened(), Some(Opened::Restored));
    // The saved connection's handler ended, so the server listens again.
    assert_ok(&get(connect_within(&sb, Duration::from_secs(10))));
    second.shutdown();
}

#[test]
fn a_fork_with_an_open_stream_starts_a_working_server() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let sb = sbs.open("a").unwrap();
    start(&sb, SERIAL);
    assert_ok(&get(connect(&sb)));
    let mut open = half_a_request(&sb);
    let child = sb.fork("b").unwrap();
    assert_eq!(child.opened(), Some(Opened::Forked));
    assert_ok(&get(connect_within(&child, Duration::from_secs(10))));
    // The parent's connection runs on: the rest of its request gets the answer.
    open.write_all(b"\r\n").unwrap();
    open.set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    let mut answer = Vec::new();
    open.read_to_end(&mut answer).unwrap();
    assert_ok(&String::from_utf8_lossy(&answer));
    sbs.shutdown();
}
