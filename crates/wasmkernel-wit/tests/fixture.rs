// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The fixture component calls every function of the sandbox WIT through the binding (L14), and
//! the guest's handles end their commands (L8).

mod common;

use std::sync::Arc;
use std::thread;
use std::time::Duration;

use common::{Flavour, Host, TempDir, eventually, host, ps, runtime, slack, test_set};
use wasmkernel_sandbox::Owner;

fn text(answer: Result<Vec<u8>, String>) -> String {
    String::from_utf8(answer.unwrap()).unwrap()
}

/// `run`'s answer: the exit line, then the stdout and stderr, each after its u32 BE length.
fn ran(answer: Result<Vec<u8>, String>) -> (String, String, String) {
    let body = answer.unwrap();
    let (line, rest) = body.split_at(body.iter().position(|b| *b == b'\n').unwrap() + 1);
    let mut parts = Vec::new();
    let mut rest = rest;
    for _ in 0..2 {
        let (len, tail) = rest.split_at(4);
        let len = u32::from_be_bytes(len.try_into().unwrap()) as usize;
        let (part, tail) = tail.split_at(len);
        parts.push(String::from_utf8_lossy(part).into_owned());
        rest = tail;
    }
    let exit = String::from_utf8_lossy(line).trim_end().to_string();
    (exit, parts.remove(0), parts.remove(0))
}

/// Whether `sleep 30` is gone from sandbox `a` of `owner` within `limit`, seen by the library.
fn sleep_gone(owner: &Owner, limit: Duration) -> bool {
    let a = owner.named("a");
    eventually(limit, || !ps(&a).contains("sleep 30"))
}

#[test]
fn the_fixture_calls_all_eleven_functions() {
    let Some(set) = test_set() else { return };
    let saves = TempDir::new();
    let host = host(
        &set,
        Flavour::Wasmkernel,
        |c| c.save_dir = Some(saves.0.clone()),
        |_| {},
    );
    let owner = host.owner("eleven");
    let rt = runtime();
    let call =
        |op: &str, args: &[&str], data: &[u8]| rt.block_on(host.call(&owner, op, args, data));

    assert_eq!(text(call("open", &["a"], b"")), "fresh");
    assert_eq!(text(call("write", &["a", "f"], b"bytes\0\xff")), "");
    assert_eq!(call("read", &["a", "f"], b"").unwrap(), b"bytes\0\xff");
    let (exit, out, err) = ran(call("run", &["a", "echo hi"], b""));
    assert_eq!(
        (exit.as_str(), out.as_str(), err.as_str()),
        ("status 0", "hi\n", "")
    );
    assert_eq!(
        text(call("stream", &["a", "echo s"], b"")),
        "s\n\n[exit: status 0]\n"
    );
    assert_eq!(text(call("interrupt", &["a"], b"")), "0");
    let size: u64 = text(call("save", &["a"], b"")).parse().unwrap();
    assert!(size > 0);
    assert_eq!(text(call("fork", &["a", "b"], b"")), "");
    assert_eq!(
        text(call("list", &[], b"")),
        format!("a running {size}\nb running -")
    );
    assert_eq!(text(call("close", &["b"], b"")), "");
    assert_eq!(text(call("delete-saved", &["a"], b"")), "");
    assert_eq!(text(call("list", &[], b"")), "a running -");
    host.sandboxes.shutdown();
}

#[test]
fn the_wasmcloud_flavour_links_under_the_wasmcloud_name() {
    let Some(set) = test_set() else { return };
    let host = host(&set, Flavour::Wasmcloud, |_| {}, |_| {});
    let owner = host.owner("cloud");
    let rt = runtime();
    let call =
        |op: &str, args: &[&str], data: &[u8]| rt.block_on(host.call(&owner, op, args, data));
    assert_eq!(text(call("open", &["a"], b"")), "fresh");
    assert_eq!(text(call("write", &["a", "f"], b"cloud")), "");
    assert_eq!(call("read", &["a", "f"], b"").unwrap(), b"cloud");

    // The same fixture under the other namespace is not linked.
    let wrong = common::host(
        &set,
        Flavour::Wasmcloud,
        |_| {},
        |b| b.namespace = "wasmkernel",
    );
    let e = rt
        .block_on(wrong.call(&owner, "open", &["a"], b""))
        .unwrap_err();
    assert!(e.contains("wasmcloud:sandbox/sandboxes@0.1.0"), "{e}");
    wrong.sandboxes.shutdown();
    host.sandboxes.shutdown();
}

#[test]
fn fork_false_leaves_fork_out() {
    let Some(set) = test_set() else { return };
    let host = host(&set, Flavour::Wasmkernel, |_| {}, |b| b.fork = false);
    let owner = host.owner("no-fork");
    let e = runtime()
        .block_on(host.call(&owner, "open", &["a"], b""))
        .unwrap_err();
    assert!(e.starts_with("instantiate:"), "{e}");
    assert!(e.contains("`fork`"), "{e}");
    host.sandboxes.shutdown();
}

#[test]
fn errors_keep_their_cases() {
    let Some(set) = test_set() else { return };
    let host = host(
        &set,
        Flavour::Wasmkernel,
        |c| c.limits.max_sandboxes_per_owner = 1,
        |_| {},
    );
    let owner = host.owner("errors");
    let rt = runtime();
    let call = |op: &str, args: &[&str]| rt.block_on(host.call(&owner, op, args, b""));

    assert_eq!(
        call("run", &["never", "true"]),
        Err("no-such-sandbox".into())
    );
    assert_eq!(text(call("open", &["a"])), "fresh");
    assert_eq!(
        call("open", &["b"]),
        Err("limit-reached: max-sandboxes-per-owner".into())
    );
    assert_eq!(
        call("run", &["a", "true", "0"]),
        Err("other: timeout-ms must be at least 1".into())
    );
    owner.close();
    assert_eq!(
        call("run", &["a", "true"]),
        Err("other: the owner is closed".into())
    );

    // An owner getter that answers None is the same `other`.
    let none = common::host(&set, Flavour::Wasmkernel, |_| {}, |b| b.owner = |_| None);
    let other = none.owner("none");
    let answer = rt.block_on(none.call(&other, "list", &[], b""));
    assert_eq!(answer, Err("other: the owner is closed".into()));
    none.sandboxes.shutdown();
    host.sandboxes.shutdown();
}

#[test]
fn dropping_all_three_streaming_handles_kills_the_command() {
    let Some(set) = test_set() else { return };
    let host = host(&set, Flavour::Wasmkernel, |_| {}, |_| {});
    let owner = host.owner("stream-drop");
    let rt = runtime();
    assert_eq!(
        text(rt.block_on(host.call(&owner, "open", &["a"], b""))),
        "fresh"
    );
    let answer = rt.block_on(host.call(&owner, "stream-drop", &["a", "sleep 30"], b""));
    assert_eq!(text(answer), "dropped");
    let limit = slack(Duration::from_secs(1));
    assert!(
        sleep_gone(&owner, limit),
        "sleep 30 still runs after {limit:?}"
    );
    host.sandboxes.shutdown();
}

#[test]
fn a_streaming_time_limit_through_the_wit_gives_timed_out() {
    let Some(set) = test_set() else { return };
    let host = host(&set, Flavour::Wasmkernel, |_| {}, |_| {});
    let owner = host.owner("stream-limit");
    let rt = runtime();
    assert_eq!(
        text(rt.block_on(host.call(&owner, "open", &["a"], b""))),
        "fresh"
    );
    let script = "while true; do echo x; sleep 0.1; done";
    let answer = text(rt.block_on(host.call(&owner, "stream", &["a", script, "2000"], b"")));
    assert!(answer.starts_with("x\n"), "{answer:?}");
    assert!(answer.ends_with("\n[exit: timed-out]\n"), "{answer:?}");
    host.sandboxes.shutdown();
}

#[test]
fn a_cancelled_run_kills_its_command() {
    let Some(set) = test_set() else { return };
    let host = host(&set, Flavour::Wasmkernel, |_| {}, |_| {});
    let owner = host.owner("cancel-run");
    let rt = runtime();
    assert_eq!(
        text(rt.block_on(host.call(&owner, "open", &["a"], b""))),
        "fresh"
    );
    let answer = rt.block_on(host.call(&owner, "cancel-run", &["a", "sleep 30", "200"], b""));
    assert_eq!(text(answer), "cancelled");
    let limit = slack(Duration::from_secs(1));
    assert!(
        sleep_gone(&owner, limit),
        "sleep 30 still runs after {limit:?}"
    );
    host.sandboxes.shutdown();
}

#[test]
fn dropping_the_runtime_under_a_streaming_command_kills_it() {
    let Some(set) = test_set() else { return };
    let host = Arc::new(host(&set, Flavour::Wasmkernel, |_| {}, |_| {}));
    let owner = host.owner("runtime-drop");
    let rt = runtime();
    assert_eq!(
        text(rt.block_on(host.call(&owner, "open", &["a"], b""))),
        "fresh"
    );

    let own = runtime();
    let (h, o): (Arc<Host>, Owner) = (host.clone(), owner.clone());
    own.spawn(async move { h.call(&o, "stream", &["a", "sleep 30"], b"").await });
    thread::sleep(Duration::from_millis(300));
    let a = owner.named("a");
    assert!(
        eventually(slack(Duration::from_secs(2)), || ps(&a)
            .contains("sleep 30")),
        "sleep 30 never showed"
    );
    drop(own);
    let limit = slack(Duration::from_secs(3));
    assert!(
        sleep_gone(&owner, limit),
        "sleep 30 still runs after {limit:?}"
    );
    host.sandboxes.shutdown();
}
