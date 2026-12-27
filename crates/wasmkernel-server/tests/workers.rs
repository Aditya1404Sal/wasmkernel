// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The pod's supervisor in the test process, with a `wasmkernel-server worker` process per
//! account, and a router `Service` whose `RemoteMachines` calls the supervisor (the rig in
//! `pod`). Each test has its own folders. The configs run the workers unconfined unless
//! `WASMKERNEL_TEST_CONFINE=1`. The tests that boot sandboxes need the kernel set.

mod pod;

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::thread;
use std::time::{Duration, Instant};

use sha2::{Digest, Sha256};
use wasmkernel_sandbox::StateView;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::config::Network;
use wasmkernel_server::internal::StatesCall;
use wasmkernel_server::machines::Machines;
use wasmkernel_server::service::{Service, ServiceError};

use pod::*;

#[test]
fn two_accounts_run_in_two_processes() {
    let Some(rig) = Rig::new(600) else { return };
    let svc = rig.router();
    let (a, b) = (rig.account("test-a"), rig.account("test-b"));
    svc.create(&a, named("a")).unwrap();
    svc.create(&b, named("b")).unwrap();
    assert_eq!(svc.run(&a, "a", cmd("echo a")).unwrap().stdout, b"a\n");
    assert_eq!(svc.run(&b, "b", cmd("echo b")).unwrap().stdout, b"b\n");

    let (pa, ua) = rig.worker_of("test-a").unwrap();
    let (pb, ub) = rig.worker_of("test-b").unwrap();
    assert_ne!(pa, pb);
    let me = std::process::id();
    assert!(pa != me && pb != me, "{pa} {pb} {me}");
    // The uids come from first_uid, one per account, kept across restarts.
    let mut uids = [ua, ub];
    uids.sort();
    assert_eq!(uids, [10_000, 10_001]);
    let saved: BTreeMap<String, u32> =
        serde_json::from_slice(&fs::read(rig.pod_dir.join("uids.json")).unwrap()).unwrap();
    assert_eq!(
        saved,
        BTreeMap::from([("test-a".into(), ua), ("test-b".into(), ub)])
    );
    // Each worker made its own folder; the supervisor made the shared ones.
    for uid in [ua, ub] {
        let own = rig.pod_dir.join("workers").join(uid.to_string());
        assert_eq!(mode_of(&own), 0o700, "{}", own.display());
        assert!(own.join("profiles").is_dir(), "{}", own.display());
    }
    assert_eq!(mode_of(&rig.pod_dir.join("workers")), 0o1733);
    assert_eq!(mode_of(&rig.pod_dir.join("builds")), 0o1733);
    assert_eq!(mode_of(&rig.pod_dir.join("run")), 0o700);
    // On its own socket a worker takes its own account's calls only.
    let socket = rig.pod_dir.join("run").join(format!("{ua}.sock"));
    let head = |account: &str| {
        format!(
            "POST /internal/v1/boot_id HTTP/1.1\r\nhost: w\r\nx-wasmkernel-account: {account}\r\n"
        )
    };
    let body = r#"{"host":"sandboxes-0"}"#;
    assert_eq!(
        on_socket(&socket, &head("test-b"), body),
        "HTTP/1.1 403 Forbidden"
    );
    assert_eq!(on_socket(&socket, &head("test-a"), body), "HTTP/1.1 200 OK");
}

#[test]
fn killing_one_worker_leaves_the_other_account_running() {
    let Some(rig) = Rig::new(600) else { return };
    let svc = rig.router();
    let (a, b) = (rig.account("test-a"), rig.account("test-b"));
    svc.create(&a, kept("k")).unwrap();
    svc.write_file(&a, "k", "/root/f", b"kept\n".to_vec())
        .unwrap();
    assert!(svc.keep(&a, "k").unwrap() > 0);
    svc.create(&b, named("b")).unwrap();
    let (pa, _) = rig.worker_of("test-a").unwrap();
    let (pb, _) = rig.worker_of("test-b").unwrap();
    let boot = rig.remote().boot_id(HOST).unwrap();

    kill(pa);
    assert!(rig.gone_within("test-a", pa, Duration::from_secs(5)));
    let out = svc.run(&b, "b", cmd("echo still")).unwrap();
    assert_eq!(out.stdout, b"still\n", "{out:?}");
    assert_eq!(rig.worker_of("test-b").unwrap().0, pb);
    // A's kept sandbox restores from its last save in a new worker.
    assert_eq!(svc.read_file(&a, "k", "/root/f").unwrap(), b"kept\n");
    let (again, _) = rig.worker_of("test-a").unwrap();
    assert_ne!(again, pa);
    // A worker that starts again is not a new pod: the router does not sync it again.
    assert_eq!(rig.remote().boot_id(HOST).unwrap(), boot);
}

/// `POST path` of `body` through the router's HTTP API as test-a, with `key` as its
/// `Idempotency-Key`: the status and the body.
/// A worker that starts 2 s late; its `sleep` does not hold the listener.
const SLOW_START: &str = "sleep 2 3>&-\nexec WORKER \"$@\"\n";

#[test]
fn a_start_cut_off_leaves_one_worker_for_the_account() {
    let Some(rig) = Rig::wrapped(600, SLOW_START) else {
        return;
    };
    rig.sync();
    // A call whose caller goes while its worker starts.
    let head = format!(
        "POST /internal/v1/kept_bytes HTTP/1.1\r\nhost: pod\r\nx-wasmkernel-internal: {}\r\n\
         x-wasmkernel-account: test-a\r\ncontent-length: 0\r\n\r\n",
        rig.secret
    );
    let mut tcp = TcpStream::connect(rig.pod.addr).unwrap();
    tcp.write_all(head.as_bytes()).unwrap();
    let until = Instant::now() + Duration::from_secs(5);
    let mut cut = rig.processes("test-a");
    while cut.is_empty() && Instant::now() < until {
        thread::sleep(Duration::from_millis(20));
        cut = rig.processes("test-a");
    }
    assert_eq!(cut.len(), 1, "{cut:?}");
    drop(tcp);
    // Its process ends with it, and no worker entered the table.
    assert!(
        rig.no_process_within("test-a", Duration::from_secs(5)),
        "{:?} still run",
        rig.processes("test-a")
    );
    assert!(rig.workers().is_empty());

    // The next call starts the account's one worker.
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, named("t")).unwrap();
    let (pid, _) = rig.worker_of("test-a").unwrap();
    assert_ne!(pid, cut[0]);
    assert_eq!(rig.processes("test-a"), [pid]);
    assert_eq!(rig.workers().len(), 1);
    assert_eq!(svc.run(&a, "t", cmd("echo t")).unwrap().stdout, b"t\n");
}

#[test]
fn a_worker_killed_during_a_run_answers_busy() {
    let Some(rig) = Rig::new(600) else { return };
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, named("t")).unwrap();
    svc.create(&a, kept("k")).unwrap();
    // The router's HTTP API, for the status and the stored answer.
    let (app, stop, served) = serve_api(&rig, &svc);

    let (pid, _) = rig.worker_of("test-a").unwrap();
    let killer = thread::spawn(move || {
        thread::sleep(Duration::from_secs(2));
        kill(pid);
    });
    let begun = Instant::now();
    let run = r#"{"script": "sleep 10"}"#;
    let (status, body) = post(app, "/v1/sandboxes/t/run", run, Some("run-1"));
    killer.join().unwrap();
    assert!(
        begun.elapsed() < Duration::from_secs(9),
        "{:?}",
        begun.elapsed()
    );
    assert_eq!(status, 409, "{body}");
    assert_eq!(body["error"]["kind"], "busy");
    assert_eq!(
        body["error"]["message"],
        "the account's worker restarted; try again"
    );
    // The answer is stored: the same key replays it and runs nothing.
    let again = post(app, "/v1/sandboxes/t/run", run, Some("run-1"));
    assert_eq!(again, (status, body));
    assert!(rig.worker_of("test-a").is_none_or(|(p, _)| p == pid));
    // The temporary went with its worker; the kept one restores from its save.
    let (status, body) = post(app, "/v1/sandboxes/t/run", r#"{"script": "true"}"#, None);
    assert_eq!((status, &body["error"]["kind"]), (404, &"not-found".into()));
    let out = svc.run(&a, "k", cmd("echo back")).unwrap();
    assert_eq!(out.stdout, b"back\n", "{out:?}");
    assert_ne!(rig.worker_of("test-a").unwrap().0, pid);
    let _ = stop.send(());
    rig.rt.block_on(served).unwrap().unwrap();
}

#[test]
fn an_idle_worker_ends_and_comes_back() {
    let Some(rig) = Rig::new(3) else { return };
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, named("t")).unwrap();
    svc.create(&a, kept("k")).unwrap();
    let (pid, _) = rig.worker_of("test-a").unwrap();
    // A live sandbox keeps it running past its idle time.
    thread::sleep(Duration::from_secs(4));
    assert_eq!(rig.worker_of("test-a").map(|w| w.0), Some(pid));

    svc.delete(&a, "t").unwrap();
    svc.delete(&a, "k").unwrap();
    let begun = Instant::now();
    assert!(
        rig.gone_within("test-a", pid, Duration::from_secs(6)),
        "the worker still runs after {:?}",
        begun.elapsed()
    );
    // Its states are the supervisor's answer now; no worker starts for them.
    assert!(svc.list(&a).unwrap().is_empty());
    assert_eq!(rig.worker_of("test-a"), None);
    svc.create(&a, named("u")).unwrap();
    let (again, _) = rig.worker_of("test-a").unwrap();
    assert_ne!(again, pid);
    assert_eq!(svc.run(&a, "u", cmd("echo u")).unwrap().stdout, b"u\n");
}

/// A worker that ends 2 s after its SIGTERM, as one saving its sandboxes does. Its stdin stays
/// the supervisor's pipe (a builder waits on it), not the `/dev/null` of a background job.
const SLOW_EXIT: &str = "exec 4<&0\nWORKER \"$@\" <&4 4<&- &\nchild=$!\nexec 4<&-\n\
                         trap 'sleep 2; kill -TERM $child' TERM\nwait $child\nwait $child\n";

#[test]
fn a_call_while_its_worker_retires_runs_on_a_new_one() {
    let Some(rig) = Rig::wrapped(3, SLOW_EXIT) else {
        return;
    };
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, named("t")).unwrap();
    let (pid, _) = rig.worker_of("test-a").unwrap();
    svc.delete(&a, "t").unwrap();
    // Quiet for its idle time: out of the table at once, its process still ending.
    assert!(rig.gone_within("test-a", pid, Duration::from_secs(6)));
    assert_eq!(rig.processes("test-a"), [pid]);

    // A call now waits for that end, then runs on a new worker.
    svc.create(&a, named("u")).unwrap();
    let (again, _) = rig.worker_of("test-a").unwrap();
    assert_ne!(again, pid);
    assert_eq!(rig.processes("test-a"), [again]);
    assert_eq!(svc.run(&a, "u", cmd("echo u")).unwrap().stdout, b"u\n");
}

#[test]
fn a_call_whose_body_is_arriving_keeps_its_worker() {
    let Some(rig) = Rig::new(3) else { return };
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, named("t")).unwrap();
    svc.delete(&a, "t").unwrap();
    let (pid, _) = rig.worker_of("test-a").unwrap();
    // Its body comes slower than the idle time: in flight, though the worker has not begun it.
    let call = StatesCall {
        at: (&place(&rig)).into(),
        names: Vec::new(),
    };
    let body = serde_json::to_vec(&call).unwrap();
    let head = format!(
        "POST /internal/v1/states HTTP/1.1\r\nhost: pod\r\nx-wasmkernel-internal: {}\r\n\
         x-wasmkernel-account: test-a\r\ncontent-type: application/json\r\n\
         connection: close\r\ncontent-length: {}\r\n\r\n",
        rig.secret,
        body.len()
    );
    let mut tcp = TcpStream::connect(rig.pod.addr).unwrap();
    tcp.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    tcp.write_all(head.as_bytes()).unwrap();
    tcp.write_all(&body[..1]).unwrap();
    thread::sleep(Duration::from_secs(6));
    assert_eq!(rig.worker_of("test-a").map(|w| w.0), Some(pid));
    tcp.write_all(&body[1..]).unwrap();
    let mut answer = String::new();
    tcp.read_to_string(&mut answer).unwrap();
    assert!(answer.starts_with("HTTP/1.1 200 "), "{answer}");
    assert!(answer.ends_with(r#"{"states":[]}"#), "{answer}");

    // The worker that took it is still the account's.
    svc.create(&a, named("u")).unwrap();
    assert_eq!(rig.worker_of("test-a").map(|w| w.0), Some(pid));
}

/// The hosts `script` was refused, as names.
fn blocked(svc: &Service, caller: &Caller, name: &str, script: &str) -> Vec<String> {
    let out = svc.run(caller, name, cmd(script)).unwrap();
    let mut hosts: Vec<String> = out.blocked.into_iter().map(|(h, _)| h).collect();
    hosts.sort();
    hosts.dedup();
    hosts
}

#[test]
fn the_egress_is_replayed_to_a_new_worker() {
    let Some(rig) = Rig::new(600) else { return };
    let svc = rig.router();
    let x = |hosts: &[&str]| Caller {
        environment: "x".into(),
        hosts: hosts.iter().map(|h| h.to_string()).collect(),
        ..rig.account("test-a")
    };
    let wget =
        "for h in example.com example.net; do wget -q -T 5 -O /dev/null http://$h; done; true";
    // Stored before the account has a worker, and given to it before its first call.
    svc.update_hosts(&x(&["example.com"])).unwrap();
    svc.create(&x(&["example.com"]), kept("k")).unwrap();
    assert_eq!(
        blocked(&svc, &x(&["example.com"]), "k", wget),
        ["example.net"]
    );
    // A change, which the HTTP layer sends at each call, goes to the running worker.
    svc.update_hosts(&x(&["example.net"])).unwrap();
    assert_eq!(
        blocked(&svc, &x(&["example.net"]), "k", wget),
        ["example.com"]
    );
    let (pid, _) = rig.worker_of("test-a").unwrap();

    // Called once it is dead, mostly before the supervisor reaps it: the call finds its socket
    // closed, waits for its exit, and starts another, which has the latest list first.
    let (_, uid) = rig.worker_of("test-a").unwrap();
    let socket = rig.pod_dir.join("run").join(format!("{uid}.sock"));
    kill(pid);
    let until = Instant::now() + Duration::from_secs(5);
    while UnixStream::connect(&socket).is_ok() && Instant::now() < until {
        thread::sleep(Duration::from_millis(1));
    }
    assert_eq!(
        blocked(&svc, &x(&["example.net"]), "k", wget),
        ["example.com"]
    );
    assert_ne!(rig.worker_of("test-a").unwrap().0, pid);
}

#[test]
fn a_stop_saves_kept_sandboxes_for_the_next_supervisor() {
    let Some(mut rig) = Rig::new(600) else { return };
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, kept("k")).unwrap();
    svc.create(&a, named("t")).unwrap();
    // Written after the kept create's save: the stop saves it.
    svc.write_file(&a, "k", "/root/f", b"at stop\n".to_vec())
        .unwrap();
    let (pid, uid) = rig.worker_of("test-a").unwrap();
    let boot = rig.remote().boot_id(HOST).unwrap();

    rig.restart_pod();
    assert_ne!(rig.remote().boot_id(HOST).unwrap(), boot);
    assert!(rig.workers().is_empty());
    // A new supervisor: the router syncs it, its temporaries go, the kept one has its last state.
    assert_eq!(svc.read_file(&a, "k", "/root/f").unwrap(), b"at stop\n");
    let e = svc.run(&a, "t", cmd("true")).unwrap_err();
    assert!(matches!(e, ServiceError::NotFound(_)), "{e:?}");
    let (again, same) = rig.worker_of("test-a").unwrap();
    assert_ne!(again, pid);
    assert_eq!(same, uid);
}

/// A kernel set whose kernel, an empty module, compiles but boots nothing.
fn empty_set(dir: &Path) {
    fs::create_dir_all(dir).unwrap();
    let (kernel, image) = (b"\0asm\x01\0\0\0".as_slice(), b"image".as_slice());
    let sum = |bytes: &[u8]| hex(&Sha256::digest(bytes));
    let sums = format!("{}  smp.wasm\n{}  alpine.erofs\n", sum(kernel), sum(image));
    fs::write(dir.join("SHA256SUMS"), sums).unwrap();
    fs::write(dir.join("smp.wasm"), kernel).unwrap();
    fs::write(dir.join("alpine.erofs"), image).unwrap();
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn the_supervisor_answers_the_sync_calls_itself() {
    let set = TempDir::new();
    empty_set(&set.0);
    let rig = Rig::on(Some(&set.0), 600);
    let remote = rig.remote();
    let boot = remote.boot_id(HOST).unwrap();
    assert!(
        boot.len() == 16 && boot.bytes().all(|b| b.is_ascii_hexdigit()),
        "{boot}"
    );
    assert_eq!(rig.workers_with(None).0, 403);
    let at = place(&rig);
    // Before the sync every call is refused unrun, before its body: no worker starts.
    let new_boot = ServiceError::NewBoot(HOST.into());
    assert_eq!(remote.kept_bytes(&at, "k"), Err(new_boot.clone()));
    let head = format!(
        "POST /internal/v1/put_archive HTTP/1.1\r\nhost: pod\r\nx-wasmkernel-internal: {}\r\n\
         x-wasmkernel-account: test-a\r\ncontent-length: 300000000\r\n\r\n",
        rig.secret
    );
    let mut tcp = TcpStream::connect(rig.pod.addr).unwrap();
    tcp.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    tcp.write_all(head.as_bytes()).unwrap();
    let mut answer = String::new();
    tcp.read_to_string(&mut answer).unwrap();
    assert!(answer.starts_with("HTTP/1.1 503 "), "{answer}");
    assert!(answer.contains(r#""kind":"new-boot""#), "{answer}");
    remote
        .set_egress(HOST, "test-a", Network::Open, &["a.example".into()])
        .unwrap();
    assert!(rig.workers().is_empty());
    // `synced` names the process it syncs.
    assert_eq!(remote.synced(HOST, "0123456789abcdef"), Err(new_boot));
    remote.synced(HOST, &boot).unwrap();

    // An account with no worker: its states are the supervisor's answer, every name suspended.
    let names = ["k".to_string(), "t".to_string()];
    assert_eq!(remote.states(&at, &names), [StateView::Suspended; 2]);
    assert!(rig.workers().is_empty());
    // Any other call starts the account's worker: this end, of a name it does not have.
    remote.end(&at, "k").unwrap();
    let workers = rig.workers();
    assert_eq!(workers.len(), 1, "{workers:?}");
    assert_eq!(workers[0]["account"], "test-a");
    assert_eq!(workers[0]["uid"], 10_000);
    assert!(workers[0]["started_at"].as_u64().unwrap() > 1_700_000_000);
}
