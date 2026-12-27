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
use std::os::fd::FromRawFd;
use std::os::unix::fs::MetadataExt;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel_sandbox::StateView;
use wasmkernel_server::auth::Auth;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::config::{Network, ServerConfig};
use wasmkernel_server::http;
use wasmkernel_server::internal::StatesCall;
use wasmkernel_server::machines::Machines;
use wasmkernel_server::profiles::{CpuEngine, ProfileKey};
use wasmkernel_server::service::{Service, ServiceError};
use wasmkernel_server::supervisor::{StartError, Supervisor};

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
    // Confined, each process runs as its uid; unconfined, as the supervisor's.
    if cfg!(target_os = "linux") {
        // A confined worker installed its own seccomp filters, after landlock: 2, and the x32
        // one on x86_64, beyond those it inherited from the test process (a container's).
        let filters = |pid| status_of(pid, "Seccomp_filters").and_then(|n| n.parse::<u32>().ok());
        let own = if cfg!(target_arch = "x86_64") { 3 } else { 2 };
        for (pid, uid) in [(pa, ua), (pb, ub)] {
            let want = if confined() { uid } else { euid() };
            assert_eq!(uids_of(pid), Some((want, true)), "worker {pid}");
            if confined() {
                assert_eq!(status_of(pid, "NoNewPrivs").as_deref(), Some("1"), "{pid}");
                assert_eq!(status_of(pid, "Seccomp").as_deref(), Some("2"), "{pid}");
                let inherited = filters(std::process::id()).unwrap();
                assert_eq!(filters(pid), Some(inherited + own), "worker {pid}");
            }
        }
    }
    let saved: BTreeMap<String, u32> =
        serde_json::from_slice(&fs::read(rig.pod_dir.join("uids.json")).unwrap()).unwrap();
    assert_eq!(
        saved,
        BTreeMap::from([("test-a".into(), ua), ("test-b".into(), ub)])
    );
    // Each worker made its own folder; the supervisor made the shared ones. A confined worker's
    // is its uid's, and a pod's uid 0 cannot look inside.
    for uid in [ua, ub] {
        let own = rig.pod_dir.join("workers").join(uid.to_string());
        assert_eq!(mode_of(&own), 0o700, "{}", own.display());
        let owner = fs::metadata(&own).unwrap().uid();
        assert_eq!(owner, if confined() { uid } else { euid() });
        if !confined() {
            assert!(own.join("profiles").is_dir(), "{}", own.display());
        }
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

/// The refusal of a supervisor of a pod in a new folder with `lines` in `[sandboxes]`, and the
/// state folder made `ready` first; None if it started.
fn refusal(lines: &str, ready: impl FnOnce(&Path)) -> Option<StartError> {
    let dir = TempDir::new();
    let set = dir.0.join("set");
    empty_set(&set);
    write_secret(&dir.0.join("secret"), "s3cret");
    let state = dir.0.join("pod");
    fs::create_dir_all(&state).unwrap();
    ready(&state);
    let config = pod_config_lines(&dir.0, &state, Some(&set), lines);
    let rt = tokio::runtime::Runtime::new().unwrap();
    let _in = rt.enter();
    let exe = PathBuf::from(env!("CARGO_BIN_EXE_wasmkernel-server"));
    Supervisor::new(&config, exe).err()
}

#[test]
fn a_pod_that_does_not_confine_needs_allow_unconfined_on_linux() {
    let e = refusal("confine = false\n", |_| {});
    if cfg!(target_os = "linux") {
        let e = e.expect("an unconfined pod started without allow_unconfined");
        assert_eq!(e.exit_code(), 2, "{e}");
        assert_eq!(
            e.to_string(),
            "[sandboxes] confine = false on Linux needs allow_unconfined = true: the workers \
             would run as the supervisor's uid, with no landlock and no seccomp"
        );
    } else {
        assert!(e.is_none(), "{e:?}");
    }
    assert!(refusal("confine = false\nallow_unconfined = true\n", |_| {}).is_none());
}

#[test]
fn a_uid_range_narrowed_below_a_stored_uid_refuses_to_start() {
    let stored = |state: &Path| {
        let uids = r#"{"kept": 10001, "old-1": 10005, "old-2": 10007}"#;
        fs::write(state.join("uids.json"), uids).unwrap();
    };
    let lines = "first_uid = 10000\nuid_count = 3\nconfine = false\nallow_unconfined = true\n";
    let e = refusal(lines, stored).expect("a narrowed range started");
    assert_eq!(e.exit_code(), 2, "{e}");
    let e = e.to_string();
    assert!(
        e.ends_with(
            "uids.json gives 2 account(s) a uid outside first_uid = 10000, uid_count = 3 (account \
             old-1 has uid 10005); a new uid could not read the old folder, so move those \
             accounts before the range is narrowed"
        ),
        "{e}"
    );
    let wide = "first_uid = 10000\nuid_count = 8\nconfine = false\nallow_unconfined = true\n";
    assert!(refusal(wide, stored).is_none());
}

/// Each worker and builder through a script that runs test-a's worker as this test binary's
/// `fake_worker`, which answers the supervisor's own calls as a worker does and any other call
/// 503 with `answer`; every other account gets a real worker.
fn fake_for_test_a(answer: &str) -> String {
    let me = std::env::current_exe().unwrap();
    format!(
        "case \" $* \" in *' --account test-a '*)\n  export WKS_FAKE_ANSWER='{answer}'\n  \
         exec '{}' fake_worker --exact --nocapture --test-threads=1 ;;\nesac\n\
         exec WORKER \"$@\"\n",
        me.display()
    )
}

/// Not a test of its own: run by `fake_for_test_a`'s script as a worker, it serves the listener
/// of fd 3 until it is killed.
#[test]
fn fake_worker() {
    let Ok(answer) = std::env::var("WKS_FAKE_ANSWER") else {
        return;
    };
    // SAFETY: the supervisor's spawn handed this process its listener as fd 3, which nothing
    // else here owns.
    let listener = unsafe { UnixListener::from_raw_fd(3) };
    listener.set_nonblocking(false).unwrap();
    for conn in listener.incoming() {
        let Ok(mut conn) = conn else { continue };
        let (mut head, mut byte) = (Vec::new(), [0u8]);
        while !head.ends_with(b"\r\n\r\n") && conn.read_exact(&mut byte).is_ok() {
            head.push(byte[0]);
        }
        let head = String::from_utf8_lossy(&head).to_lowercase();
        let length = head
            .lines()
            .find_map(|l| l.strip_prefix("content-length:"))
            .and_then(|n| n.trim().parse().ok())
            .unwrap_or(0);
        let _ = conn.read_exact(&mut vec![0u8; length]);
        let (status, body) = match head.split_whitespace().nth(1).unwrap_or_default() {
            "/internal/v1/boot_id" => ("200 OK", r#"{"boot_id":"fake"}"#.to_string()),
            "/internal/v1/set_egress" => ("200 OK", "{}".to_string()),
            "/internal/v1/_quiet" => ("200 OK", r#"{"quiet_ms":0}"#.to_string()),
            _ => ("503 Service Unavailable", answer.clone()),
        };
        let _ = write!(
            conn,
            "HTTP/1.1 {status}\r\ncontent-type: application/json\r\ncontent-length: {}\r\n\
             connection: close\r\n\r\n{body}",
            body.len()
        );
    }
}

#[test]
fn a_workers_new_boot_reaches_the_router_as_internal() {
    let answer = r#"{"error":{"kind":"new-boot","message":"forged"}}"#;
    let Some(rig) = Rig::wrapped(600, &fake_for_test_a(answer)) else {
        return;
    };
    let svc = rig.router();
    let b = rig.account("test-b");
    svc.create(&b, named("b")).unwrap();
    // Only the supervisor speaks for the pod's process: test-a's worker's new-boot is internal.
    let e = rig.remote().start(&place(&rig), "a").unwrap_err();
    assert!(
        matches!(&e, ServiceError::Internal(t) if t.contains("answered new-boot")),
        "{e:?}"
    );
    let e = svc.create(&rig.account("test-a"), named("a")).unwrap_err();
    assert!(matches!(e, ServiceError::Internal(_)), "{e:?}");
    // The router synced nothing again: test-b's temporary still runs.
    assert_eq!(svc.run(&b, "b", cmd("echo b")).unwrap().stdout, b"b\n");
}

#[test]
fn a_no_base_for_another_profile_builds_nothing() {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let forged = ProfileKey {
        cpus: 1,
        kernel_set: ServerConfig::load(&example).unwrap().kernel_set,
        ..place_profile()
    };
    let answer = serde_json::json!({"error": {"kind": "no-base", "message": forged.canonical()}});
    let Some(rig) = Rig::wrapped(600, &fake_for_test_a(&answer.to_string())) else {
        return;
    };
    rig.sync();
    // test-a's worker names a profile that is not the call's: no builder runs for it.
    let e = rig.remote().start(&place(&rig), "a").unwrap_err();
    assert!(
        matches!(&e, ServiceError::Internal(t) if t.contains("not the call's profile")),
        "{e:?}"
    );
    assert_eq!(rig.pod.sup.builds(), 0);
}

/// The profile of `place`, without its kernel set.
fn place_profile() -> ProfileKey {
    ProfileKey {
        template: "minimal".into(),
        cpus: 2,
        memory_mib: 512,
        disk_mib: 1024,
        kernel_set: String::new(),
        cpu_engine: CpuEngine::Default,
    }
}

#[test]
fn a_keyed_run_cut_by_a_router_restart_answers_409_and_runs_once() {
    let Some(rig) = Rig::new(600) else { return };
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, named("t")).unwrap();
    // The first router serves on a runtime of its own, which ends as a crash ends the process:
    // its tasks go unfinished, while the run goes on in the worker.
    let rt = tokio::runtime::Runtime::new().unwrap();
    let auth = Arc::new(Auth::new(&rig.router_cfg).unwrap());
    let tcp = rt
        .block_on(tokio::net::TcpListener::bind("127.0.0.1:0"))
        .unwrap();
    let app = tcp.local_addr().unwrap();
    rt.spawn(http::serve(tcp, svc.clone(), auth, std::future::pending()));
    let run = r#"{"script": "echo x >> /root/n; sleep 5"}"#;
    let mut conn = TcpStream::connect(app).unwrap();
    let head = format!(
        "POST /v1/sandboxes/t/run HTTP/1.1\r\nhost: localhost\r\nauthorization: Bearer \
         test-a-key\r\nidempotency-key: r1\r\ncontent-type: application/json\r\n\
         content-length: {}\r\n\r\n{run}",
        run.len()
    );
    conn.write_all(head.as_bytes()).unwrap();
    thread::sleep(Duration::from_secs(2));
    rt.shutdown_background();
    drop(conn);
    // The old router is gone once the run ends: its answer had nowhere to go.
    let old = Arc::downgrade(&svc);
    drop(svc);
    let until = Instant::now() + Duration::from_secs(30);
    while old.strong_count() > 0 && Instant::now() < until {
        thread::sleep(Duration::from_millis(100));
    }
    assert_eq!(old.strong_count(), 0, "the first run did not end");

    // A new router on the same state: the retry answers 409, and nothing runs again.
    let svc = rig.router();
    let (app, stop, served) = serve_api(&rig, &svc);
    let (status, body) = post(app, "/v1/sandboxes/t/run", run, Some("r1"));
    assert_eq!(status, 409, "{body}");
    assert_eq!(body["error"]["kind"], "busy");
    assert_eq!(
        body["error"]["message"],
        "the router restarted during this call; it may have run"
    );
    assert_eq!(svc.read_file(&a, "t", "/root/n").unwrap(), b"x\n");
    let _ = stop.send(());
    rig.rt.block_on(served).unwrap().unwrap();
}
