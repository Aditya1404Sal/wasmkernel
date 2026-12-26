// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The two processes in one test: a `sandboxes` server (the internal API over `LocalMachines`)
//! on 127.0.0.1, and a router `Service` whose `RemoteMachines` calls it. Each test has its own
//! folders: the router's state and the pod's. The tests that boot sandboxes need the kernel set.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use tokio::runtime::Runtime;
use tokio::sync::oneshot;
use tokio::task::JoinHandle;
use wasmkernel_sandbox::{Exit, StateView};
use wasmkernel_server::auth::Auth;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::{Network, ServerConfig};
use wasmkernel_server::guest_http::{HttpAnswer, HttpCall};
use wasmkernel_server::internal::{self, InternalApi, PlaceWire};
use wasmkernel_server::local::LocalMachines;
use wasmkernel_server::machines::{Machines, Place};
use wasmkernel_server::names;
use wasmkernel_server::profiles::{CpuEngine, ProfileKey};
use wasmkernel_server::remote::RemoteMachines;
use wasmkernel_server::service::{RunRequest, Service, ServiceError};
use wasmkernel_server::settings::Requested;
use wasmkernel_server::{http, tls};

const HOST: &str = "sandboxes-0";

/// A fresh folder (mode 0700), removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new() -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-remote-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::DirBuilder::new().mode(0o700).create(&d).unwrap();
        TempDir(d)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// The example config with `state_dir` at `dir`, and the kernel set `set` when there is one.
fn config(dir: &Path, set: Option<&Path>) -> ServerConfig {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut cfg = ServerConfig::load(&example).unwrap();
    cfg.state_dir = dir.to_path_buf();
    if let Some(set) = set {
        cfg.kernel_sets
            .insert(cfg.kernel_set.clone(), set.to_path_buf());
    }
    cfg
}

/// A running `sandboxes` server.
struct Pod {
    addr: SocketAddr,
    local: Arc<LocalMachines>,
    api: Arc<InternalApi>,
    stop: Option<oneshot::Sender<()>>,
    served: Option<JoinHandle<std::io::Result<()>>>,
}

/// The pod and the router's parts. The router's `Service` is made by `router`.
struct Rig {
    rt: Runtime,
    pod_cfg: ServerConfig,
    router_cfg: ServerConfig,
    secret: String,
    pod: Pod,
    _dir: TempDir,
}

impl Rig {
    /// None after the skip line when `WASMKERNEL_TEST_SET` is not set.
    fn new() -> Option<Rig> {
        let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") else {
            eprintln!("skipped: set WASMKERNEL_TEST_SET");
            return None;
        };
        Some(Rig::on(Some(Path::new(&set))))
    }

    /// A rig whose pod boots no sandbox.
    fn on(set: Option<&Path>) -> Rig {
        let dir = TempDir::new();
        let pod_cfg = config(&dir.0.join("pod"), set);
        let router_cfg = config(&dir.0.join("router"), set);
        let rt = Runtime::new().unwrap();
        let secret = names::random_hex(32);
        let pod = start_pod(&rt, &pod_cfg, &secret, "127.0.0.1:0".parse().unwrap());
        Rig {
            rt,
            pod_cfg,
            router_cfg,
            secret,
            pod,
            _dir: dir,
        }
    }

    fn remote(&self) -> Arc<RemoteMachines> {
        let url = format!("http://{}", self.pod.addr);
        let hosts = BTreeMap::from([(HOST.to_string(), url)]);
        Arc::new(RemoteMachines::new(hosts, self.secret.clone()))
    }

    /// The router's `Service`, started as router mode starts it: no temporary sandbox goes.
    fn router(&self) -> Service {
        let remote: Arc<dyn Machines> = self.remote();
        let clock = Arc::new(SystemClock);
        Service::start_with(self.router_cfg.clone(), clock, remote, false)
    }

    /// A new `sandboxes` process on the same address and folder: the old one stops as SIGTERM
    /// stops it, saving the running sandboxes it knows as kept.
    fn restart_pod(&mut self) {
        let addr = self.pod.addr;
        self.stop_pod();
        self.pod = start_pod(&self.rt, &self.pod_cfg, &self.secret, addr);
    }

    fn stop_pod(&mut self) {
        if let Some(stop) = self.pod.stop.take() {
            let _ = stop.send(());
        }
        if let Some(served) = self.pod.served.take() {
            self.rt.block_on(served).unwrap().unwrap();
        }
        self.pod.api.shutdown();
    }

    fn account(&self, id: &str) -> Caller {
        let cfg = &self.router_cfg;
        Caller::from_account(cfg.accounts.iter().find(|a| a.id == id).unwrap(), cfg)
    }
}

impl Drop for Rig {
    fn drop(&mut self) {
        self.stop_pod();
    }
}

fn start_pod(rt: &Runtime, cfg: &ServerConfig, secret: &str, addr: SocketAddr) -> Pod {
    let local = Arc::new(LocalMachines::start(
        Arc::new(cfg.clone()),
        Arc::new(SystemClock),
    ));
    let api = InternalApi::new(local.clone(), secret);
    let listener = rt.block_on(tokio::net::TcpListener::bind(addr)).unwrap();
    let addr = listener.local_addr().unwrap();
    let (stop, stopped) = oneshot::channel::<()>();
    let served = rt.spawn(internal::serve(listener, api.clone(), async {
        let _ = stopped.await;
    }));
    Pod {
        addr,
        local,
        api,
        stop: Some(stop),
        served: Some(served),
    }
}

fn cmd(script: &str) -> RunRequest {
    RunRequest {
        script: script.into(),
        ..Default::default()
    }
}

fn named(name: &str) -> Requested {
    Requested {
        name: Some(name.into()),
        ..Default::default()
    }
}

#[test]
fn create_run_files_fork_keep_delete_through_the_pod() {
    let Some(rig) = Rig::new() else { return };
    let svc = rig.router();
    let (a, b) = (rig.account("test-a"), rig.account("test-b"));
    let sb = svc.create(&a, named("a")).unwrap();
    assert_eq!((sb.name.as_str(), sb.keep), ("a", false));
    assert_eq!(sb.state, StateView::Running);

    // Both streams, the exit code and bytes that are not UTF-8 cross the wire as they are.
    let out = svc
        .run(
            &a,
            "a",
            cmd("echo out; echo err >&2; printf '\\377\\000' > /root/bin; exit 3"),
        )
        .unwrap();
    assert_eq!(out.exit, Exit::Status(3), "{out:?}");
    assert_eq!(
        (out.stdout.as_slice(), out.stderr.as_slice()),
        (&b"out\n"[..], &b"err\n"[..])
    );
    assert_eq!(
        svc.run(&a, "a", cmd("cat /root/bin")).unwrap().stdout,
        [0xff, 0]
    );
    let as_user = RunRequest {
        as_user: true,
        ..cmd("id -un")
    };
    assert_eq!(svc.run(&a, "a", as_user).unwrap().stdout, b"user\n");
    let short = RunRequest {
        timeout: Some(1000),
        ..cmd("sleep 5")
    };
    assert_eq!(svc.run(&a, "a", short).unwrap().exit, Exit::TimedOut);
    // The pod's egress table has test-a's list, and its refusals come back with the run.
    let out = svc
        .run(&a, "a", cmd("wget -q -T 5 -O- http://example.com || true"))
        .unwrap();
    assert!(
        out.blocked.iter().any(|(host, _)| host == "example.com"),
        "{out:?}"
    );

    assert_eq!(svc.write_file(&a, "a", "/root/f", b"one\n".to_vec()), Ok(4));
    assert_eq!(svc.read_file(&a, "a", "/root/f").unwrap(), b"one\n");
    let e = svc.read_file(&a, "a", "/root/nope").unwrap_err();
    assert!(matches!(e, ServiceError::File(_)), "{e:?}");

    let child = svc.fork(&a, "a", Some("b".into())).unwrap();
    assert_eq!((child.name.as_str(), child.keep), ("b", false));
    assert_eq!(svc.read_file(&a, "b", "/root/f").unwrap(), b"one\n");
    assert!(svc.keep(&a, "b").unwrap() > 0);
    let list = svc.list(&a).unwrap();
    let seen: Vec<_> = list
        .iter()
        .map(|v| (v.name.as_str(), v.keep, v.state))
        .collect();
    assert_eq!(
        seen,
        [
            ("a", false, StateView::Running),
            ("b", true, StateView::Running)
        ]
    );
    let usage = svc.account_view(&a).unwrap().usage;
    assert_eq!((usage.live, usage.kept), (2, 1));
    assert!(usage.kept_bytes > 0, "{usage:?}");

    let e = svc.create(&a, named("a")).unwrap_err();
    assert!(matches!(e, ServiceError::NameTaken(_)), "{e:?}");
    let e = svc.fork(&a, "a", Some("b".into())).unwrap_err();
    assert!(matches!(e, ServiceError::NameTaken(_)), "{e:?}");
    // Another account sees none of them.
    let e = svc.read_file(&b, "a", "/root/f").unwrap_err();
    assert!(matches!(e, ServiceError::NotFound(_)), "{e:?}");
    assert!(svc.list(&b).unwrap().is_empty());

    let k = svc
        .create(
            &a,
            Requested {
                keep: true,
                ..named("k")
            },
        )
        .unwrap();
    assert!(k.keep);
    for name in ["a", "b", "k"] {
        svc.delete(&a, name).unwrap();
        let e = svc.show(&a, name).unwrap_err();
        assert!(matches!(e, ServiceError::NotFound(_)), "{name}: {e:?}");
    }
    assert!(svc.list(&a).unwrap().is_empty());
    assert_eq!(svc.account_view(&a).unwrap().usage.kept_bytes, 0);
}

/// S2's offline HTTP server, from BusyBox alone, detached so it outlives the run that starts it.
const WEB: &str = r#"setsid nc -lk -p 8080 -e sh -c 'while read -r l && [ -n "${l%?}" ]; do :; done; printf "HTTP/1.0 200 OK\r\nContent-Length: 3\r\n\r\nok\n"' >/dev/null 2>&1 < /dev/null &"#;

/// `http`, again every 200 ms while nothing listens on the port yet, for up to 10 s.
fn http_once_listening(
    svc: &Service,
    caller: &Caller,
    name: &str,
    call: &HttpCall,
) -> Result<HttpAnswer, ServiceError> {
    let until = Instant::now() + Duration::from_secs(10);
    loop {
        match svc.http(caller, name, call.clone()) {
            Err(ServiceError::NothingListens(_)) if Instant::now() < until => {
                thread::sleep(Duration::from_millis(200));
            }
            other => return other,
        }
    }
}

/// A tar of `(name, data)` files.
fn tar_of(files: &[(String, Vec<u8>)]) -> Vec<u8> {
    let mut b = tar::Builder::new(Vec::new());
    for (name, data) in files {
        let mut h = tar::Header::new_gnu();
        h.set_mode(0o644);
        h.set_size(data.len() as u64);
        b.append_data(&mut h, name, data.as_slice()).unwrap();
    }
    b.into_inner().unwrap()
}

/// The regular files of a tar by name, without a leading `./`.
fn files_of(tar: &[u8]) -> BTreeMap<String, Vec<u8>> {
    let mut archive = tar::Archive::new(tar);
    let mut files = BTreeMap::new();
    for entry in archive.entries().unwrap() {
        let mut entry = entry.unwrap();
        if entry.header().entry_type() != tar::EntryType::Regular {
            continue;
        }
        let name = String::from_utf8(entry.path_bytes().into_owned()).unwrap();
        let mut data = Vec::new();
        entry.read_to_end(&mut data).unwrap();
        files.insert(name.trim_start_matches("./").to_string(), data);
    }
    files
}

#[test]
fn http_and_archives_through_the_pod() {
    let Some(rig) = Rig::new() else { return };
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, named("web")).unwrap();
    assert_eq!(svc.run(&a, "web", cmd(WEB)).unwrap().exit, Exit::Status(0));
    let get = HttpCall::default();
    let want = HttpAnswer {
        status: 200,
        headers: vec![("Content-Length".into(), "3".into())],
        body: b"ok\n".to_vec(),
        truncated: false,
    };
    assert_eq!(http_once_listening(&svc, &a, "web", &get), Ok(want));
    let e = svc
        .http(&a, "web", HttpCall { port: 8081, ..get })
        .unwrap_err();
    let refused = "nothing listens on port 8081 in sandbox web";
    assert_eq!(e, ServiceError::NothingListens(refused.into()));

    let mut files: Vec<(String, Vec<u8>)> = (0..50)
        .map(|i| (format!("src/f{i:02}"), format!("source {i}\n").into_bytes()))
        .collect();
    files.push(("bin".into(), vec![0xff, 0, 0xfe]));
    let bytes = files.iter().map(|(_, data)| data.len() as u64).sum();
    let pushed = svc.put_archive(&a, "web", "proj", tar_of(&files), false);
    assert_eq!(pushed, Ok((51, bytes)));
    let build = RunRequest {
        as_user: true,
        ..cmd("cd proj && mkdir out && for f in src/*; do cp \"$f\" out/; done && cp bin out/")
    };
    assert_eq!(svc.run(&a, "web", build).unwrap().exit, Exit::Status(0));
    let (tar, entries) = svc.get_archive(&a, "web", "proj/out").unwrap();
    assert_eq!(entries, 52, "the folder and its 51 files");
    let got = files_of(&tar);
    assert_eq!(got.len(), 51);
    assert_eq!(got["bin"], [0xff, 0, 0xfe]);
    assert_eq!(got["f07"], b"source 7\n");
    let e = svc.get_archive(&a, "web", "nope").unwrap_err();
    let missing = "no file or folder nope in sandbox web";
    assert_eq!(e, ServiceError::NotFound(missing.into()));
}

/// One call of the internal API with `secret` (none: no header): its status, its boot header
/// and its body.
fn internal_call(
    addr: SocketAddr,
    method: &str,
    secret: Option<&str>,
) -> (u16, Option<String>, serde_json::Value) {
    internal_post(addr, &format!("/internal/v1/{method}"), secret, None, b"{}")
}

/// A `POST` of `body` to `path` with `secret` and `account` when given.
fn internal_post(
    addr: SocketAddr,
    path: &str,
    secret: Option<&str>,
    account: Option<&str>,
    body: &[u8],
) -> (u16, Option<String>, serde_json::Value) {
    let agent: ureq::Agent = ureq::Agent::config_builder()
        .http_status_as_error(false)
        .build()
        .into();
    let mut req = agent.post(format!("http://{addr}{path}"));
    if let Some(secret) = secret {
        req = req.header("x-wasmkernel-internal", secret);
    }
    if let Some(account) = account {
        req = req.header("x-wasmkernel-account", account);
    }
    let mut resp = req.send(body).unwrap();
    let boot = resp
        .headers()
        .get("x-wasmkernel-boot")
        .map(|v| v.to_str().unwrap().to_string());
    let body = resp.body_mut().read_to_vec().unwrap();
    let body = serde_json::from_slice(&body).unwrap_or(serde_json::Value::Null);
    (resp.status().as_u16(), boot, body)
}

#[test]
fn a_missing_or_wrong_secret_is_403() {
    let rig = Rig::on(None);
    let addr = rig.pod.addr;
    let wrong = names::random_hex(32);
    for (method, secret) in [
        ("boot_id", None),
        ("boot_id", Some(wrong.as_str())),
        ("boot_id", Some("")),
        ("run", Some(&rig.secret[..63])),
    ] {
        let (status, _, body) = internal_call(addr, method, secret);
        assert_eq!(status, 403, "{method} {secret:?}: {body}");
        assert_eq!(body["error"]["kind"], "forbidden", "{body}");
        assert!(!body.to_string().contains(&rig.secret[..8]), "{body}");
    }
    // A route the API does not have is behind the secret too.
    let (status, _, body) = internal_post(addr, "/internal/v2/boot_id", None, None, b"{}");
    assert_eq!((status, &body["error"]["kind"]), (403, &"forbidden".into()));
    // With the secret, a call whose account header is not its owner's account is refused.
    let end = serde_json::json!({"at": place(&rig.pod_cfg), "name": "k"}).to_string();
    let path = "/internal/v1/end";
    let (status, _, body) = internal_post(
        addr,
        path,
        Some(&rig.secret),
        Some("test-b"),
        end.as_bytes(),
    );
    assert_eq!((status, &body["error"]["kind"]), (500, &"internal".into()));
    let (status, _, body) = internal_post(addr, path, Some(&rig.secret), None, end.as_bytes());
    assert_eq!((status, &body["error"]["kind"]), (500, &"internal".into()));
    let (status, boot, body) = internal_call(addr, "boot_id", Some(&rig.secret));
    assert_eq!(status, 200, "{body}");
    let boot = boot.unwrap();
    assert_eq!(body["boot_id"], boot.as_str());
    assert!(
        boot.len() == 16 && boot.bytes().all(|b| b.is_ascii_hexdigit()),
        "{boot}"
    );

    // The router's machines with another secret get no answer they can use.
    let url = format!("http://{addr}");
    let hosts = BTreeMap::from([(HOST.to_string(), url)]);
    let refused = RemoteMachines::new(hosts, wrong.clone()).boot_id(HOST);
    let e = refused.unwrap_err();
    assert!(
        matches!(&e, ServiceError::Internal(t) if t.contains("403") && !t.contains(&wrong)),
        "{e:?}"
    );
    assert_eq!(rig.remote().boot_id(HOST).unwrap(), boot);
}

/// test-a's place in a small profile on the pod.
fn place(cfg: &ServerConfig) -> PlaceWire {
    let at = Place {
        host: HOST.into(),
        profile: ProfileKey {
            template: "minimal".into(),
            cpus: 2,
            memory_mib: 512,
            disk_mib: 1024,
            kernel_set: cfg.kernel_set.clone(),
            cpu_engine: CpuEngine::Default,
        },
        owner_key: "test-a".into(),
        plan: "dev".into(),
    };
    PlaceWire::from(&at)
}

#[test]
fn a_new_process_refuses_calls_until_synced() {
    let rig = Rig::on(None);
    let remote = rig.remote();
    let at = Place::from(place(&rig.pod_cfg));
    let new_boot = ServiceError::NewBoot(HOST.into());
    assert_eq!(remote.kept_bytes(&at, "k"), Err(new_boot.clone()));
    assert_eq!(
        remote.read_file(&at, "k", true, "/f"),
        Err(new_boot.clone())
    );
    // The four calls that pass before the sync; `end` opens the profile, which has no kernel.
    remote
        .set_egress(HOST, "test-a", Network::Open, &["a.example".into()])
        .unwrap();
    let ended = remote.end(&at, "k");
    assert!(
        matches!(&ended, Err(ServiceError::Internal(t)) if t.contains("kernel set")),
        "{ended:?}"
    );
    let boot = remote.boot_id(HOST).unwrap();
    // `synced` names the process it syncs; another process refuses it.
    assert_eq!(remote.synced(HOST, "0123456789abcdef"), Err(new_boot));
    remote.synced(HOST, &boot).unwrap();
    let table = rig.pod.local.egress_table();
    assert_eq!(
        table.get("test-a"),
        Some((Network::Open, vec!["a.example".to_string()]))
    );
    // Synced: the call runs, and finds no saved state of `k`.
    let e = remote.kept_bytes(&at, "k").unwrap_err();
    assert!(
        matches!(&e, ServiceError::Internal(t) if t.contains("were not measured")),
        "{e:?}"
    );
    // A host that does not answer is busy, and its states are all suspended.
    let hosts = BTreeMap::from([(HOST.to_string(), "http://127.0.0.1:1".to_string())]);
    let gone = RemoteMachines::new(hosts, rig.secret.clone());
    let e = gone.kept_bytes(&at, "k").unwrap_err();
    assert!(
        matches!(&e, ServiceError::Busy(t) if t.starts_with("the sandbox host sandboxes-0 did not answer: ")),
        "{e:?}"
    );
    let names = ["k".to_string(), "t".to_string()];
    assert_eq!(gone.states(&at, &names), [StateView::Suspended; 2]);
}

/// The answer to a request of `head` alone, its body never sent: what came back before the
/// server closed, or the read error after 10 s.
fn answer_to_head(addr: SocketAddr, head: &str) -> std::io::Result<String> {
    let mut tcp = TcpStream::connect(addr)?;
    tcp.set_read_timeout(Some(Duration::from_secs(10)))?;
    tcp.write_all(head.as_bytes())?;
    let mut answer = String::new();
    tcp.read_to_string(&mut answer)?;
    Ok(answer)
}

#[test]
fn a_refused_call_reads_no_body() {
    let rig = Rig::on(None);
    // The refusal comes before the body: these 300 MB are never sent.
    let head = format!(
        "POST /internal/v1/put_archive HTTP/1.1\r\nhost: pod\r\nx-wasmkernel-internal: {}\r\n\
         x-wasmkernel-account: test-a\r\ncontent-length: 300000000\r\n\r\n",
        rig.secret
    );
    let answer = answer_to_head(rig.pod.addr, &head).unwrap();
    assert!(answer.starts_with("HTTP/1.1 503 "), "{answer}");
    assert!(answer.contains(r#""kind":"new-boot""#), "{answer}");
    // The router's machines ask before they upload, so a refused tar still reads as new-boot.
    let tar = vec![0u8; 64 << 20];
    let at = Place::from(place(&rig.pod_cfg));
    let limit = Duration::from_secs(5);
    let refused = rig
        .remote()
        .put_archive(&at, "k", true, "/root", &tar, false, limit);
    assert_eq!(refused, Err(ServiceError::NewBoot(HOST.into())));
}

#[test]
fn a_router_restart_keeps_live_temporaries() {
    let Some(rig) = Rig::new() else { return };
    let a = rig.account("test-a");
    let boot = rig.remote().boot_id(HOST).unwrap();
    let svc = rig.router();
    svc.create(&a, named("t")).unwrap();
    svc.write_file(&a, "t", "/root/f", b"live\n".to_vec())
        .unwrap();
    svc.shutdown();
    drop(svc);

    let svc = rig.router();
    let out = svc.run(&a, "t", cmd("cat /root/f")).unwrap();
    assert_eq!(out.stdout, b"live\n", "{out:?}");
    assert!(!svc.show(&a, "t").unwrap().keep);
    assert_eq!(rig.remote().boot_id(HOST).unwrap(), boot);
}

#[test]
fn a_new_boot_id_drops_temporaries_and_replays_hosts() {
    let Some(mut rig) = Rig::new() else { return };
    let svc = rig.router();
    let x = Caller {
        environment: "x".into(),
        hosts: vec!["example.com".into()],
        ..rig.account("test-a")
    };
    svc.update_hosts(&x).unwrap();
    svc.create(&x, named("t")).unwrap();
    let kept = Requested {
        keep: true,
        ..named("k")
    };
    svc.create(&x, kept).unwrap();
    // Written after the kept create's save: the stop of the pod saves it.
    svc.write_file(&x, "k", "/root/f", b"kept\n".to_vec())
        .unwrap();
    let boot = rig.remote().boot_id(HOST).unwrap();

    rig.restart_pod();
    assert_ne!(rig.remote().boot_id(HOST).unwrap(), boot);
    let table = rig.pod.local.egress_table();
    assert_eq!(table.get("test-a:x"), None);

    let e = svc.run(&x, "t", cmd("true")).unwrap_err();
    assert_eq!(e, ServiceError::NotFound("sandbox t has ended".into()));
    assert!(matches!(svc.show(&x, "t"), Err(ServiceError::NotFound(_))));
    assert_eq!(svc.read_file(&x, "k", "/root/f").unwrap(), b"kept\n");
    assert!(svc.show(&x, "k").unwrap().keep);
    // The sync sent every list in force: the environment's, and key mode's from its TOML.
    let list = |hosts: &[&str]| {
        Some((
            Network::Mirrors,
            hosts.iter().map(|h| h.to_string()).collect(),
        ))
    };
    assert_eq!(table.get("test-a:x"), list(&["example.com"]));
    assert_eq!(table.get("test-a"), list(&["example.org"]));
    assert_eq!(table.get("test-b"), list(&[]));
}

#[test]
fn the_router_serves_https_with_the_configured_cert() {
    let dir = TempDir::new();
    let cfg = config(&dir.0, None);
    let rt = Runtime::new().unwrap();
    let made = rcgen::generate_simple_self_signed(vec!["localhost".to_string()]).unwrap();
    let (cert, key) = (dir.0.join("tls.crt"), dir.0.join("tls.key"));
    fs::write(&cert, made.cert.pem()).unwrap();
    fs::write(&key, made.signing_key.serialize_pem()).unwrap();
    let svc = Arc::new(Service::new(cfg.clone(), Arc::new(SystemClock)));
    let auth = Arc::new(Auth::new(&cfg).unwrap());
    let tcp = rt
        .block_on(tokio::net::TcpListener::bind("127.0.0.1:0"))
        .unwrap();
    let port = tcp.local_addr().unwrap().port();
    let listener = {
        let _in = rt.enter();
        tls::TlsListener::new(tcp, &cert, &key).unwrap()
    };
    let (stop, stopped) = oneshot::channel::<()>();
    let served = rt.spawn(http::serve(listener, svc, auth, async {
        let _ = stopped.await;
    }));

    // A client that never sends its hello holds no accept.
    let _silent = TcpStream::connect(("127.0.0.1", port)).unwrap();
    let pem = fs::read(&cert).unwrap();
    let root = ureq::tls::Certificate::from_pem(&pem).unwrap();
    let trusting = ureq::tls::TlsConfig::builder()
        .root_certs(ureq::tls::RootCerts::new_with_certs(&[root]))
        .build();
    let agent: ureq::Agent = ureq::Agent::config_builder()
        .tls_config(trusting)
        .http_status_as_error(false)
        .build()
        .into();
    let mut resp = agent
        .get(format!("https://localhost:{port}/v1/sandboxes"))
        .header("authorization", "Bearer test-a-key")
        .call()
        .unwrap();
    assert_eq!(resp.status().as_u16(), 200);
    let body = resp.body_mut().read_to_string().unwrap();
    assert_eq!(body, r#"{"sandboxes":[]}"#);

    // The usual roots do not know the test certificate, and plain HTTP gets no answer.
    let usual = ureq::get(format!("https://localhost:{port}/v1/sandboxes")).call();
    assert!(usual.is_err(), "{usual:?}");
    let plain = ureq::get(format!("http://127.0.0.1:{port}/v1/sandboxes")).call();
    assert!(plain.is_err(), "{plain:?}");

    let _ = stop.send(());
    rt.block_on(served).unwrap().unwrap();
}
