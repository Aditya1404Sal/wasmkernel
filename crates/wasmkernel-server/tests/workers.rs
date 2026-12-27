// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The pod's supervisor in the test process, with a `wasmkernel-server worker` process per
//! account, and a router `Service` whose `RemoteMachines` calls the supervisor. Each test has its
//! own folders. The configs run the workers unconfined unless `WASMKERNEL_TEST_CONFINE=1`. The
//! tests that boot sandboxes need the kernel set.

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::Value;
use tokio::runtime::Runtime;
use tokio::sync::oneshot;
use tokio::task::JoinHandle;
use wasmkernel_sandbox::StateView;
use wasmkernel_server::auth::Auth;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::{Network, ServerConfig};
use wasmkernel_server::http;
use wasmkernel_server::internal::StatesCall;
use wasmkernel_server::machines::{Machines, Place};
use wasmkernel_server::names;
use wasmkernel_server::profiles::{CpuEngine, ProfileKey};
use wasmkernel_server::remote::RemoteMachines;
use wasmkernel_server::service::{RunRequest, Service, ServiceError};
use wasmkernel_server::settings::Requested;
use wasmkernel_server::supervisor::{self, Supervisor};

const HOST: &str = "sandboxes-0";

/// A fresh folder (mode 0700), removed on drop. Short, for the workers' socket paths.
struct TempDir(PathBuf);

impl TempDir {
    fn new() -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-w-{}-{n}", std::process::id()));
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

/// A TOML string.
fn quoted(path: &Path) -> String {
    toml::Value::String(path.display().to_string()).to_string()
}

/// The example config as the pod's file: its state in `state`, the kernel set `set` when there
/// is one, and a `[sandboxes]` table.
fn pod_config(dir: &Path, state: &Path, set: Option<&Path>, idle_secs: u64) -> PathBuf {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut text = fs::read_to_string(example).unwrap();
    text = text.replace("\"/path/to/state\"", &quoted(state));
    if let Some(set) = set {
        text = text.replace("\"/path/to/kernels/d972500-d7.1\"", &quoted(set));
    }
    let confine = std::env::var_os("WASMKERNEL_TEST_CONFINE").is_some_and(|v| v == "1");
    let secret = dir.join("secret");
    text.push_str(&format!(
        "\n[sandboxes]\nlisten = \"127.0.0.1:0\"\ninternal_secret_file = {}\n\
         worker_idle_secs = {idle_secs}\nconfine = {confine}\nallow_unconfined = {}\n",
        quoted(&secret),
        !confine
    ));
    let path = dir.join("sandboxes.toml");
    fs::write(&path, text).unwrap();
    path
}

/// The router's config: the example with its state in `dir`.
fn router_config(dir: &Path, set: Option<&Path>) -> ServerConfig {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut cfg = ServerConfig::load(&example).unwrap();
    cfg.state_dir = dir.to_path_buf();
    if let Some(set) = set {
        cfg.kernel_sets
            .insert(cfg.kernel_set.clone(), set.to_path_buf());
    }
    cfg
}

/// A serving supervisor.
struct Pod {
    addr: SocketAddr,
    stop: Option<oneshot::Sender<()>>,
    served: Option<JoinHandle<std::io::Result<()>>>,
}

/// The pod (its supervisor and workers) and the router's parts.
struct Rig {
    rt: Runtime,
    config: PathBuf,
    /// What the supervisor runs as a worker.
    exe: PathBuf,
    pod_dir: PathBuf,
    router_cfg: ServerConfig,
    secret: String,
    pod: Pod,
    _dir: TempDir,
}

impl Rig {
    /// None after the skip line when `WASMKERNEL_TEST_SET` is not set.
    fn new(idle_secs: u64) -> Option<Rig> {
        let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") else {
            eprintln!("skipped: set WASMKERNEL_TEST_SET");
            return None;
        };
        Some(Rig::on(Some(Path::new(&set)), idle_secs))
    }

    /// Like `new`, with each worker run through the shell `script`, in which `WORKER` is the
    /// worker's binary.
    fn wrapped(idle_secs: u64, script: &str) -> Option<Rig> {
        let set = std::env::var_os("WASMKERNEL_TEST_SET").or_else(|| {
            eprintln!("skipped: set WASMKERNEL_TEST_SET");
            None
        })?;
        Some(Rig::with(Some(Path::new(&set)), idle_secs, Some(script)))
    }

    /// A rig whose workers boot no sandbox.
    fn on(set: Option<&Path>, idle_secs: u64) -> Rig {
        Rig::with(set, idle_secs, None)
    }

    fn with(set: Option<&Path>, idle_secs: u64, script: Option<&str>) -> Rig {
        let dir = TempDir::new();
        let pod_dir = dir.0.join("pod");
        let config = pod_config(&dir.0, &pod_dir, set, idle_secs);
        let secret = names::random_hex(32);
        fs::write(dir.0.join("secret"), format!("{secret}\n")).unwrap();
        let router_cfg = router_config(&dir.0.join("router"), set);
        let mut exe = PathBuf::from(env!("CARGO_BIN_EXE_wasmkernel-server"));
        if let Some(script) = script {
            let wrapper = dir.0.join("worker.sh");
            let text = script.replace("WORKER", &format!("'{}'", exe.display()));
            fs::write(&wrapper, format!("#!/bin/sh\n{text}")).unwrap();
            fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).unwrap();
            exe = wrapper;
        }
        let rt = Runtime::new().unwrap();
        let pod = start_pod(&rt, &config, &exe, "127.0.0.1:0".parse().unwrap());
        Rig {
            rt,
            config,
            exe,
            pod_dir,
            router_cfg,
            secret,
            pod,
            _dir: dir,
        }
    }

    fn remote(&self) -> RemoteMachines {
        let url = format!("http://{}", self.pod.addr);
        RemoteMachines::new(
            BTreeMap::from([(HOST.to_string(), url)]),
            self.secret.clone(),
        )
    }

    /// The router's `Service`, started as router mode starts it.
    fn router(&self) -> Arc<Service> {
        let remote: Arc<dyn Machines> = Arc::new(self.remote());
        let clock = Arc::new(SystemClock);
        Arc::new(Service::start_with(
            self.router_cfg.clone(),
            clock,
            remote,
            false,
        ))
    }

    fn account(&self, id: &str) -> Caller {
        let cfg = &self.router_cfg;
        Caller::from_account(cfg.accounts.iter().find(|a| a.id == id).unwrap(), cfg)
    }

    /// A new supervisor on the same address and folder: the old one stops as SIGTERM stops it.
    fn restart_pod(&mut self) {
        let addr = self.pod.addr;
        self.stop_pod();
        self.pod = start_pod(&self.rt, &self.config, &self.exe, addr);
    }

    fn stop_pod(&mut self) {
        if let Some(stop) = self.pod.stop.take() {
            let _ = stop.send(());
        }
        if let Some(served) = self.pod.served.take() {
            self.rt.block_on(served).unwrap().unwrap();
        }
    }

    /// `GET /internal/v1/_workers` with `secret`: its status and body.
    fn workers_with(&self, secret: Option<&str>) -> (u16, Value) {
        let agent: ureq::Agent = ureq::Agent::config_builder()
            .http_status_as_error(false)
            .build()
            .into();
        let mut req = agent.get(format!("http://{}/internal/v1/_workers", self.pod.addr));
        if let Some(secret) = secret {
            req = req.header("x-wasmkernel-internal", secret);
        }
        let mut resp = req.call().unwrap();
        let body = resp.body_mut().read_to_vec().unwrap();
        let body = serde_json::from_slice(&body).unwrap_or(Value::Null);
        (resp.status().as_u16(), body)
    }

    fn workers(&self) -> Vec<Value> {
        let (status, body) = self.workers_with(Some(&self.secret));
        assert_eq!(status, 200, "{body}");
        body.as_array().unwrap().clone()
    }

    /// The pid and uid of the worker of `account`, if one runs.
    fn worker_of(&self, account: &str) -> Option<(u32, u32)> {
        let workers = self.workers();
        let w = workers.iter().find(|w| w["account"] == account)?;
        Some((
            w["pid"].as_u64().unwrap() as u32,
            w["uid"].as_u64().unwrap() as u32,
        ))
    }

    /// Waits until the worker `pid` of `account` is gone, for up to `within`.
    fn gone_within(&self, account: &str, pid: u32, within: Duration) -> bool {
        let until = Instant::now() + within;
        while Instant::now() < until {
            if self.worker_of(account).is_none_or(|(p, _)| p != pid) {
                return true;
            }
            thread::sleep(Duration::from_millis(100));
        }
        false
    }

    /// The pids of this test process's children that are `account`'s workers in this rig.
    fn processes(&self, account: &str) -> Vec<u32> {
        let out = Command::new("ps")
            .args(["-A", "-ww", "-o", "pid=,ppid=,command="])
            .output()
            .unwrap();
        assert!(out.status.success(), "ps: {out:?}");
        let (me, config) = (std::process::id(), self.config.display().to_string());
        let ours = |args: &[&str]| {
            let flag = |name: &str, value: &str| args.windows(2).any(|w| w == [name, value]);
            flag("--config", &config) && flag("--account", account)
        };
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                let pid: u32 = fields.first()?.parse().ok()?;
                let ppid: u32 = fields.get(1)?.parse().ok()?;
                (ppid == me && ours(&fields[2..])).then_some(pid)
            })
            .collect()
    }

    /// Waits until `account` has no worker process, for up to `within`.
    fn no_process_within(&self, account: &str, within: Duration) -> bool {
        let until = Instant::now() + within;
        while Instant::now() < until {
            if self.processes(account).is_empty() {
                return true;
            }
            thread::sleep(Duration::from_millis(50));
        }
        false
    }

    /// The router's sync of the pod, for calls sent to it by hand.
    fn sync(&self) {
        let remote = self.remote();
        let boot = remote.boot_id(HOST).unwrap();
        remote.synced(HOST, &boot).unwrap();
    }
}

impl Drop for Rig {
    fn drop(&mut self) {
        self.stop_pod();
    }
}

fn start_pod(rt: &Runtime, config: &Path, exe: &Path, addr: SocketAddr) -> Pod {
    let sup: Arc<Supervisor> = {
        let _in = rt.enter();
        Supervisor::new(config, exe.to_path_buf()).unwrap()
    };
    let listener = rt.block_on(tokio::net::TcpListener::bind(addr)).unwrap();
    let addr = listener.local_addr().unwrap();
    let (stop, stopped) = oneshot::channel::<()>();
    let served = rt.spawn(supervisor::serve(listener, sup, async {
        let _ = stopped.await;
    }));
    Pod {
        addr,
        stop: Some(stop),
        served: Some(served),
    }
}

/// SIGKILL to a worker the supervisor named.
fn kill(pid: u32) {
    let status = Command::new("kill")
        .args(["-KILL", &pid.to_string()])
        .status()
        .unwrap();
    assert!(status.success(), "kill {pid}");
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

fn kept(name: &str) -> Requested {
    Requested {
        keep: true,
        ..named(name)
    }
}

/// A request of `head` and `body` on a worker's socket: the status line of the answer.
fn on_socket(socket: &Path, head: &str, body: &str) -> String {
    let mut s = UnixStream::connect(socket).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    s.write_all(format!("{head}content-length: {}\r\n\r\n{body}", body.len()).as_bytes())
        .unwrap();
    let mut answer = String::new();
    let _ = s.read_to_string(&mut answer);
    answer.lines().next().unwrap_or_default().to_string()
}

/// A place of `test-a` on the pod.
fn place(rig: &Rig) -> Place {
    Place {
        host: HOST.into(),
        profile: ProfileKey {
            template: "minimal".into(),
            cpus: 2,
            memory_mib: 512,
            disk_mib: 1024,
            kernel_set: rig.router_cfg.kernel_set.clone(),
            cpu_engine: CpuEngine::Default,
        },
        owner_key: "test-a".into(),
        plan: "dev".into(),
    }
}

fn mode_of(path: &Path) -> u32 {
    fs::symlink_metadata(path).unwrap().permissions().mode() & 0o7777
}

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

fn post(app: SocketAddr, path: &str, body: &str, key: Option<&str>) -> (u16, Value) {
    let agent: ureq::Agent = ureq::Agent::config_builder()
        .http_status_as_error(false)
        .build()
        .into();
    let mut req = agent
        .post(format!("http://{app}{path}"))
        .header("authorization", "Bearer test-a-key")
        .header("content-type", "application/json");
    if let Some(key) = key {
        req = req.header("idempotency-key", key);
    }
    let mut resp = req.send(body.as_bytes()).unwrap();
    let bytes = resp.body_mut().read_to_vec().unwrap();
    (
        resp.status().as_u16(),
        serde_json::from_slice(&bytes).unwrap(),
    )
}

#[test]
fn a_worker_killed_during_a_run_answers_busy() {
    let Some(rig) = Rig::new(600) else { return };
    let svc = rig.router();
    let a = rig.account("test-a");
    svc.create(&a, named("t")).unwrap();
    svc.create(&a, kept("k")).unwrap();
    // The router's HTTP API, for the status and the stored answer.
    let auth = Arc::new(Auth::new(&rig.router_cfg).unwrap());
    let tcp = rig
        .rt
        .block_on(tokio::net::TcpListener::bind("127.0.0.1:0"))
        .unwrap();
    let app = tcp.local_addr().unwrap();
    let (stop, stopped) = oneshot::channel::<()>();
    let served = rig.rt.spawn(http::serve(tcp, svc.clone(), auth, async {
        let _ = stopped.await;
    }));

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

/// A worker that ends 2 s after its SIGTERM, as one saving its sandboxes does.
const SLOW_EXIT: &str =
    "WORKER \"$@\" &\nchild=$!\ntrap 'sleep 2; kill -TERM $child' TERM\nwait $child\nwait $child\n";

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
    let rig = Rig::on(None, 600);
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
    // Any other call starts the account's worker; this one finds no kernel set.
    let e = remote.end(&at, "k").unwrap_err();
    assert!(
        matches!(&e, ServiceError::Internal(t) if t.contains("kernel set")),
        "{e:?}"
    );
    let workers = rig.workers();
    assert_eq!(workers.len(), 1, "{workers:?}");
    assert_eq!(workers[0]["account"], "test-a");
    assert_eq!(workers[0]["uid"], 10_000);
    assert!(workers[0]["started_at"].as_u64().unwrap() > 1_700_000_000);
}
