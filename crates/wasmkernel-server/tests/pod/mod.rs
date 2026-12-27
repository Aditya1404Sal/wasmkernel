// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The pod test rig: the supervisor in the test process, its `wasmkernel-server` workers and
//! builders, and a router `Service` whose `RemoteMachines` calls it. Each test binary uses part.
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::SocketAddr;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::Value;
use sha2::Digest;
use tokio::runtime::Runtime;
use tokio::sync::oneshot;
use tokio::task::JoinHandle;
use wasmkernel_server::auth::Auth;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::ServerConfig;
use wasmkernel_server::http;
use wasmkernel_server::machines::{Machines, Place};
use wasmkernel_server::names;
use wasmkernel_server::profiles::{CpuEngine, ProfileKey};
use wasmkernel_server::remote::RemoteMachines;
use wasmkernel_server::service::{RunRequest, Service};
use wasmkernel_server::settings::Requested;
use wasmkernel_server::supervisor::{self, Supervisor};

pub const HOST: &str = "sandboxes-0";

/// A fresh folder, removed on drop. Short, for the workers' socket paths. Mode 0700, or 0755 when
/// the workers run as their own uids and must reach the config and the state in it.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new() -> TempDir {
        TempDir::with_mode(if confined() { 0o755 } else { 0o700 })
    }

    pub fn with_mode(mode: u32) -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-w-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::DirBuilder::new().mode(mode).create(&d).unwrap();
        fs::set_permissions(&d, fs::Permissions::from_mode(mode)).unwrap();
        TempDir(d)
    }
}

/// Whether the rig's workers run confined, as their own uids (`WASMKERNEL_TEST_CONFINE=1`).
pub fn confined() -> bool {
    std::env::var_os("WASMKERNEL_TEST_CONFINE").is_some_and(|v| v == "1")
}

/// The internal secret's file, which only the supervisor's uid can read.
pub fn write_secret(path: &Path, secret: &str) {
    fs::write(path, format!("{secret}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o600)).unwrap();
}

/// A kernel set whose kernel, an empty module, compiles but boots nothing.
pub fn empty_set(dir: &Path) {
    fs::create_dir_all(dir).unwrap();
    let (kernel, image) = (b"\0asm\x01\0\0\0".as_slice(), b"image".as_slice());
    let sum = |bytes: &[u8]| hex(&sha2::Sha256::digest(bytes));
    let sums = format!("{}  smp.wasm\n{}  alpine.erofs\n", sum(kernel), sum(image));
    fs::write(dir.join("SHA256SUMS"), sums).unwrap();
    fs::write(dir.join("smp.wasm"), kernel).unwrap();
    fs::write(dir.join("alpine.erofs"), image).unwrap();
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// A TOML string.
pub fn quoted(path: &Path) -> String {
    toml::Value::String(path.display().to_string()).to_string()
}

/// The example config as the pod's file: its state in `state`, the kernel set `set` when there
/// is one, and a `[sandboxes]` table that ends with the lines `extra`.
pub fn pod_config(
    dir: &Path,
    state: &Path,
    set: Option<&Path>,
    idle_secs: u64,
    extra: &str,
) -> PathBuf {
    let confine = confined();
    let lines = format!(
        "worker_idle_secs = {idle_secs}\nconfine = {confine}\nallow_unconfined = {}\n{extra}",
        !confine
    );
    pod_config_lines(dir, state, set, &lines)
}

/// The example config as the pod's file, with a `[sandboxes]` table of `listen`, the secret in
/// `dir` and the lines `lines`.
pub fn pod_config_lines(dir: &Path, state: &Path, set: Option<&Path>, lines: &str) -> PathBuf {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut text = fs::read_to_string(example).unwrap();
    text = text.replace("\"/path/to/state\"", &quoted(state));
    if let Some(set) = set {
        text = text.replace("\"/path/to/kernels/d972500-d7.1\"", &quoted(set));
    }
    let secret = dir.join("secret");
    text.push_str(&format!(
        "\n[sandboxes]\nlisten = \"127.0.0.1:0\"\ninternal_secret_file = {}\n{lines}",
        quoted(&secret)
    ));
    let path = dir.join("sandboxes.toml");
    fs::write(&path, text).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).unwrap();
    path
}

/// The router's config: the example with its state in `dir`.
pub fn router_config(dir: &Path, set: Option<&Path>) -> ServerConfig {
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
pub struct Pod {
    pub addr: SocketAddr,
    pub sup: Arc<Supervisor>,
    stop: Option<oneshot::Sender<()>>,
    served: Option<JoinHandle<std::io::Result<()>>>,
}

/// The pod (its supervisor and workers) and the router's parts.
pub struct Rig {
    pub rt: Runtime,
    pub config: PathBuf,
    /// What the supervisor runs as a worker and a builder.
    pub exe: PathBuf,
    pub pod_dir: PathBuf,
    pub router_cfg: ServerConfig,
    pub secret: String,
    pub pod: Pod,
    pub dir: TempDir,
}

/// How a rig differs from the default one.
#[derive(Default)]
pub struct Shape<'a> {
    pub set: Option<&'a Path>,
    pub idle_secs: u64,
    /// Each worker and builder run through this shell script, in which `WORKER` is the binary.
    pub script: Option<&'a str>,
    /// Lines at the end of `[sandboxes]`; with none, no warm base.
    pub extra: Option<&'a str>,
    /// The pod's state folder, else `pod` in the rig's folder.
    pub state: Option<PathBuf>,
}

impl Rig {
    /// None after the skip line when `WASMKERNEL_TEST_SET` is not set.
    pub fn new(idle_secs: u64) -> Option<Rig> {
        let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") else {
            eprintln!("skipped: set WASMKERNEL_TEST_SET");
            return None;
        };
        Some(Rig::on(Some(Path::new(&set)), idle_secs))
    }

    /// Like `new`, with each worker run through the shell `script`, in which `WORKER` is the
    /// worker's binary.
    pub fn wrapped(idle_secs: u64, script: &str) -> Option<Rig> {
        let set = std::env::var_os("WASMKERNEL_TEST_SET").or_else(|| {
            eprintln!("skipped: set WASMKERNEL_TEST_SET");
            None
        })?;
        Some(Rig::with(Some(Path::new(&set)), idle_secs, Some(script)))
    }

    /// A rig whose workers boot no sandbox.
    pub fn on(set: Option<&Path>, idle_secs: u64) -> Rig {
        Rig::with(set, idle_secs, None)
    }

    pub fn with(set: Option<&Path>, idle_secs: u64, script: Option<&str>) -> Rig {
        Rig::shaped(Shape {
            set,
            idle_secs,
            script,
            ..Shape::default()
        })
    }

    pub fn shaped(shape: Shape) -> Rig {
        let Shape {
            set,
            idle_secs,
            script,
            extra,
            state,
        } = shape;
        let dir = TempDir::new();
        let pod_dir = state.unwrap_or_else(|| dir.0.join("pod"));
        let extra = extra.unwrap_or("warm_profiles = []\n");
        let config = pod_config(&dir.0, &pod_dir, set, idle_secs, extra);
        let secret = names::random_hex(32);
        write_secret(&dir.0.join("secret"), &secret);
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
            dir,
        }
    }

    pub fn remote(&self) -> RemoteMachines {
        let url = format!("http://{}", self.pod.addr);
        RemoteMachines::new(
            BTreeMap::from([(HOST.to_string(), url)]),
            self.secret.clone(),
        )
    }

    /// The router's `Service`, started as router mode starts it.
    pub fn router(&self) -> Arc<Service> {
        let remote: Arc<dyn Machines> = Arc::new(self.remote());
        let clock = Arc::new(SystemClock);
        Arc::new(Service::start_with(
            self.router_cfg.clone(),
            clock,
            remote,
            false,
        ))
    }

    pub fn account(&self, id: &str) -> Caller {
        let cfg = &self.router_cfg;
        Caller::from_account(cfg.accounts.iter().find(|a| a.id == id).unwrap(), cfg)
    }

    /// A new supervisor on the same address and folder: the old one stops as SIGTERM stops it.
    pub fn restart_pod(&mut self) {
        let addr = self.pod.addr;
        self.stop_pod();
        self.pod = start_pod(&self.rt, &self.config, &self.exe, addr);
    }

    pub fn stop_pod(&mut self) {
        if let Some(stop) = self.pod.stop.take() {
            let _ = stop.send(());
        }
        if let Some(served) = self.pod.served.take() {
            self.rt.block_on(served).unwrap().unwrap();
        }
    }

    /// `GET /internal/v1/_workers` with `secret`: its status and body.
    pub fn workers_with(&self, secret: Option<&str>) -> (u16, Value) {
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

    pub fn workers(&self) -> Vec<Value> {
        let (status, body) = self.workers_with(Some(&self.secret));
        assert_eq!(status, 200, "{body}");
        body.as_array().unwrap().clone()
    }

    /// The pid and uid of the worker of `account`, if one runs.
    pub fn worker_of(&self, account: &str) -> Option<(u32, u32)> {
        let workers = self.workers();
        let w = workers.iter().find(|w| w["account"] == account)?;
        Some((
            w["pid"].as_u64().unwrap() as u32,
            w["uid"].as_u64().unwrap() as u32,
        ))
    }

    /// Waits until the worker `pid` of `account` is gone, for up to `within`.
    pub fn gone_within(&self, account: &str, pid: u32, within: Duration) -> bool {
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
    pub fn processes(&self, account: &str) -> Vec<u32> {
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
    pub fn no_process_within(&self, account: &str, within: Duration) -> bool {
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
    pub fn sync(&self) {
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

pub fn start_pod(rt: &Runtime, config: &Path, exe: &Path, addr: SocketAddr) -> Pod {
    let sup: Arc<Supervisor> = {
        let _in = rt.enter();
        Supervisor::new(config, exe.to_path_buf()).unwrap()
    };
    let listener = rt.block_on(tokio::net::TcpListener::bind(addr)).unwrap();
    let addr = listener.local_addr().unwrap();
    let (stop, stopped) = oneshot::channel::<()>();
    let served = rt.spawn(supervisor::serve(listener, sup.clone(), async {
        let _ = stopped.await;
    }));
    Pod {
        addr,
        sup,
        stop: Some(stop),
        served: Some(served),
    }
}

/// SIGKILL to a worker the supervisor named, sent as the worker's uid when it has its own: a
/// pod's uid 0 has no CAP_KILL.
pub fn kill(pid: u32) {
    let mut kill = Command::new("kill");
    kill.args(["-KILL", &pid.to_string()]);
    if let Some((uid, _)) = uids_of(pid).filter(|(uid, _)| *uid != euid()) {
        std::os::unix::process::CommandExt::uid(&mut kill, uid);
    }
    let status = kill.status().unwrap();
    assert!(status.success(), "kill {pid}");
}

/// The effective uid of the test process.
pub fn euid() -> u32 {
    // SAFETY: geteuid has no preconditions.
    unsafe { libc::geteuid() }
}

/// The real uid of the process `pid` and whether its four uids (real, effective, saved, file
/// system) are that one; None off Linux or when it is gone.
pub fn uids_of(pid: u32) -> Option<(u32, bool)> {
    let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let line = status.lines().find_map(|l| l.strip_prefix("Uid:"))?;
    let uids: Vec<u32> = line
        .split_whitespace()
        .filter_map(|u| u.parse().ok())
        .collect();
    let real = *uids.first()?;
    Some((real, uids.len() == 4 && uids.iter().all(|u| *u == real)))
}

/// The value of the line `NAME:` of `/proc/<pid>/status`; None off Linux or when it is gone.
pub fn status_of(pid: u32, name: &str) -> Option<String> {
    let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let value = status
        .lines()
        .find_map(|l| l.strip_prefix(name)?.strip_prefix(':'))?;
    Some(value.trim().to_string())
}

pub fn cmd(script: &str) -> RunRequest {
    RunRequest {
        script: script.into(),
        ..Default::default()
    }
}

pub fn named(name: &str) -> Requested {
    Requested {
        name: Some(name.into()),
        ..Default::default()
    }
}

pub fn kept(name: &str) -> Requested {
    Requested {
        keep: true,
        ..named(name)
    }
}

/// A request of `head` and `body` on a worker's socket: the status line of the answer.
pub fn on_socket(socket: &Path, head: &str, body: &str) -> String {
    let mut s = UnixStream::connect(socket).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    s.write_all(format!("{head}content-length: {}\r\n\r\n{body}", body.len()).as_bytes())
        .unwrap();
    let mut answer = String::new();
    let _ = s.read_to_string(&mut answer);
    answer.lines().next().unwrap_or_default().to_string()
}

/// A place of `test-a` on the pod.
pub fn place(rig: &Rig) -> Place {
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

pub fn mode_of(path: &Path) -> u32 {
    fs::symlink_metadata(path).unwrap().permissions().mode() & 0o7777
}

/// A POST of `test-a` to the router's HTTP API at `app`: the status and the body.
pub fn post(app: SocketAddr, path: &str, body: &str, key: Option<&str>) -> (u16, Value) {
    post_as("test-a", app, path, body, key)
}

/// A POST of `account` (its key is `<account>-key`), with the idempotency key `key`.
pub fn post_as(
    account: &str,
    app: SocketAddr,
    path: &str,
    body: &str,
    key: Option<&str>,
) -> (u16, Value) {
    let agent: ureq::Agent = ureq::Agent::config_builder()
        .http_status_as_error(false)
        .build()
        .into();
    let mut req = agent
        .post(format!("http://{app}{path}"))
        .header("authorization", format!("Bearer {account}-key"))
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

/// The router's HTTP API on `svc`, served until the sender is used or dropped.
pub fn serve_api(
    rig: &Rig,
    svc: &Arc<Service>,
) -> (
    SocketAddr,
    oneshot::Sender<()>,
    JoinHandle<std::io::Result<()>>,
) {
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
    (app, stop, served)
}
