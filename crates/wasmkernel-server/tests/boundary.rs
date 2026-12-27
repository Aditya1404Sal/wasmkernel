// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The service over a fake `Machines` that records each call and gives set answers: what the
//! service does with the machines' answers, without a kernel. Each test has its own folder.

use std::collections::HashMap;
use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use axum::body::Body;
use axum::http::{Request, StatusCode};
use http_body_util::BodyExt;
use serde_json::Value;
use tower::ServiceExt;
use wasmkernel_sandbox::{Exit, StateView};
use wasmkernel_server::auth::Auth;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::clock::ManualClock;
use wasmkernel_server::config::{Network, ServerConfig};
use wasmkernel_server::guest_http::{HttpAnswer, HttpCall};
use wasmkernel_server::http;
use wasmkernel_server::machines::{Machines, Place, Started};
use wasmkernel_server::service::{RunRequest, RunResult, Service, ServiceError};
use wasmkernel_server::settings::Requested;

/// A fresh folder (mode 0700), removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new() -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-boundary-{}-{n}", std::process::id()));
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

/// What a method of the fake does during its next call.
type During = Box<dyn FnOnce() + Send>;

/// Machines that run nothing: each call is recorded as `<method> <name or owner key>`, and a
/// method answers the error set for it, else a plain success. With `new_boot` set, the fake is a
/// new process: it refuses each call unrun with `NewBoot` but the four that pass before a sync,
/// until a `synced` that names its boot id.
#[derive(Default)]
struct Fake {
    calls: Mutex<Vec<String>>,
    /// The calls that ran: all but the refused ones.
    executed: Mutex<Vec<String>>,
    new_boot: AtomicBool,
    boot: Mutex<String>,
    answers: Mutex<HashMap<&'static str, ServiceError>>,
    during: Mutex<HashMap<&'static str, During>>,
    kept_bytes: Mutex<Option<Result<u64, ServiceError>>>,
    /// `set_egress` calls still to fail.
    egress_failures: AtomicUsize,
    /// Each `set_egress` call: host, owner key, then `<network> <hosts>`.
    egress: Mutex<Vec<(String, String, String)>>,
    /// Besides `fake-0`, the first.
    more_hosts: Vec<String>,
}

impl Fake {
    fn new() -> Arc<Fake> {
        Arc::new(Fake::default())
    }

    /// A fake whose hosts are `fake-0` and `more`.
    fn with_hosts(more: &[&str]) -> Arc<Fake> {
        Arc::new(Fake {
            more_hosts: more.iter().map(|h| h.to_string()).collect(),
            ..Fake::default()
        })
    }

    /// The host's process starts again: a new boot id, and every call refused until a sync.
    fn restart(&self) {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        *self.boot.lock().unwrap() = format!("boot-{n}");
        self.new_boot.store(true, Ordering::SeqCst);
    }

    /// `method` answers `e` from now on.
    fn answer(&self, method: &'static str, e: ServiceError) {
        self.answers.lock().unwrap().insert(method, e);
    }

    /// `method` runs `f` during its next call.
    fn during(&self, method: &'static str, f: impl FnOnce() + Send + 'static) {
        self.during.lock().unwrap().insert(method, Box::new(f));
    }

    /// `method` answers as it would again.
    fn clear(&self, method: &'static str) {
        self.answers.lock().unwrap().remove(method);
    }

    fn calls(&self) -> Vec<String> {
        self.calls.lock().unwrap().clone()
    }

    /// How often `call` was sent.
    fn count(&self, call: &str) -> usize {
        self.calls().iter().filter(|c| *c == call).count()
    }

    /// How often `call` ran.
    fn ran(&self, call: &str) -> usize {
        let executed = self.executed.lock().unwrap();
        executed.iter().filter(|c| *c == call).count()
    }

    /// Each list sent for `owner_key`, as `<network> <hosts>`, in order.
    fn egress_of(&self, owner_key: &str) -> Vec<String> {
        let sent = self.egress.lock().unwrap();
        sent.iter()
            .filter(|(_, k, _)| k == owner_key)
            .map(|(_, _, list)| list.clone())
            .collect()
    }

    /// Each host a list of `owner_key` was sent to, in order.
    fn egress_hosts_of(&self, owner_key: &str) -> Vec<String> {
        let sent = self.egress.lock().unwrap();
        sent.iter()
            .filter(|(_, k, _)| k == owner_key)
            .map(|(host, _, _)| host.clone())
            .collect()
    }

    fn call(&self, method: &'static str, name: &str) -> Result<(), ServiceError> {
        let call = format!("{method} {name}");
        self.calls.lock().unwrap().push(call.clone());
        let passes = ["boot_id", "set_egress", "end", "synced"].contains(&method);
        if !passes && self.new_boot.load(Ordering::SeqCst) {
            return Err(ServiceError::NewBoot("fake-0".into()));
        }
        let during = self.during.lock().unwrap().remove(method);
        if let Some(f) = during {
            f();
        }
        if method == "synced" {
            self.new_boot.store(false, Ordering::SeqCst);
        }
        self.executed.lock().unwrap().push(call);
        match self.answers.lock().unwrap().get(method) {
            Some(e) => Err(e.clone()),
            None => Ok(()),
        }
    }
}

impl Machines for Fake {
    fn boot_id(&self, host: &str) -> Result<String, ServiceError> {
        self.call("boot_id", host)
            .map(|()| self.boot.lock().unwrap().clone())
    }

    fn new_host(&self) -> String {
        "fake-0".into()
    }

    fn hosts(&self) -> Vec<String> {
        let more = self.more_hosts.iter().cloned();
        ["fake-0".to_string()].into_iter().chain(more).collect()
    }

    /// Another process's `synced` is refused unrun, as a new process refuses it.
    fn synced(&self, host: &str, boot_id: &str) -> Result<(), ServiceError> {
        if *self.boot.lock().unwrap() != boot_id {
            self.calls.lock().unwrap().push(format!("synced {host}"));
            return Err(ServiceError::NewBoot(host.into()));
        }
        self.call("synced", host)
    }

    fn start(&self, _: &Place, name: &str) -> Result<Started, ServiceError> {
        self.call("start", name).map(|()| Started::Fresh)
    }

    fn run(
        &self,
        _: &Place,
        name: &str,
        _: bool,
        _: RunRequest,
        _: Duration,
    ) -> Result<RunResult, ServiceError> {
        self.call("run", name)?;
        Ok(RunResult {
            exit: Exit::Status(0),
            stdout: Vec::new(),
            stderr: Vec::new(),
            truncated: false,
            duration: Duration::ZERO,
            blocked: Vec::new(),
        })
    }

    fn write_file(
        &self,
        _: &Place,
        name: &str,
        _: bool,
        _: &str,
        _: &[u8],
    ) -> Result<(), ServiceError> {
        self.call("write_file", name)
    }

    fn read_file(&self, _: &Place, name: &str, _: bool, _: &str) -> Result<Vec<u8>, ServiceError> {
        self.call("read_file", name).map(|()| Vec::new())
    }

    fn fork(&self, _: &Place, name: &str, _: bool, _: &str) -> Result<(), ServiceError> {
        self.call("fork", name)
    }

    fn save(&self, _: &Place, name: &str, _: bool) -> Result<u64, ServiceError> {
        self.call("save", name).map(|()| 1)
    }

    fn http(
        &self,
        _: &Place,
        name: &str,
        _: bool,
        _: HttpCall,
    ) -> Result<HttpAnswer, ServiceError> {
        self.call("http", name)?;
        Ok(HttpAnswer {
            status: 200,
            headers: Vec::new(),
            body: Vec::new(),
            truncated: false,
        })
    }

    fn put_archive(
        &self,
        _: &Place,
        name: &str,
        _: bool,
        _: &str,
        _: &[u8],
        _: bool,
        _: Duration,
    ) -> Result<(u32, u64), ServiceError> {
        self.call("put_archive", name).map(|()| (0, 0))
    }

    fn get_archive(
        &self,
        _: &Place,
        name: &str,
        _: bool,
        _: &str,
        _: Duration,
    ) -> Result<(Vec<u8>, u32), ServiceError> {
        self.call("get_archive", name).map(|()| (Vec::new(), 0))
    }

    fn end(&self, _: &Place, name: &str) -> Result<(), ServiceError> {
        self.call("end", name)
    }

    fn states(&self, _: &Place, names: &[String]) -> Vec<StateView> {
        vec![StateView::Running; names.len()]
    }

    fn kept_bytes(&self, _: &Place, name: &str) -> Result<u64, ServiceError> {
        self.call("kept_bytes", name)?;
        self.kept_bytes.lock().unwrap().clone().unwrap_or(Ok(1))
    }

    fn set_egress(
        &self,
        host: &str,
        owner_key: &str,
        network: Network,
        hosts: &[String],
    ) -> Result<(), ServiceError> {
        self.call("set_egress", owner_key)?;
        let network = match network {
            Network::Mirrors => "mirrors",
            Network::Open => "open",
        };
        let list = [network.to_string()]
            .into_iter()
            .chain(hosts.iter().cloned());
        let list = list.collect::<Vec<_>>().join(" ");
        let sent = (host.into(), owner_key.into(), list);
        self.egress.lock().unwrap().push(sent);
        let failed = self
            .egress_failures
            .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1))
            .is_ok();
        match failed {
            true => Err(ServiceError::Internal("the host did not answer".into())),
            false => Ok(()),
        }
    }

    fn close_idle(&self, _: Duration) {}

    fn save_running_kept(&self, _: &[(Place, String)]) {}

    fn shutdown(&self) {}
}

/// The example config with its `state_dir` in `dir`. No kernel: the fake runs nothing.
fn config(dir: &Path) -> ServerConfig {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut cfg = ServerConfig::load(&example).unwrap();
    cfg.state_dir = dir.to_path_buf();
    cfg
}

fn service(cfg: &ServerConfig, fake: &Arc<Fake>) -> Service {
    Service::with_machines(cfg.clone(), Arc::new(ManualClock::default()), fake.clone())
}

/// test-a's key-mode caller: what the key `test-a-key` calls as.
fn test_a(cfg: &ServerConfig) -> Caller {
    Caller::from_account(&cfg.accounts[0], cfg)
}

/// A token's caller of an account no `[[accounts]]` table names.
fn token(hosts: &[&str]) -> Caller {
    Caller {
        account: "golem-acct".into(),
        environment: "x".into(),
        plan: "dev".into(),
        network: Network::Mirrors,
        hosts: hosts.iter().map(|h| h.to_string()).collect(),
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

/// A `GET` as test-a with its key, through the HTTP API: the status and the error's kind and
/// message.
async fn get(svc: &Arc<Service>, cfg: &ServerConfig, path: &str) -> (StatusCode, Value) {
    let app = http::router(svc.clone(), Arc::new(Auth::new(cfg).unwrap()));
    let req = Request::get(path)
        .header("authorization", "Bearer test-a-key")
        .body(Body::empty())
        .unwrap();
    let resp = app.oneshot(req).await.unwrap();
    let status = resp.status();
    let body = resp.into_body().collect().await.unwrap().to_bytes();
    (status, serde_json::from_slice(&body).unwrap())
}

#[tokio::test]
async fn an_ended_temporary_answers_404_and_its_entry_goes() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = Arc::new(service(&cfg, &fake));
    let a = test_a(&cfg);
    svc.create(&a, named("t")).unwrap();
    fake.answer("read_file", ServiceError::Ended("exit 0".into()));

    let e = svc.read_file(&a, "t", "/root/f").unwrap_err();
    assert_eq!(e, ServiceError::NotFound("sandbox t has ended".into()));
    // The entry went, and its machine and saved state with it.
    let gone = ServiceError::NotFound("no sandbox t".into());
    assert_eq!(svc.show(&a, "t").unwrap_err(), gone);
    assert_eq!(fake.count("end t"), 1);

    svc.create(&a, named("u")).unwrap();
    let (status, v) = get(&svc, &cfg, "/v1/sandboxes/u/files?path=/root/f").await;
    assert_eq!(status, StatusCode::NOT_FOUND, "{v}");
    assert_eq!(v["error"]["kind"], "not-found");
    assert_eq!(v["error"]["message"], "sandbox u has ended");
    assert_eq!(fake.count("end u"), 1);
}

#[tokio::test]
async fn an_ended_kept_one_answers_busy_and_stays() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = Arc::new(service(&cfg, &fake));
    let a = test_a(&cfg);
    svc.create(&a, kept("k")).unwrap();
    let ended = "sandbox k ended; its next call starts it again from its last save";
    fake.answer("read_file", ServiceError::Busy(ended.into()));

    let e = svc.read_file(&a, "k", "/root/f").unwrap_err();
    assert_eq!(e, ServiceError::Busy(ended.into()));
    assert!(svc.show(&a, "k").unwrap().keep);
    assert_eq!(fake.count("end k"), 0);

    let (status, v) = get(&svc, &cfg, "/v1/sandboxes/k/files?path=/root/f").await;
    assert_eq!(status, StatusCode::CONFLICT, "{v}");
    assert_eq!(v["error"]["kind"], "busy");
    assert_eq!(v["error"]["message"], ended);
    assert!(svc.show(&a, "k").unwrap().keep);
    assert_eq!(fake.count("end k"), 0);
}

#[test]
fn kept_bytes_come_from_the_machines() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = service(&cfg, &fake);
    let a = test_a(&cfg);
    *fake.kept_bytes.lock().unwrap() = Some(Ok(12_345));
    svc.create(&a, kept("k")).unwrap();
    assert_eq!(svc.keep(&a, "k").unwrap(), 12_345);
    let usage = svc.account_view(&a).unwrap().usage;
    assert_eq!((usage.kept, usage.kept_bytes), (1, 12_345));

    // A size the machines cannot measure fails the view; it never counts as 0.
    let unmeasured = ServiceError::Internal("the kept bytes of sandbox k were not measured".into());
    *fake.kept_bytes.lock().unwrap() = Some(Err(unmeasured.clone()));
    assert_eq!(svc.account_view(&a).unwrap_err(), unmeasured);
    assert_eq!(svc.keep(&a, "k").unwrap_err(), unmeasured);
}

#[test]
fn a_changed_host_list_is_sent_with_set_egress_once() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = service(&cfg, &fake);
    let owner = "golem-acct:x";
    for _ in 0..2 {
        svc.update_hosts(&token(&["a.example"])).unwrap();
    }
    assert_eq!(fake.egress_of(owner), ["mirrors a.example"]);
    svc.update_hosts(&token(&["b.example"])).unwrap();
    assert_eq!(
        fake.egress_of(owner),
        ["mirrors a.example", "mirrors b.example"]
    );

    // A failed send fails the call as `Busy`; the next call sends it again, unchanged as it is.
    fake.egress_failures.store(1, Ordering::SeqCst);
    let e = svc.update_hosts(&token(&["c.example"])).unwrap_err();
    assert!(matches!(e, ServiceError::Busy(_)), "{e:?}");
    for _ in 0..2 {
        svc.update_hosts(&token(&["c.example"])).unwrap();
    }
    let sent = ["a.example", "b.example", "c.example", "c.example"].map(|h| format!("mirrors {h}"));
    assert_eq!(fake.egress_of(owner), sent);
}

#[test]
fn a_run_is_never_sent_twice() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = service(&cfg, &fake);
    let a = test_a(&cfg);
    svc.create(&a, kept("k")).unwrap();
    // The answer a write or a read would be sent again for.
    let ended = "sandbox k ended; its next call starts it again from its last save";
    fake.answer("run", ServiceError::Busy(ended.into()));
    let req = RunRequest {
        script: "echo once".into(),
        ..Default::default()
    };
    assert_eq!(
        svc.run(&a, "k", req.clone()).unwrap_err(),
        ServiceError::Busy(ended.into())
    );
    assert_eq!(fake.count("run k"), 1);
    assert!(svc.show(&a, "k").unwrap().keep);

    // A new process refuses the run unrun; after the sync the run is sent once more, and runs once.
    fake.clear("run");
    fake.restart();
    svc.run(&a, "k", req).unwrap();
    assert_eq!((fake.count("run k"), fake.ran("run k")), (3, 2));
    assert_eq!(fake.count("synced fake-0"), 1);
}

#[test]
fn a_restart_replays_the_stored_hosts() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let svc = service(&cfg, &Fake::new());
    svc.update_hosts(&token(&["a.example"])).unwrap();
    // Key mode's test-b stores a list of its own; test-a stores none.
    let b = Caller {
        hosts: vec!["b.example".into()],
        ..Caller::from_account(&cfg.accounts[1], &cfg)
    };
    svc.update_hosts(&b).unwrap();
    drop(svc);

    let fake = Fake::new();
    let _svc = Service::start_with(
        cfg.clone(),
        Arc::new(ManualClock::default()),
        fake.clone(),
        true,
    );
    assert_eq!(fake.egress_of("golem-acct:x"), ["mirrors a.example"]);
    assert_eq!(fake.egress_of("test-b"), ["mirrors b.example"]);
    // With none stored, a key-mode account has its TOML list.
    assert_eq!(fake.egress_of("test-a"), ["mirrors example.org"]);
}

#[test]
fn a_sandbox_deleted_during_a_call_is_ended_and_answers_404() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = Arc::new(service(&cfg, &fake));
    let a = test_a(&cfg);
    for (method, name) in [("write_file", "w"), ("fork", "p")] {
        svc.create(&a, named(name)).unwrap();
        let (svc, a) = (svc.clone(), a.clone());
        fake.during(method, move || svc.delete(&a, name).unwrap());
    }
    let e = svc
        .write_file(&a, "w", "/root/f", b"x".to_vec())
        .unwrap_err();
    assert_eq!(e, ServiceError::NotFound("no sandbox w".into()));
    let e = svc.fork(&a, "p", Some("kid".into())).unwrap_err();
    assert_eq!(e, ServiceError::NotFound("no sandbox p".into()));
    // Each is ended by its delete, then again after the call, which may have restored it; the
    // fork's child goes too.
    assert_eq!((fake.count("end w"), fake.count("end p")), (2, 2));
    assert_eq!(fake.count("end kid"), 1);
    assert!(svc.list(&a).unwrap().is_empty());
}

#[test]
fn a_new_boot_syncs_the_host_once_then_sends_the_call_again() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = Arc::new(service(&cfg, &fake));
    let a = test_a(&cfg);
    svc.update_hosts(&token(&["a.example"])).unwrap();
    svc.create(&a, named("t")).unwrap();
    svc.create(&a, kept("k")).unwrap();
    let before = fake.calls().len();

    fake.restart();
    svc.read_file(&a, "k", "/root/f").unwrap();
    // The sync reads the process's boot id, ends the host's temporary sandboxes, sends every
    // list in force, then `synced` with that boot id; only then is the refused call sent again.
    let calls = fake.calls()[before..].to_vec();
    let want = [
        "read_file k",
        "boot_id fake-0",
        "end t",
        "set_egress golem-acct:x",
        "set_egress test-a",
        "set_egress test-b",
        "synced fake-0",
        "read_file k",
    ];
    let mut sorted = calls.clone();
    sorted[3..6].sort();
    assert_eq!(sorted, want, "{calls:?}");
    assert_eq!(fake.ran("read_file k"), 1);
    assert_eq!(
        svc.show(&a, "t").unwrap_err(),
        ServiceError::NotFound("no sandbox t".into())
    );
    assert!(svc.show(&a, "k").unwrap().keep);

    // A temporary whose own call meets the new process ends with it: 404, never sent again.
    svc.create(&a, named("u")).unwrap();
    fake.restart();
    let e = svc.read_file(&a, "u", "/root/f").unwrap_err();
    assert_eq!(e, ServiceError::NotFound("sandbox u has ended".into()));
    assert_eq!((fake.count("read_file u"), fake.ran("read_file u")), (1, 0));
    assert_eq!(fake.count("end u"), 1);

    // Two calls refused at once: one sync.
    fake.restart();
    fake.during("synced", || thread::sleep(Duration::from_millis(300)));
    let barrier = Arc::new(Barrier::new(2));
    let both: Vec<_> = (0..2)
        .map(|_| {
            let (svc, a, barrier) = (svc.clone(), a.clone(), barrier.clone());
            thread::spawn(move || {
                barrier.wait();
                svc.read_file(&a, "k", "/root/f")
            })
        })
        .collect();
    for h in both {
        h.join().unwrap().unwrap();
    }
    assert_eq!(fake.count("synced fake-0"), 3);
}

#[test]
fn a_failed_replay_skips_synced_and_the_next_call_syncs_again() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = service(&cfg, &fake);
    let a = test_a(&cfg);
    svc.create(&a, kept("k")).unwrap();

    fake.restart();
    fake.egress_failures.store(1, Ordering::SeqCst);
    let e = svc.read_file(&a, "k", "/root/f").unwrap_err();
    let unsent = "the sandbox host fake-0 did not take every list of hosts; call again";
    assert_eq!(e, ServiceError::Busy(unsent.into()));
    assert_eq!(
        (fake.count("synced fake-0"), fake.ran("read_file k")),
        (0, 0)
    );
    // The process was not told it is synced, so it refuses again, and this call syncs it.
    svc.read_file(&a, "k", "/root/f").unwrap();
    assert_eq!(
        (fake.count("synced fake-0"), fake.ran("read_file k")),
        (1, 1)
    );
}

#[test]
fn a_process_that_starts_during_the_sync_refuses_its_synced() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Arc::new(Fake {
        boot: Mutex::new("b0".into()),
        ..Fake::default()
    });
    let svc = service(&cfg, &fake);
    let a = test_a(&cfg);
    svc.create(&a, kept("k")).unwrap();

    // A new process comes up after the sync read the boot id, so a list may have gone to the
    // old one: its `synced` names the old process, and the new one refuses it.
    fake.new_boot.store(true, Ordering::SeqCst);
    let restarted = fake.clone();
    fake.during("set_egress", move || {
        *restarted.boot.lock().unwrap() = "b1".into();
    });
    let e = svc.read_file(&a, "k", "/root/f").unwrap_err();
    let again = "the sandbox host fake-0 started again during the call; call again";
    assert_eq!(e, ServiceError::Busy(again.into()));
    assert_eq!(fake.count("synced fake-0"), 1);
    assert_eq!((fake.ran("synced fake-0"), fake.ran("read_file k")), (0, 0));
    // The next call syncs the new process, by its own boot id.
    svc.read_file(&a, "k", "/root/f").unwrap();
    assert_eq!(fake.count("boot_id fake-0"), 2);
    assert_eq!((fake.ran("synced fake-0"), fake.ran("read_file k")), (1, 1));
}

#[tokio::test]
async fn a_new_boot_from_the_process_last_synced_ends_nothing() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = Arc::new(service(&cfg, &fake));
    let (a, b) = (test_a(&cfg), Caller::from_account(&cfg.accounts[1], &cfg));
    // A new process: the first call syncs it.
    fake.restart();
    svc.create(&b, named("b")).unwrap();
    svc.create(&a, kept("k")).unwrap();
    assert_eq!(fake.count("synced fake-0"), 1);

    // The same process answers a's calls new-boot, as an escaped worker could: the host is not
    // synced again, and b's temporary stays.
    fake.answer("read_file", ServiceError::NewBoot("fake-0".into()));
    let e = svc.read_file(&a, "k", "/root/f").unwrap_err();
    assert!(
        matches!(&e, ServiceError::Internal(t) if t.contains("was synced already")),
        "{e:?}"
    );
    let (status, v) = get(&svc, &cfg, "/v1/sandboxes/k/files?path=/root/f").await;
    assert_eq!(status, StatusCode::INTERNAL_SERVER_ERROR, "{v}");
    assert_eq!(v["error"]["kind"], "internal");
    assert_eq!((fake.count("end b"), fake.count("synced fake-0")), (0, 1));
    assert!(!svc.show(&b, "b").unwrap().keep);

    // A process that is new again is synced, and b's temporary ends with the old one.
    fake.clear("read_file");
    fake.restart();
    svc.read_file(&a, "k", "/root/f").unwrap();
    assert_eq!((fake.count("end b"), fake.count("synced fake-0")), (1, 2));
}

#[test]
fn a_start_that_keeps_temporaries_ends_none() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let svc = service(&cfg, &Fake::new());
    let a = test_a(&cfg);
    svc.create(&a, named("t")).unwrap();
    svc.create(&a, kept("k")).unwrap();
    drop(svc);

    let start = |drop_temporaries| {
        let fake = Fake::new();
        let clock = Arc::new(ManualClock::default());
        let svc = Service::start_with(cfg.clone(), clock, fake.clone(), drop_temporaries);
        (svc, fake)
    };
    let (svc, fake) = start(false);
    assert!(!svc.show(&a, "t").unwrap().keep);
    assert_eq!(fake.count("end t"), 0);
    drop(svc);
    let (svc, fake) = start(true);
    let gone = ServiceError::NotFound("no sandbox t".into());
    assert_eq!(svc.show(&a, "t").unwrap_err(), gone);
    assert_eq!(fake.count("end t"), 1);
    assert!(svc.show(&a, "k").unwrap().keep);
}

#[test]
fn each_list_goes_to_every_host() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::with_hosts(&["fake-1"]);
    let svc = service(&cfg, &fake);
    let both = ["fake-0", "fake-1"];
    // At start, key mode's TOML lists; then each changed list.
    assert_eq!(fake.egress_hosts_of("test-a"), both);
    svc.update_hosts(&token(&["a.example"])).unwrap();
    assert_eq!(fake.egress_hosts_of("golem-acct:x"), both);
    // One host that fails makes the call busy; the next call sends the list to both again.
    fake.egress_failures.store(1, Ordering::SeqCst);
    let e = svc.update_hosts(&token(&["b.example"])).unwrap_err();
    assert!(matches!(e, ServiceError::Busy(_)), "{e:?}");
    svc.update_hosts(&token(&["b.example"])).unwrap();
    assert_eq!(
        fake.egress_hosts_of("golem-acct:x"),
        [both, both, both].concat()
    );
    assert_eq!(
        fake.egress_of("golem-acct:x")[4..],
        ["mirrors b.example", "mirrors b.example"]
    );
}

#[test]
fn a_slow_send_of_one_environment_holds_up_no_other() {
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let fake = Fake::new();
    let svc = Arc::new(service(&cfg, &fake));
    let b = Caller::from_account(&cfg.accounts[1], &cfg);
    svc.update_hosts(&b).unwrap();
    fake.during("set_egress", || thread::sleep(Duration::from_secs(2)));
    let slow = {
        let svc = svc.clone();
        thread::spawn(move || svc.update_hosts(&token(&["a.example"])))
    };
    thread::sleep(Duration::from_millis(200));
    let started = Instant::now();
    svc.update_hosts(&b).unwrap();
    assert!(
        started.elapsed() < Duration::from_secs(1),
        "{:?}",
        started.elapsed()
    );
    slow.join().unwrap().unwrap();
    assert_eq!(fake.egress_of("golem-acct:x"), ["mirrors a.example"]);
}
