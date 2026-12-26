// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The service over a fake `Machines` that records each call and gives set answers: what the
//! service does with the machines' answers, without a kernel. Each test has its own folder.

use std::collections::HashMap;
use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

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
/// method answers the error set for it, else a plain success.
#[derive(Default)]
struct Fake {
    calls: Mutex<Vec<String>>,
    answers: Mutex<HashMap<&'static str, ServiceError>>,
    during: Mutex<HashMap<&'static str, During>>,
    kept_bytes: Mutex<Option<Result<u64, ServiceError>>>,
    /// `set_egress` calls still to fail.
    egress_failures: AtomicUsize,
    /// Each `set_egress` call: owner key, then `<network> <hosts>`.
    egress: Mutex<Vec<(String, String)>>,
}

impl Fake {
    fn new() -> Arc<Fake> {
        Arc::new(Fake::default())
    }

    /// `method` answers `e` from now on.
    fn answer(&self, method: &'static str, e: ServiceError) {
        self.answers.lock().unwrap().insert(method, e);
    }

    /// `method` runs `f` during its next call.
    fn during(&self, method: &'static str, f: impl FnOnce() + Send + 'static) {
        self.during.lock().unwrap().insert(method, Box::new(f));
    }

    fn calls(&self) -> Vec<String> {
        self.calls.lock().unwrap().clone()
    }

    fn count(&self, call: &str) -> usize {
        self.calls().iter().filter(|c| *c == call).count()
    }

    /// Each list sent for `owner_key`, as `<network> <hosts>`, in order.
    fn egress_of(&self, owner_key: &str) -> Vec<String> {
        let sent = self.egress.lock().unwrap();
        sent.iter()
            .filter(|(k, _)| k == owner_key)
            .map(|(_, list)| list.clone())
            .collect()
    }

    fn call(&self, method: &'static str, name: &str) -> Result<(), ServiceError> {
        self.calls.lock().unwrap().push(format!("{method} {name}"));
        let during = self.during.lock().unwrap().remove(method);
        if let Some(f) = during {
            f();
        }
        match self.answers.lock().unwrap().get(method) {
            Some(e) => Err(e.clone()),
            None => Ok(()),
        }
    }
}

impl Machines for Fake {
    fn boot_id(&self, host: &str) -> Result<String, ServiceError> {
        self.call("boot_id", host)
            .map(|()| "0123456789abcdef".into())
    }

    fn new_host(&self) -> String {
        "fake-0".into()
    }

    fn synced(&self, host: &str) -> Result<(), ServiceError> {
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
        _: Vec<u8>,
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
        _: &str,
        owner_key: &str,
        network: Network,
        hosts: &[String],
    ) -> Result<(), ServiceError> {
        let network = match network {
            Network::Mirrors => "mirrors",
            Network::Open => "open",
        };
        let list = [network.to_string()]
            .into_iter()
            .chain(hosts.iter().cloned());
        let list = list.collect::<Vec<_>>().join(" ");
        self.egress.lock().unwrap().push((owner_key.into(), list));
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
        svc.run(&a, "k", req).unwrap_err(),
        ServiceError::Busy(ended.into())
    );
    assert_eq!(fake.count("run k"), 1);
    assert!(svc.show(&a, "k").unwrap().keep);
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
