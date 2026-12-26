// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The HTTP API through `tower::ServiceExt::oneshot`, no socket. Each test has its own
//! `state_dir`; the tests that start a sandbox need the real kernel.

use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use axum::Router;
use axum::body::Body;
use axum::http::{HeaderMap, Request, StatusCode};
use http_body_util::BodyExt;
use serde_json::{Value, json};
use tower::ServiceExt;
use wasmkernel_server::archive::ARCHIVE_TAR_LIMIT;
use wasmkernel_server::auth::Auth;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::ServerConfig;
use wasmkernel_server::http;
use wasmkernel_server::idempotency::{self, Answer, Begin, Store};
use wasmkernel_server::service::{MAX_FILE_BYTES, Service};
use wasmkernel_server::settings::Requested;

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-http-{}-{n}", std::process::id()));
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

struct Api {
    app: Router,
    /// The service behind `app`, for calls key mode cannot make.
    svc: Arc<Service>,
    cfg: ServerConfig,
    dir: TempDir,
}

impl Api {
    /// test-a's caller in `environment`.
    fn caller(&self, environment: &str) -> Caller {
        Caller {
            environment: environment.into(),
            ..Caller::from_account(&self.cfg.accounts[0], &self.cfg)
        }
    }
}

const KEY_A: &str = "test-a-key";
const KEY_B: &str = "test-b-key";

/// The example config with a temporary `state_dir` and, when set, the test kernel.
fn config(dir: &Path) -> ServerConfig {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut cfg = ServerConfig::load(&example).unwrap();
    cfg.state_dir = dir.to_path_buf();
    if let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") {
        cfg.kernel_sets
            .insert(cfg.kernel_set.clone(), PathBuf::from(set));
    }
    cfg
}

/// Key mode: the example has no `[auth.tokens]`.
fn auth(cfg: &ServerConfig) -> Arc<Auth> {
    Arc::new(Auth::new(cfg).unwrap())
}

fn api() -> Api {
    api_with(|_| {})
}

/// `api`, with `change` made to the config before the service starts.
fn api_with(change: impl FnOnce(&mut ServerConfig)) -> Api {
    let dir = TempDir::new();
    let mut cfg = config(&dir.0);
    change(&mut cfg);
    let svc = Arc::new(Service::new(cfg.clone(), Arc::new(SystemClock)));
    let app = http::router(svc.clone(), auth(&cfg));
    Api { app, svc, cfg, dir }
}

/// An API for a test that starts sandboxes; None after the skip line without a kernel.
fn kernel_api() -> Option<Api> {
    if std::env::var_os("WASMKERNEL_TEST_SET").is_none() {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return None;
    }
    Some(api())
}

struct Reply {
    status: StatusCode,
    content_type: Option<String>,
    headers: HeaderMap,
    body: Vec<u8>,
}

impl Reply {
    fn json(&self) -> Value {
        serde_json::from_slice(&self.body)
            .unwrap_or_else(|e| panic!("not json ({e}): {:?}", String::from_utf8_lossy(&self.body)))
    }

    fn error_kind(&self) -> String {
        self.json()["error"]["kind"].as_str().unwrap().to_string()
    }
}

struct Call<'a> {
    method: &'a str,
    path: &'a str,
    key: Option<&'a str>,
    idem: Option<&'a str>,
    body: Vec<u8>,
}

fn call<'a>(method: &'a str, path: &'a str) -> Call<'a> {
    Call {
        method,
        path,
        key: Some(KEY_A),
        idem: None,
        body: Vec::new(),
    }
}

impl<'a> Call<'a> {
    fn key(mut self, key: Option<&'a str>) -> Self {
        self.key = key;
        self
    }
    fn idem(mut self, idem: &'a str) -> Self {
        self.idem = Some(idem);
        self
    }
    fn json(mut self, v: Value) -> Self {
        self.body = serde_json::to_vec(&v).unwrap();
        self
    }
    fn raw(mut self, body: Vec<u8>) -> Self {
        self.body = body;
        self
    }
}

async fn send(app: &Router, c: Call<'_>) -> Reply {
    let mut req = Request::builder().method(c.method).uri(c.path);
    if let Some(k) = c.key {
        req = req.header("authorization", format!("Bearer {k}"));
    }
    if let Some(i) = c.idem {
        req = req.header("idempotency-key", i);
    }
    let resp = app
        .clone()
        .oneshot(req.body(Body::from(c.body)).unwrap())
        .await
        .unwrap();
    let status = resp.status();
    let content_type = resp
        .headers()
        .get("content-type")
        .map(|v| v.to_str().unwrap().to_string());
    let headers = resp.headers().clone();
    let body = resp
        .into_body()
        .collect()
        .await
        .unwrap()
        .to_bytes()
        .to_vec();
    Reply {
        status,
        content_type,
        headers,
        body,
    }
}

fn b64(bytes: &[u8]) -> String {
    wasmkernel_server::b64::encode(bytes)
}

fn unb64(s: &str) -> Vec<u8> {
    wasmkernel_server::b64::decode(s).unwrap()
}

fn idem_files(dir: &Path) -> usize {
    fs::read_dir(dir.join("idempotency")).map_or(0, |d| d.count())
}

#[tokio::test]
async fn no_key_is_401() {
    let t = api();
    for c in [
        call("GET", "/v1/account").key(None),
        call("GET", "/v1/sandboxes").key(None),
        call("POST", "/v1/sandboxes").key(None).json(json!({})),
    ] {
        let r = send(&t.app, c).await;
        assert_eq!(r.status, StatusCode::UNAUTHORIZED);
        assert_eq!(r.error_kind(), "unauthorized");
    }
}

#[tokio::test]
async fn a_wrong_key_is_401() {
    let t = api();
    let r = send(&t.app, call("GET", "/v1/account").key(Some("nope"))).await;
    assert_eq!(r.status, StatusCode::UNAUTHORIZED);
    assert_eq!(r.error_kind(), "unauthorized");
    // The right key works, and shows the account.
    let r = send(&t.app, call("GET", "/v1/account")).await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    let v = r.json();
    assert_eq!(v["id"], "test-a");
    assert_eq!(v["plan"]["max_cpus"], 4);
    assert_eq!(v["use"]["live"], 0);
}

#[tokio::test]
async fn over_cap_is_400_with_the_cap_in_the_message() {
    let t = api();
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"cpus": 8})),
    )
    .await;
    assert_eq!(r.status, StatusCode::BAD_REQUEST);
    assert_eq!(r.error_kind(), "over-cap");
    let msg = r.json()["error"]["message"].as_str().unwrap().to_string();
    assert!(msg.contains("cap of 4"), "{msg}");
}

#[tokio::test]
async fn a_reused_key_with_another_body_is_422() {
    let t = api();
    let first = send(
        &t.app,
        call("POST", "/v1/sandboxes")
            .idem("k1")
            .json(json!({"cpus": 8})),
    )
    .await;
    assert_eq!(first.status, StatusCode::BAD_REQUEST);
    let other = send(
        &t.app,
        call("POST", "/v1/sandboxes")
            .idem("k1")
            .json(json!({"cpus": 16})),
    )
    .await;
    assert_eq!(other.status, StatusCode::UNPROCESSABLE_ENTITY);
    assert_eq!(other.error_kind(), "idempotency-key-reused");
    // Another path under the same key is another request too.
    let other = send(
        &t.app,
        call("POST", "/v1/sandboxes/x/keep")
            .idem("k1")
            .json(json!({"cpus": 8})),
    )
    .await;
    assert_eq!(other.error_kind(), "idempotency-key-reused");
    // The same request replays the stored answer exactly.
    let again = send(
        &t.app,
        call("POST", "/v1/sandboxes")
            .idem("k1")
            .json(json!({"cpus": 8})),
    )
    .await;
    assert_eq!(
        (again.status, &again.body, &again.content_type),
        (first.status, &first.body, &first.content_type)
    );
    // Another account's same key is its own entry.
    let b = send(
        &t.app,
        call("POST", "/v1/sandboxes")
            .key(Some(KEY_B))
            .idem("k1")
            .json(json!({"cpus": 16})),
    )
    .await;
    assert_eq!(b.status, StatusCode::BAD_REQUEST, "{:?}", b.json());
}

#[tokio::test]
async fn the_stored_answer_outlives_the_router_and_is_dropped_after_a_day() {
    let t = api();
    let req = || {
        call("POST", "/v1/sandboxes")
            .idem("k2")
            .json(json!({"cpus": 8}))
    };
    let first = send(&t.app, req()).await;
    assert_eq!(idem_files(&t.dir.0), 1);
    let name = fs::read_dir(t.dir.0.join("idempotency"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    // The file name is the scope's tag and a SHA-256 hex: the key names no path.
    let stem = name.file_name().unwrap().to_str().unwrap().to_string();
    let hex = |s: &str| s.bytes().all(|b| b.is_ascii_hexdigit());
    let (tag, key) = stem.split_once('-').unwrap();
    assert!(
        tag.len() == 32 && hex(tag) && key.len() == 64 && hex(key),
        "{stem}"
    );

    let svc2 = Arc::new(Service::new(t.cfg.clone(), Arc::new(SystemClock)));
    let app2 = http::router(svc2, auth(&t.cfg));
    let again = send(&app2, req()).await;
    assert_eq!((again.status, &again.body), (first.status, &first.body));

    // A stored answer older than 24 hours is dropped on read: the request runs again.
    let mut v: Value = serde_json::from_slice(&fs::read(&name).unwrap()).unwrap();
    v["stored_at"] = json!(1);
    fs::write(&name, serde_json::to_vec(&v).unwrap()).unwrap();
    let fresh = send(&app2, req().idem("k2")).await;
    assert_eq!(fresh.status, StatusCode::BAD_REQUEST);
    let v: Value = serde_json::from_slice(&fs::read(&name).unwrap()).unwrap();
    assert!(v["stored_at"].as_u64().unwrap() > 1_000_000_000);
}

#[tokio::test]
async fn a_call_without_a_key_runs_and_a_get_is_never_stored() {
    let t = api();
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"cpus": 8})),
    )
    .await;
    assert_eq!(r.status, StatusCode::BAD_REQUEST);
    let r = send(&t.app, call("GET", "/v1/account").idem("g1")).await;
    assert_eq!(r.status, StatusCode::OK);
    assert_eq!(idem_files(&t.dir.0), 0);
}

#[tokio::test]
async fn bad_requests_name_a_kind_and_no_host_path() {
    let t = api();
    let r = send(&t.app, call("POST", "/v1/sandboxes").raw(b"{nope".to_vec())).await;
    assert_eq!(r.status, StatusCode::BAD_REQUEST);
    assert_eq!(r.error_kind(), "out-of-range");
    let r = send(&t.app, call("GET", "/v1/nothing")).await;
    assert_eq!(r.status, StatusCode::NOT_FOUND);
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "a b"})),
    )
    .await;
    assert_eq!(
        (r.status, r.error_kind()),
        (StatusCode::BAD_REQUEST, "bad-name".into())
    );
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"template": "nope"})),
    )
    .await;
    assert_eq!(r.error_kind(), "unknown-template");
    let r = send(&t.app, call("GET", "/v1/sandboxes/x/files")).await;
    assert_eq!(r.status, StatusCode::BAD_REQUEST);
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes/x/run").json(json!({"script": "true", "stdin_b64": "!!"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::BAD_REQUEST);
}

#[tokio::test]
async fn unknown_sandbox_is_404_and_taken_name_is_409() {
    let Some(t) = kernel_api() else { return };
    let r = send(&t.app, call("GET", "/v1/sandboxes/ghost")).await;
    assert_eq!(r.status, StatusCode::NOT_FOUND);
    assert_eq!(r.error_kind(), "not-found");
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes/ghost/run").json(json!({"script": "true"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::NOT_FOUND);

    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "dup"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "dup"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CONFLICT);
    assert_eq!(r.error_kind(), "name-taken");
    // Another account does not see it.
    let r = send(&t.app, call("GET", "/v1/sandboxes/dup").key(Some(KEY_B))).await;
    assert_eq!(r.status, StatusCode::NOT_FOUND);
    let r = send(&t.app, call("DELETE", "/v1/sandboxes/dup")).await;
    assert_eq!(r.status, StatusCode::NO_CONTENT);
    assert!(r.body.is_empty());
}

#[tokio::test]
async fn idempotent_create_returns_the_first_answer() {
    let Some(t) = kernel_api() else { return };
    let first = send(
        &t.app,
        call("POST", "/v1/sandboxes").idem("c1").json(json!({})),
    )
    .await;
    assert_eq!(first.status, StatusCode::CREATED, "{:?}", first.json());
    let v = first.json();
    let name = v["name"].as_str().unwrap().to_string();
    assert_eq!(v["keep"], false);
    assert!(v["created_at"].is_u64() && v["expires_at"].is_u64(), "{v}");
    assert_eq!(v["template"], "minimal");
    // Key mode's hosts are its TOML entry's.
    assert_eq!(v["hosts"], json!(["example.org"]));
    assert_eq!(v["hosts_cut"], json!([]));

    let second = send(
        &t.app,
        call("POST", "/v1/sandboxes").idem("c1").json(json!({})),
    )
    .await;
    assert_eq!(second.status, StatusCode::CREATED);
    assert_eq!(second.body, first.body);
    let list = send(&t.app, call("GET", "/v1/sandboxes")).await.json();
    let names: Vec<&str> = list["sandboxes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, [name.as_str()]);
    let r = send(&t.app, call("DELETE", &format!("/v1/sandboxes/{name}"))).await;
    assert_eq!(r.status, StatusCode::NO_CONTENT);
}

#[tokio::test]
async fn a_key_in_flight_waits_and_replays() {
    let Some(t) = kernel_api() else { return };
    let req = || call("POST", "/v1/sandboxes").idem("flight").json(json!({}));
    let (a, b, c) = tokio::join!(
        send(&t.app, req()),
        send(&t.app, req()),
        send(&t.app, req())
    );
    assert_eq!(a.status, StatusCode::CREATED, "{:?}", a.json());
    assert_eq!((&a.body, &a.body), (&b.body, &c.body));
    let list = send(&t.app, call("GET", "/v1/sandboxes")).await.json();
    assert_eq!(list["sandboxes"].as_array().unwrap().len(), 1);
    let name = a.json()["name"].as_str().unwrap().to_string();
    send(&t.app, call("DELETE", &format!("/v1/sandboxes/{name}"))).await;
}

#[tokio::test]
async fn binary_stdout_round_trips() {
    let Some(t) = kernel_api() else { return };
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "bin"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes/bin/run").json(json!({"script": "printf '\\377\\376'"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    let v = r.json();
    assert_eq!(unb64(v["stdout_b64"].as_str().unwrap()), [0xff, 0xfe]);
    assert_eq!(v["exit"], json!({"kind": "status", "code": 0}));
    assert_eq!(v["truncated"], false);
    assert!(v["duration_ms"].is_u64());
    assert_eq!(v["blocked"], json!([]));

    // Stdin and exit codes.
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes/bin/run").json(json!({
            "script": "cat; exit 3",
            "stdin_b64": b64(&[0, 1, 2, 0xff]),
        })),
    )
    .await;
    let v = r.json();
    assert_eq!(unb64(v["stdout_b64"].as_str().unwrap()), [0, 1, 2, 0xff]);
    assert_eq!(v["exit"], json!({"kind": "status", "code": 3}));

    // Files: raw bytes in, raw bytes out; a missing file is a file-error.
    let data: Vec<u8> = (0..=255u8).collect();
    let r = send(
        &t.app,
        call("PUT", "/v1/sandboxes/bin/files?path=/root/blob")
            .idem("put1")
            .raw(data.clone()),
    )
    .await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    assert_eq!(r.json(), json!({"bytes": 256}));
    let r = send(
        &t.app,
        call("GET", "/v1/sandboxes/bin/files?path=/root/blob"),
    )
    .await;
    assert_eq!(r.status, StatusCode::OK);
    assert_eq!(r.content_type.as_deref(), Some("application/octet-stream"));
    assert_eq!(r.body, data);
    let r = send(
        &t.app,
        call("GET", "/v1/sandboxes/bin/files?path=/root/none"),
    )
    .await;
    assert_eq!(
        (r.status, r.error_kind()),
        (StatusCode::BAD_REQUEST, "file-error".into())
    );

    // A body past axum's 2 MB default goes through.
    let big = vec![7u8; 3 << 20];
    let r = send(
        &t.app,
        call("PUT", "/v1/sandboxes/bin/files?path=/root/big").raw(big.clone()),
    )
    .await;
    assert_eq!(r.json(), json!({"bytes": 3 << 20}));
    let r = send(
        &t.app,
        call("GET", "/v1/sandboxes/bin/files?path=/root/big"),
    )
    .await;
    assert!(r.body == big);

    // Keep, fork, account.
    let r = send(&t.app, call("POST", "/v1/sandboxes/bin/keep")).await;
    assert_eq!(r.status, StatusCode::OK);
    assert_eq!(r.json()["kept"], true);
    assert!(r.json()["saved_bytes"].as_u64().unwrap() > 0);
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes/bin/fork").json(json!({"new_name": "kid"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    assert_eq!(r.json()["name"], "kid");
    let acct = send(&t.app, call("GET", "/v1/account")).await.json();
    assert_eq!(acct["use"]["live"], 2);
    assert_eq!(acct["use"]["kept"], 1);
    let shown = send(&t.app, call("GET", "/v1/sandboxes/bin")).await.json();
    assert_eq!(
        (shown["keep"].clone(), shown["expires_at"].clone()),
        (json!(true), Value::Null)
    );
    for n in ["bin", "kid"] {
        send(&t.app, call("DELETE", &format!("/v1/sandboxes/{n}"))).await;
    }
}

#[tokio::test]
async fn a_dropped_request_is_not_run_twice() {
    let Some(t) = kernel_api() else { return };
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "drop"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    let req = || {
        call("POST", "/v1/sandboxes/drop/run")
            .idem("slow")
            .json(json!({"script": "echo x >> /root/n; sleep 2"}))
    };
    // The client goes away after 300 ms; the command keeps running.
    let first =
        tokio::time::timeout(std::time::Duration::from_millis(300), send(&t.app, req())).await;
    assert!(first.is_err(), "the first call must still be running");
    // The same key waits for the first run and gets its answer.
    let again = send(&t.app, req()).await;
    assert_eq!(again.status, StatusCode::OK, "{:?}", again.json());
    assert_eq!(again.json()["exit"], json!({"kind": "status", "code": 0}));
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes/drop/run").json(json!({"script": "wc -l < /root/n"})),
    )
    .await;
    let out = unb64(r.json()["stdout_b64"].as_str().unwrap());
    assert_eq!(String::from_utf8_lossy(&out).trim(), "1");
    send(&t.app, call("DELETE", "/v1/sandboxes/drop")).await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_keyed_request_in_flight_at_shutdown_keeps_its_answer() {
    if std::env::var_os("WASMKERNEL_TEST_SET").is_none() {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return;
    }
    let dir = TempDir::new();
    let cfg = config(&dir.0);
    let svc = Arc::new(Service::new(cfg.clone(), Arc::new(SystemClock)));
    let (s, a) = (svc.clone(), Caller::from_account(&cfg.accounts[0], &cfg));
    let made = tokio::task::spawn_blocking(move || {
        s.create(
            &a,
            Requested {
                name: Some("s".into()),
                ..Default::default()
            },
        )
    });
    made.await.unwrap().unwrap();

    let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    let (stop, stopped) = tokio::sync::oneshot::channel::<()>();
    let server = tokio::spawn(http::serve(listener, svc.clone(), auth(&cfg), async move {
        let _ = stopped.await;
    }));
    let body = br#"{"script":"echo x >> /root/n; sleep 2"}"#;
    let head = format!(
        "POST /v1/sandboxes/s/run HTTP/1.1\r\nhost: localhost\r\n\
         authorization: Bearer {KEY_A}\r\nidempotency-key: slow\r\n\
         content-type: application/json\r\ncontent-length: {}\r\n\r\n",
        body.len()
    );
    let conn = tokio::task::spawn_blocking(move || {
        use std::io::Write;
        let mut conn = std::net::TcpStream::connect(addr).unwrap();
        conn.write_all(head.as_bytes()).unwrap();
        conn.write_all(body).unwrap();
        conn
    });
    let conn = conn.await.unwrap();
    // The command runs; the client goes away, then the shutdown starts.
    tokio::time::sleep(Duration::from_millis(500)).await;
    drop(conn);
    stop.send(()).unwrap();
    server.await.unwrap().unwrap();
    // As the binary does: the sandboxes go once the server has drained.
    let s = svc.clone();
    tokio::task::spawn_blocking(move || s.shutdown())
        .await
        .unwrap();

    let store = Store::new(&cfg.state_dir);
    let hash = idempotency::request_hash("POST", "/v1/sandboxes/s/run", body);
    let Begin::Replay(answer) = store.begin("test-a", "slow", &hash).await else {
        panic!("no answer was stored");
    };
    let text = String::from_utf8_lossy(&answer.body).to_string();
    assert_eq!(answer.status, 200, "{text}");
    let v: Value = serde_json::from_slice(&answer.body).unwrap();
    assert_eq!(v["exit"], json!({"kind": "status", "code": 0}), "{text}");
}

#[tokio::test]
async fn idempotency_keys_are_per_environment() {
    let Some(t) = kernel_api() else { return };
    let body = br#"{}"#;
    let hash = idempotency::request_hash("POST", "/v1/sandboxes", body);
    // Key mode: the gate keeps the answer under the scope of `default`, the account id.
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes")
            .idem("same")
            .raw(body.to_vec()),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    let store = Store::new(&t.cfg.state_dir);
    let Begin::Replay(kept) = store.begin("test-a", "same", &hash).await else {
        panic!("the gate kept no answer under test-a");
    };
    assert_eq!(kept.body, r.body);
    let mut names = vec![r.json()["name"].as_str().unwrap().to_string()];

    // x and y, which key mode cannot name: the gate's steps, with the same key and request.
    for env in ["x", "y"] {
        let c = t.caller(env);
        let Begin::Run(first) = store.begin(&c.owner_key(), "same", &hash).await else {
            panic!("the key in {env} must run its own request");
        };
        let svc = t.svc.clone();
        let made = tokio::task::spawn_blocking(move || svc.create(&c, Requested::default()));
        let name = made.await.unwrap().unwrap().name;
        let answer = Answer {
            status: 201,
            content_type: None,
            body: name.clone().into_bytes(),
        };
        first.finish(&answer).await;
        names.push(name);
    }
    for (env, name) in ["x", "y"].into_iter().zip(&names[1..]) {
        let Begin::Replay(a) = store.begin(&t.caller(env).owner_key(), "same", &hash).await else {
            panic!("no answer in {env}");
        };
        assert_eq!(a.body, name.as_bytes(), "{env}");
    }
    // Three sandboxes, one in each environment.
    for (env, name) in ["default", "x", "y"].into_iter().zip(&names) {
        let listed: Vec<String> = t
            .svc
            .list(&t.caller(env))
            .unwrap()
            .into_iter()
            .map(|v| v.name)
            .collect();
        assert_eq!(listed, std::slice::from_ref(name), "{env}");
    }
    assert!(names[0] != names[1] && names[1] != names[2] && names[0] != names[2]);
}

#[tokio::test]
async fn usage_lines_name_the_environment_and_host() {
    let Some(t) = kernel_api() else { return };
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "u"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    let (svc, x) = (t.svc.clone(), t.caller("x"));
    let asked = Requested {
        name: Some("u".into()),
        ..Default::default()
    };
    let made = tokio::task::spawn_blocking(move || svc.create(&x, asked));
    made.await.unwrap().unwrap();

    let mut lines = Vec::new();
    for file in fs::read_dir(t.dir.0.join("usage")).unwrap() {
        let text = fs::read_to_string(file.unwrap().path()).unwrap();
        lines.extend(text.lines().map(str::to_string));
    }
    // Right after the account, in this order.
    for env in ["default", "x"] {
        let fields = format!(
            r#","event":"create","account":"test-a","environment":"{env}","host":"local","name":"u","#
        );
        let n = lines.iter().filter(|l| l.contains(&fields)).count();
        assert_eq!(n, 1, "{env}: {lines:#?}");
    }
}

/// S2's offline HTTP server, which first adds a line to /root/hits for each request.
const HITS: &str = r#"setsid nc -lk -p 8080 -e sh -c 'echo hit >> /root/hits; while read -r l && [ -n "${l%?}" ]; do :; done; printf "HTTP/1.0 200 OK\r\nContent-Length: 3\r\n\r\nok\n"' >/dev/null 2>&1 < /dev/null &"#;

/// The stdout of `script` run in `name`, which must exit 0.
async fn run_ok(app: &Router, name: &str, script: &str) -> String {
    let r = send(
        app,
        call("POST", &format!("/v1/sandboxes/{name}/run")).json(json!({"script": script})),
    )
    .await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    let v = r.json();
    assert_eq!(v["exit"], json!({"kind": "status", "code": 0}), "{v}");
    String::from_utf8(unb64(v["stdout_b64"].as_str().unwrap())).unwrap()
}

#[tokio::test]
async fn a_keyed_post_reaches_the_program_once() {
    let Some(t) = kernel_api() else { return };
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "web"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    run_ok(&t.app, "web", HITS).await;
    // Wait for the port: 502 nothing-listens until the server listens, for up to 10 s.
    let until = std::time::Instant::now() + Duration::from_secs(10);
    loop {
        let r = send(
            &t.app,
            call("POST", "/v1/sandboxes/web/http").json(json!({"path": "/"})),
        )
        .await;
        if r.status == StatusCode::OK {
            break;
        }
        assert_eq!(r.error_kind(), "nothing-listens", "{:?}", r.json());
        assert!(
            std::time::Instant::now() < until,
            "nothing listens after 10 s"
        );
        tokio::time::sleep(Duration::from_millis(200)).await;
    }
    // The wait's own requests are not counted.
    run_ok(&t.app, "web", "rm -f /root/hits").await;

    let post = || {
        call("POST", "/v1/sandboxes/web/http")
            .idem("hit-1")
            .json(json!({"method": "POST", "path": "/hit"}))
    };
    let first = send(&t.app, post()).await;
    assert_eq!(first.status, StatusCode::OK, "{:?}", first.json());
    let want = json!({
        "status": 200,
        "headers": [["Content-Length", "3"]],
        "body": "ok\n",
        "truncated": false,
    });
    assert_eq!(first.json(), want);
    let again = send(&t.app, post()).await;
    assert_eq!((again.status, &again.body), (first.status, &first.body));
    assert_eq!(
        run_ok(&t.app, "web", "wc -l < /root/hits").await.trim(),
        "1"
    );
}

#[tokio::test]
async fn an_http_call_is_checked_before_the_sandbox_is_looked_up() {
    let t = api();
    let http = |v: Value| call("POST", "/v1/sandboxes/ghost/http").json(v);
    for (case, body, kind) in [
        (
            "both bodies",
            json!({"path": "/", "body": "a", "body_b64": "YQ=="}),
            "out-of-range",
        ),
        (
            "bad base64",
            json!({"path": "/", "body_b64": "!!"}),
            "out-of-range",
        ),
        ("no path", json!({}), "out-of-range"),
        ("port 0", json!({"path": "/", "port": 0}), "out-of-range"),
        (
            "port over 65535",
            json!({"path": "/", "port": 65536}),
            "out-of-range",
        ),
        (
            "timeout over the plan",
            json!({"path": "/", "timeout_ms": 1_800_001}),
            "out-of-range",
        ),
        ("a relative path", json!({"path": "x"}), "bad-name"),
        (
            "a lower-case method",
            json!({"path": "/", "method": "get"}),
            "bad-name",
        ),
        (
            "Host",
            json!({"path": "/", "headers": [["Host", "evil"]]}),
            "bad-name",
        ),
        (
            "CR LF in a value",
            json!({"path": "/", "headers": [["X-A", "1\r\nX-Injected: 2"]]}),
            "bad-name",
        ),
    ] {
        let r = send(&t.app, http(body)).await;
        assert_eq!(
            (r.status, r.error_kind()),
            (StatusCode::BAD_REQUEST, kind.into()),
            "{case}: {:?}",
            r.json()
        );
    }
    let r = send(&t.app, http(json!({"path": "/"}))).await;
    assert_eq!(
        (r.status, r.error_kind()),
        (StatusCode::NOT_FOUND, "not-found".into())
    );
}

#[tokio::test]
async fn the_default_http_timeout_is_capped_at_the_plans_limit() {
    let t = api_with(|cfg| cfg.plans.get_mut("dev").unwrap().max_time_limit_secs = 5);
    let http = |v: Value| call("POST", "/v1/sandboxes/ghost/http").json(v);
    // No timeout asked: 30 s cut to the plan's 5 s, so the call gets to the lookup.
    for body in [
        json!({"path": "/"}),
        json!({"path": "/", "timeout_ms": 5000}),
    ] {
        let r = send(&t.app, http(body.clone())).await;
        let got = (r.status, r.error_kind());
        assert_eq!(got, (StatusCode::NOT_FOUND, "not-found".into()), "{body}");
    }
    // An asked timeout over the plan's limit is still refused.
    let r = send(&t.app, http(json!({"path": "/", "timeout_ms": 5001}))).await;
    assert_eq!(
        (r.status, r.error_kind()),
        (StatusCode::BAD_REQUEST, "over-cap".into())
    );
    let message = r.json()["error"]["message"].as_str().unwrap().to_string();
    assert_eq!(message, "timeout_ms 5001 is over the plan's cap of 5000");
}

/// One raw tar entry, its name copied in as it is (the tar crate refuses `..`).
fn raw_entry(name: &str, kind: tar::EntryType, data: &[u8], link: &str) -> Vec<u8> {
    let mut h = tar::Header::new_gnu();
    h.set_entry_type(kind);
    h.set_mode(0o644);
    h.set_size(data.len() as u64);
    let old = h.as_old_mut();
    old.name[..name.len()].copy_from_slice(name.as_bytes());
    old.linkname[..link.len()].copy_from_slice(link.as_bytes());
    h.set_cksum();
    let mut out = h.as_bytes().to_vec();
    out.extend_from_slice(data);
    out.resize(out.len().next_multiple_of(512), 0);
    out
}

/// The entries and the end of the archive.
fn tar_of(entries: &[Vec<u8>]) -> Vec<u8> {
    let mut out = entries.concat();
    out.extend_from_slice(&[0; 1024]);
    out
}

fn tar_file(name: &str, data: &[u8]) -> Vec<u8> {
    raw_entry(name, tar::EntryType::Regular, data, "")
}

#[tokio::test]
async fn an_archive_over_the_cap_names_the_cap() {
    let t = api();
    // Checked before the sandbox is looked up: `ghost` does not exist.
    let put = |body: Vec<u8>| call("PUT", "/v1/sandboxes/ghost/archive?path=x").raw(body);
    let many: Vec<_> = (0..20_001)
        .map(|i| tar_file(&format!("f{i}"), b""))
        .collect();
    let mut big = tar::Header::new_gnu();
    big.set_path("big").unwrap();
    big.set_size((256 << 20) + 1);
    big.set_cksum();
    for (case, body, message) in [
        (
            "entries",
            tar_of(&many),
            "the archive has over 20000 entries, the cap",
        ),
        (
            "bytes",
            big.as_bytes().to_vec(),
            "the archive has over 268435456 bytes, the cap",
        ),
    ] {
        let r = send(&t.app, put(body)).await;
        assert_eq!(
            (r.status, r.error_kind()),
            (StatusCode::BAD_REQUEST, "over-cap".into()),
            "{case}"
        );
        assert_eq!(r.json()["error"]["message"], message, "{case}");
    }
    let r = send(&t.app, put(tar_of(&many[..20_000]))).await;
    assert_eq!(
        r.status,
        StatusCode::NOT_FOUND,
        "20000 entries are within the cap"
    );
}

#[tokio::test]
async fn only_the_archive_route_takes_a_body_over_the_body_limit() {
    let t = api();
    // The gate's limit for every other route: a file at the library's cap as base64, and room.
    let body_limit = MAX_FILE_BYTES / 3 * 4 + (1 << 20);
    let archive_limit = usize::try_from(ARCHIVE_TAR_LIMIT).unwrap();
    // Zeros: an empty tar, and pages that are never touched until read.
    let r = send(
        &t.app,
        call("PUT", "/v1/sandboxes/ghost/files?path=f").raw(vec![0; body_limit + 1]),
    )
    .await;
    assert_eq!(
        (r.status, r.error_kind()),
        (StatusCode::PAYLOAD_TOO_LARGE, "over-cap".into())
    );
    let message = format!("the request body is over the limit of {body_limit} bytes");
    assert_eq!(r.json()["error"]["message"], message.as_str());
    let archive = || call("PUT", "/v1/sandboxes/ghost/archive?path=x");
    let r = send(&t.app, archive().raw(vec![0; body_limit + 1])).await;
    assert_eq!(
        (r.status, r.error_kind()),
        (StatusCode::NOT_FOUND, "not-found".into())
    );
    let r = send(&t.app, archive().raw(vec![0; archive_limit + 1])).await;
    assert_eq!(
        (r.status, r.error_kind()),
        (StatusCode::PAYLOAD_TOO_LARGE, "over-cap".into())
    );
    let message = format!("the request body is over the limit of {archive_limit} bytes");
    assert_eq!(r.json()["error"]["message"], message.as_str());
}

#[tokio::test]
async fn an_archive_path_must_name_something() {
    let t = api();
    for (method, target, kind) in [
        ("PUT", "/v1/sandboxes/ghost/archive", "bad-name"),
        ("PUT", "/v1/sandboxes/ghost/archive?path=", "bad-name"),
        ("GET", "/v1/sandboxes/ghost/archive?path=a%00b", "bad-name"),
        ("GET", "/v1/sandboxes/ghost/archive", "bad-name"),
        (
            "PUT",
            "/v1/sandboxes/ghost/archive?path=x&as_root=yes",
            "out-of-range",
        ),
    ] {
        let r = send(&t.app, call(method, target).raw(tar_of(&[]))).await;
        let got = (r.status, r.error_kind());
        assert_eq!(
            got,
            (StatusCode::BAD_REQUEST, kind.into()),
            "{method} {target}"
        );
    }
}

#[tokio::test]
async fn a_dotdot_archive_is_400_bad_archive_and_writes_nothing() {
    let Some(t) = kernel_api() else { return };
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "dots"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    let link = raw_entry("l", tar::EntryType::Symlink, b"", "../../etc");
    for (case, tar, named) in [
        (
            "../",
            tar_of(&[tar_file("ok.txt", b"ok"), tar_file("../evil.txt", b"evil")]),
            "../evil.txt",
        ),
        (
            "a symlink out",
            tar_of(&[tar_file("ok.txt", b"ok"), link]),
            "l -> ../../etc",
        ),
    ] {
        let r = send(
            &t.app,
            call("PUT", "/v1/sandboxes/dots/archive?path=t").raw(tar),
        )
        .await;
        assert_eq!(
            (r.status, r.error_kind()),
            (StatusCode::BAD_REQUEST, "bad-archive".into()),
            "{case}"
        );
        let message = r.json()["error"]["message"].as_str().unwrap().to_string();
        assert!(message.contains(named), "{case}: {message}");
    }
    let left = run_ok(
        &t.app,
        "dots",
        "ls -a /home/user; ls -a /home | grep -c evil; find /tmp /var/tmp -name '.kw-archive-*' | wc -l",
    )
    .await;
    assert_eq!(left, ".\n..\nREADME\n0\n0\n");
}

#[tokio::test]
async fn an_archive_round_trips_over_http() {
    let Some(t) = kernel_api() else { return };
    let r = send(
        &t.app,
        call("POST", "/v1/sandboxes").json(json!({"name": "arc"})),
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    // A folder of mode 0700 in the archive: pushed, it is 0755 whatever the archive says.
    let mut folder = tar::Header::new_gnu();
    folder.set_entry_type(tar::EntryType::Directory);
    folder.set_path("e").unwrap();
    folder.set_mode(0o700);
    folder.set_size(0);
    folder.set_mtime(0);
    folder.set_cksum();
    let tar = tar_of(&[
        tar_file("a", b"12"),
        tar_file("b/c", b"345"),
        folder.as_bytes().to_vec(),
        raw_entry("l", tar::EntryType::Symlink, b"", "a"),
    ]);
    let r = send(
        &t.app,
        call("PUT", "/v1/sandboxes/arc/archive?path=t")
            .idem("push-1")
            .raw(tar),
    )
    .await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    assert_eq!(r.json(), json!({"files": 2, "bytes": 5}));
    let made = run_ok(
        &t.app,
        "arc",
        "cd /home/user/t && stat -c '%a %U %n' e a b/c && readlink l",
    )
    .await;
    assert_eq!(made, "755 user e\n644 user a\n644 user b/c\na\n");
    let r = send(&t.app, call("GET", "/v1/sandboxes/arc/archive?path=t")).await;
    assert_eq!(r.status, StatusCode::OK);
    assert_eq!(r.content_type.as_deref(), Some("application/x-tar"));
    // `./`, `./a`, `./b/`, `./b/c`, `./e/` and `./l`.
    assert_eq!(
        r.headers.get("x-entries").map(|v| v.to_str().unwrap()),
        Some("6")
    );
    let mut archive = tar::Archive::new(r.body.as_slice());
    let mut names: Vec<String> = archive
        .entries()
        .unwrap()
        .map(|e| String::from_utf8(e.unwrap().path_bytes().into_owned()).unwrap())
        .collect();
    names.sort();
    assert_eq!(names, ["./", "./a", "./b/", "./b/c", "./e/", "./l"]);
}
