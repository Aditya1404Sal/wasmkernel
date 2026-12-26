// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Token mode through the HTTP API (`tower::ServiceExt::oneshot`, no socket): a router whose
//! `[auth.tokens]` reads a `jwks_file` of the test signer in a temporary folder. Only the tests
//! that start a sandbox need the real kernel.

use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use axum::Router;
use axum::body::Body;
use axum::http::{Request, StatusCode};
use http_body_util::BodyExt;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use tower::ServiceExt;
use wasmkernel_server::auth::Auth;
use wasmkernel_server::b64;
use wasmkernel_server::clock::SystemClock;
use wasmkernel_server::config::{AuthConfig, JwksSource, Network, ServerConfig, TokensConfig};
use wasmkernel_server::http;
use wasmkernel_server::idempotency::{self, Answer, Begin, Store};
use wasmkernel_server::profiles::{CpuEngine, ProfileKey};
use wasmkernel_server::registry::{Entry, LOCAL_HOST, Registry};
use wasmkernel_server::service::Service;
use wasmkernel_server::testsigner::{Signer, TokenSpec};

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-token-{}-{n}", std::process::id()));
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
    /// The service behind `app`, to read what the gate stored.
    svc: Arc<Service>,
    auth: Arc<Auth>,
    signer: Signer,
    dir: TempDir,
}

impl Api {
    fn jwks_file(&self) -> PathBuf {
        self.dir.0.join("signer").join("jwks.json")
    }

    /// A token of the signer for test-a in `environment`.
    fn token(&self, environment: &str) -> String {
        self.signer.token(&spec(environment))
    }
}

/// The example config with a temporary `state_dir`, the test kernel when set, and token mode on
/// the signer's `jwks.json` in `<dir>/signer`.
fn config(dir: &Path, keys: bool) -> ServerConfig {
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut cfg = ServerConfig::load(&example).unwrap();
    cfg.state_dir = dir.to_path_buf();
    if let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") {
        cfg.kernel_sets
            .insert(cfg.kernel_set.clone(), PathBuf::from(set));
    }
    cfg.auth = AuthConfig {
        keys,
        tokens: Some(TokensConfig {
            issuer: "golem-local".into(),
            audience: "compute".into(),
            jwks: JwksSource::File(dir.join("signer").join("jwks.json")),
            admin_subject: "service:registry".into(),
        }),
        admin_key_sha256: None,
    };
    cfg
}

/// A folder with a new signer's files, and its config.
fn setup(keys: bool) -> (TempDir, ServerConfig, Signer) {
    let dir = TempDir::new();
    let signer = Signer::generate();
    signer.save(&dir.0.join("signer")).unwrap();
    let cfg = config(&dir.0, keys);
    (dir, cfg, signer)
}

fn serve(dir: TempDir, cfg: ServerConfig, signer: Signer) -> Api {
    let auth = Arc::new(Auth::new(&cfg).unwrap());
    let svc = Arc::new(Service::new(cfg, Arc::new(SystemClock)));
    let app = http::router(svc.clone(), auth.clone());
    Api {
        app,
        svc,
        auth,
        signer,
        dir,
    }
}

fn api(keys: bool) -> Api {
    let (dir, cfg, signer) = setup(keys);
    serve(dir, cfg, signer)
}

/// An API for a test that starts sandboxes; None after the skip line without a kernel.
fn kernel_api() -> Option<Api> {
    kernel_api_with(|_| {})
}

/// `kernel_api`, with `change` made to the config first.
fn kernel_api_with(change: impl FnOnce(&mut ServerConfig)) -> Option<Api> {
    if std::env::var_os("WASMKERNEL_TEST_SET").is_none() {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return None;
    }
    let (dir, mut cfg, signer) = setup(true);
    change(&mut cfg);
    Some(serve(dir, cfg, signer))
}

/// A good token's claims for test-a in `environment`.
fn spec(environment: &str) -> TokenSpec {
    TokenSpec {
        account: "test-a".into(),
        environment: environment.into(),
        ..Default::default()
    }
}

/// The token's claims with `iat` and `exp` set.
fn timed(environment: &str, iat: u64, exp: u64) -> TokenSpec {
    TokenSpec {
        iat,
        exp,
        ..spec(environment)
    }
}

/// Unix seconds now, taken in the first half of a second: the server's clock reads the same
/// second for the next half second, so a 1 s margin of a test cannot be crossed.
fn second_start() -> u64 {
    loop {
        let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        if now.subsec_millis() < 500 {
            return now.as_secs();
        }
        std::thread::sleep(Duration::from_millis(u64::from(1010 - now.subsec_millis())));
    }
}

struct Reply {
    status: StatusCode,
    body: Vec<u8>,
}

impl Reply {
    fn json(&self) -> Value {
        serde_json::from_slice(&self.body)
            .unwrap_or_else(|e| panic!("not json ({e}): {:?}", String::from_utf8_lossy(&self.body)))
    }

    fn error(&self) -> (String, String) {
        let v = self.json();
        let field = |k: &str| v["error"][k].as_str().unwrap().to_string();
        (field("kind"), field("message"))
    }

    fn names(&self) -> Vec<String> {
        let v = self.json();
        let all = v["sandboxes"].as_array().unwrap();
        all.iter()
            .map(|s| s["name"].as_str().unwrap().to_string())
            .collect()
    }
}

async fn send(
    app: &Router,
    method: &str,
    path: &str,
    bearer: Option<&str>,
    idem: Option<&str>,
    body: Option<Value>,
) -> Reply {
    let mut req = Request::builder().method(method).uri(path);
    if let Some(b) = bearer {
        req = req.header("authorization", format!("Bearer {b}"));
    }
    if let Some(i) = idem {
        req = req.header("idempotency-key", i);
    }
    let body = body.map_or_else(Vec::new, |v| serde_json::to_vec(&v).unwrap());
    let resp = app
        .clone()
        .oneshot(req.body(Body::from(body)).unwrap())
        .await
        .unwrap();
    let status = resp.status();
    let body = resp
        .into_body()
        .collect()
        .await
        .unwrap()
        .to_bytes()
        .to_vec();
    Reply { status, body }
}

async fn list(app: &Router, token: &str) -> Reply {
    send(app, "GET", "/v1/sandboxes", Some(token), None, None).await
}

/// The token with one byte of its signature changed.
fn bad_signature(token: &str) -> String {
    let (signed, sig) = token.rsplit_once('.').unwrap();
    let mut sig = b64::decode_url(sig).unwrap();
    sig[10] ^= 1;
    format!("{signed}.{}", b64::encode_url(&sig))
}

/// A registry entry as a create would make it.
fn entry(account: &str, environment: &str, name: &str) -> Entry {
    let at = SystemTime::now();
    Entry {
        account: account.into(),
        environment: environment.into(),
        host: LOCAL_HOST.into(),
        plan: "dev".into(),
        name: name.into(),
        profile: ProfileKey {
            template: "minimal".into(),
            cpus: 2,
            memory_mib: 512,
            disk_mib: 1024,
            kernel_set: "d972500+d7.1".into(),
            cpu_engine: CpuEngine::Default,
        },
        kept: false,
        created_at: at,
        last_used: at,
        idle: Duration::from_secs(1800),
    }
}

#[tokio::test]
async fn a_good_token_is_accepted_and_lists_its_environment() {
    let (dir, cfg, signer) = setup(true);
    // test-a has one sandbox in x and one in y; list needs no kernel.
    {
        let reg = Registry::load(cfg.state_dir.join("registry.json"));
        for (env, name) in [("x", "in-x"), ("y", "in-y")] {
            let mut r = reg.reserve("test-a", env, name).unwrap();
            r.commit(entry("test-a", env, name)).unwrap();
        }
    }
    let t = serve(dir, cfg, signer);
    for (env, names) in [("x", vec!["in-x"]), ("y", vec!["in-y"]), ("z", vec![])] {
        let r = list(&t.app, &t.token(env)).await;
        assert_eq!(r.status, StatusCode::OK, "{env}: {:?}", r.json());
        assert_eq!(r.names(), names, "{env}");
    }
    // Another account's token sees none of test-a's.
    let b = t.signer.token(&TokenSpec {
        account: "test-b".into(),
        ..spec("x")
    });
    assert_eq!(list(&t.app, &b).await.names(), Vec::<String>::new());
}

#[tokio::test]
async fn each_bad_token_is_401_with_its_reason() {
    let t = api(true);
    let now = second_start();
    let unpublished = Signer::generate();
    let tok = |s: TokenSpec| t.signer.token(&s);
    let cases = [
        (
            "wrong aud",
            tok(TokenSpec {
                aud: "storage".into(),
                ..spec("x")
            }),
            "the token's audience is not the one configured",
        ),
        (
            "wrong iss",
            tok(TokenSpec {
                iss: "golem-other".into(),
                ..spec("x")
            }),
            "the token's issuer is not the one configured",
        ),
        (
            "61 s past exp",
            tok(timed("x", now - 361, now - 61)),
            "the token expired",
        ),
        (
            "bad signature",
            bad_signature(&t.token("x")),
            "the token's signature does not verify",
        ),
        (
            "unknown kid",
            tok(TokenSpec {
                kid: Some("0123456789abcdef".into()),
                ..spec("x")
            }),
            "the token's key id is not in the jwks",
        ),
        (
            "a key the jwks does not have",
            unpublished.token(&spec("x")),
            "the token's key id is not in the jwks",
        ),
        (
            "tool bash",
            tok(TokenSpec {
                tool: Some("bash".into()),
                ..spec("x")
            }),
            "the token's tool is not compute",
        ),
        (
            "unknown plan",
            tok(TokenSpec {
                plan: Some("gold".into()),
                ..spec("x")
            }),
            "the token's plan is not in the config",
        ),
        (
            "alg none",
            tok(TokenSpec {
                alg: Some("none".into()),
                ..spec("x")
            }),
            "the token's algorithm is not EdDSA",
        ),
        (
            "alg HS256",
            tok(TokenSpec {
                alg: Some("HS256".into()),
                ..spec("x")
            }),
            "the token's algorithm is not EdDSA",
        ),
        (
            "the registry's admin token",
            tok(TokenSpec {
                sub: "service:registry".into(),
                ..spec("x")
            }),
            "the token's subject may not make this call",
        ),
        (
            "environment default",
            tok(spec("default")),
            "the token's environment default is reserved for key mode",
        ),
        (
            "an environment with a colon",
            tok(spec("x:y")),
            "the token is malformed: its environment is not 1 to 64 of A-Z a-z 0-9 _ -",
        ),
    ];
    for (what, token, reason) in cases {
        let r = list(&t.app, &token).await;
        assert_eq!(r.status, StatusCode::UNAUTHORIZED, "{what}");
        assert_eq!(r.error(), ("unauthorized".into(), reason.into()), "{what}");
    }
    // The same router takes a good token.
    assert_eq!(list(&t.app, &t.token("x")).await.status, StatusCode::OK);
}

#[tokio::test]
async fn skew_is_60_s_both_ways() {
    let t = api(true);
    let now = second_start();
    for (what, iat, exp, status) in [
        ("59 s past exp", now - 359, now - 59, StatusCode::OK),
        ("iat 59 s ahead", now + 59, now + 359, StatusCode::OK),
        (
            "iat 61 s ahead",
            now + 61,
            now + 361,
            StatusCode::UNAUTHORIZED,
        ),
    ] {
        let r = list(&t.app, &t.signer.token(&timed("x", iat, exp))).await;
        assert_eq!(r.status, status, "{what}: {:?}", r.json());
    }
    let r = list(&t.app, &t.signer.token(&timed("x", now + 61, now + 361))).await;
    assert_eq!(r.error().1, "the token is not valid yet");
}

#[tokio::test]
async fn a_token_living_over_5_minutes_is_refused() {
    let t = api(true);
    let now = second_start();
    for (iat, exp) in [
        (now, now + 301),
        (now - 100, now + 201),
        (now, now + 86_400),
    ] {
        let r = list(&t.app, &t.signer.token(&timed("x", iat, exp))).await;
        assert_eq!(r.status, StatusCode::UNAUTHORIZED, "{iat} {exp}");
        assert_eq!(r.error().1, "the token lives over 300 s");
    }
    let r = list(&t.app, &t.signer.token(&timed("x", now, now + 300))).await;
    assert_eq!(r.status, StatusCode::OK);
}

#[tokio::test]
async fn a_new_kid_is_loaded_by_one_reload() {
    let t = api(true);
    let tokens = t.auth.tokens().unwrap();
    let next = Signer::generate();
    assert_ne!(next.kid(), t.signer.kid());
    assert_eq!(list(&t.app, &t.token("x")).await.status, StatusCode::OK);
    assert_eq!(tokens.reloads(), 0);

    // Golem publishes its next key beside the current one, then signs with it.
    let both = json!({"keys": [t.signer.jwk(), next.jwk()]});
    fs::write(t.jwks_file(), both.to_string()).unwrap();
    let r = list(&t.app, &next.token(&spec("x"))).await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    assert_eq!(tokens.reloads(), 1);

    // A kid that is in no jwks: 401, and a burst of them within 30 s reloads no more.
    let unknown = t.signer.token(&TokenSpec {
        kid: Some("fedcba9876543210".into()),
        ..spec("x")
    });
    let started = Instant::now();
    for _ in 0..11 {
        let r = list(&t.app, &unknown).await;
        assert_eq!(r.status, StatusCode::UNAUTHORIZED);
        assert_eq!(r.error().1, "the token's key id is not in the jwks");
    }
    assert!(started.elapsed() < Duration::from_secs(30));
    assert_eq!(tokens.reloads(), 1);
    // Both published keys still pass, with no reload.
    assert_eq!(list(&t.app, &t.token("x")).await.status, StatusCode::OK);
    assert_eq!(
        list(&t.app, &next.token(&spec("x"))).await.status,
        StatusCode::OK
    );
    assert_eq!(tokens.reloads(), 1);
}

#[tokio::test]
async fn keys_off_refuses_bearer_keys() {
    let t = api(false);
    let r = list(&t.app, "test-a-key").await;
    assert_eq!(r.status, StatusCode::UNAUTHORIZED);
    assert_eq!(r.error().0, "unauthorized");
    let r = send(&t.app, "GET", "/v1/sandboxes", None, None, None).await;
    assert_eq!(r.status, StatusCode::UNAUTHORIZED);
    assert_eq!(
        r.error().1,
        "missing token: send Authorization: Bearer <token>"
    );
    assert_eq!(list(&t.app, &t.token("x")).await.status, StatusCode::OK);

    // With keys on, a key passes beside the tokens.
    let t = api(true);
    assert_eq!(list(&t.app, "test-a-key").await.status, StatusCode::OK);
    assert_eq!(list(&t.app, &t.token("x")).await.status, StatusCode::OK);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn the_token_is_checked_only_at_the_start() {
    let Some(t) = kernel_api() else { return };
    let made = send(
        &t.app,
        "POST",
        "/v1/sandboxes",
        Some(&t.token("x")),
        None,
        Some(json!({"name": "s"})),
    )
    .await;
    assert_eq!(made.status, StatusCode::CREATED, "{:?}", made.json());

    // Its exp + 60 s passes 2 s into the run.
    let now = second_start();
    let late = t.signer.token(&timed("x", now - 358, now - 58));
    let script = json!({"script": "sleep 4"});
    let r = send(
        &t.app,
        "POST",
        "/v1/sandboxes/s/run",
        Some(&late),
        None,
        Some(script),
    )
    .await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    assert_eq!(r.json()["exit"], json!({"kind": "status", "code": 0}));
    assert!(r.json()["duration_ms"].as_u64().unwrap() >= 4000);
    // The next request with it is refused.
    let r = send(&t.app, "GET", "/v1/sandboxes/s", Some(&late), None, None).await;
    assert_eq!(r.status, StatusCode::UNAUTHORIZED);
    assert_eq!(r.error().1, "the token expired");
    send(
        &t.app,
        "DELETE",
        "/v1/sandboxes/s",
        Some(&t.token("x")),
        None,
        None,
    )
    .await;
}

#[tokio::test]
async fn another_environments_sandbox_is_404() {
    let Some(t) = kernel_api() else { return };
    let (x, y) = (t.token("x"), t.token("y"));
    let name = Some(json!({"name": "s"}));
    let r = send(&t.app, "POST", "/v1/sandboxes", Some(&x), None, name).await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());

    let script = Some(json!({"script": "true"}));
    for (method, path, body) in [
        ("GET", "/v1/sandboxes/s", None),
        ("POST", "/v1/sandboxes/s/run", script),
        ("DELETE", "/v1/sandboxes/s", None),
    ] {
        let r = send(&t.app, method, path, Some(&y), None, body).await;
        assert_eq!(r.status, StatusCode::NOT_FOUND, "{method} {path}");
        assert_eq!(r.error().0, "not-found");
    }
    assert_eq!(list(&t.app, &y).await.names(), Vec::<String>::new());
    let r = send(&t.app, "GET", "/v1/sandboxes/s", Some(&x), None, None).await;
    assert_eq!(r.status, StatusCode::OK);
    let r = send(&t.app, "DELETE", "/v1/sandboxes/s", Some(&x), None, None).await;
    assert_eq!(r.status, StatusCode::NO_CONTENT);
}

#[tokio::test]
async fn an_idempotency_key_of_one_environment_is_not_replayed_in_another() {
    let Some(t) = kernel_api() else { return };
    let (x, y) = (t.token("x"), t.token("y"));
    let create = |token: &str| {
        let (app, token) = (t.app.clone(), token.to_string());
        async move {
            let r = send(
                &app,
                "POST",
                "/v1/sandboxes",
                Some(&token),
                Some("same"),
                None,
            )
            .await;
            assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
            r.json()["name"].as_str().unwrap().to_string()
        }
    };
    let in_x = create(&x).await;
    // x's own retry is its first answer.
    assert_eq!(create(&x).await, in_x);
    // y's request with the same key and body runs: a sandbox of its own.
    let in_y = create(&y).await;
    assert_ne!(in_y, in_x);
    assert_eq!(list(&t.app, &x).await.names(), std::slice::from_ref(&in_x));
    assert_eq!(list(&t.app, &y).await.names(), std::slice::from_ref(&in_y));
    for (token, name) in [(&x, &in_x), (&y, &in_y)] {
        let path = format!("/v1/sandboxes/{name}");
        send(&t.app, "DELETE", &path, Some(token), None, None).await;
    }
}

#[tokio::test]
async fn the_gate_stores_each_calls_hosts_and_network() {
    let t = api(true);
    let stored = |owner_key: &str| t.svc.hosts().get(owner_key);
    // x's token lists hosts and asks for `open`, which plan dev does not grant (D1).
    let wide = t.signer.token(&TokenSpec {
        hosts: vec!["Api.Example.com.".into(), "*".into()],
        network: Some(Network::Open),
        ..spec("x")
    });
    assert_eq!(list(&t.app, &wide).await.status, StatusCode::OK);
    let api = vec!["api.example.com".to_string()];
    assert_eq!(stored("test-a:x"), Some((Network::Mirrors, api.clone())));
    assert_eq!(stored("test-a:y"), None);
    // y's call stores y's; x's stays.
    assert_eq!(list(&t.app, &t.token("y")).await.status, StatusCode::OK);
    assert_eq!(stored("test-a:y"), Some((Network::Mirrors, vec![])));
    assert_eq!(stored("test-a:x"), Some((Network::Mirrors, api)));
    // x's next token drops its hosts: the stored list follows, also for a call that fails later.
    let r = send(
        &t.app,
        "GET",
        "/v1/sandboxes/nope",
        Some(&t.token("x")),
        None,
        None,
    )
    .await;
    assert_eq!(r.status, StatusCode::NOT_FOUND);
    assert_eq!(stored("test-a:x"), Some((Network::Mirrors, vec![])));
    // A refused token stores nothing.
    let refused = t.signer.token(&TokenSpec {
        hosts: vec!["evil.example".into()],
        tool: Some("bash".into()),
        ..spec("z")
    });
    assert_eq!(
        list(&t.app, &refused).await.status,
        StatusCode::UNAUTHORIZED
    );
    assert_eq!(stored("test-a:z"), None);
    // Key mode stores its TOML hosts under the account id.
    assert_eq!(list(&t.app, "test-a-key").await.status, StatusCode::OK);
    let toml = vec!["example.org".to_string()];
    assert_eq!(stored("test-a"), Some((Network::Mirrors, toml)));
    assert!(t.dir.0.join("hosts.json").is_file());
}

#[tokio::test]
async fn create_shows_the_cut() {
    let Some(t) = kernel_api_with(|cfg| cfg.plans.get_mut("dev").unwrap().max_hosts = 2) else {
        return;
    };
    let token = t.signer.token(&TokenSpec {
        hosts: vec!["a.example".into(), "b.example".into(), "c.example".into()],
        ..spec("x")
    });
    let name = Some(json!({"name": "s"}));
    let r = send(&t.app, "POST", "/v1/sandboxes", Some(&token), None, name).await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    let v = r.json();
    assert_eq!(v["hosts"], json!(["a.example", "b.example"]));
    assert_eq!(
        v["hosts_cut"],
        json!([{"host": "c.example", "reason": "over-cap"}])
    );
    // Nothing cut: an empty list.
    let r = send(
        &t.app,
        "POST",
        "/v1/sandboxes",
        Some(&t.token("y")),
        None,
        None,
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    assert_eq!(
        (&r.json()["hosts"], &r.json()["hosts_cut"]),
        (&json!([]), &json!([]))
    );
}

/// A token of the registry (`service:registry`) for `account`.
fn admin_token(t: &Api, account: &str) -> String {
    t.signer.token(&TokenSpec {
        sub: "service:registry".into(),
        account: account.into(),
        environment: String::new(),
        tool: None,
        plan: None,
        ..Default::default()
    })
}

async fn delete_environment(app: &Router, path: &str, bearer: Option<&str>) -> Reply {
    send(app, "DELETE", path, bearer, None, None).await
}

#[tokio::test]
async fn the_admin_route_refuses_an_agent_token() {
    let t = api(true);
    let path = "/v1/admin/environments/x";
    let cases = [
        (
            Some(t.token("x")),
            "the token's subject may not make this call",
        ),
        (
            Some("test-a-key".to_string()),
            "the token is malformed: it is not three parts",
        ),
        (None, "missing token: send Authorization: Bearer <token>"),
        (
            Some(bad_signature(&admin_token(&t, "test-a"))),
            "the token's signature does not verify",
        ),
    ];
    for (bearer, reason) in cases {
        let r = delete_environment(&t.app, path, bearer.as_deref()).await;
        assert_eq!(r.status, StatusCode::UNAUTHORIZED, "{reason}");
        assert_eq!(r.error(), ("unauthorized".into(), reason.into()));
    }
    // An admin token's account is an id like any other.
    let odd = admin_token(&t, "a:b");
    let r = delete_environment(&t.app, path, Some(&odd)).await;
    assert_eq!(r.status, StatusCode::UNAUTHORIZED);
    assert_eq!(
        r.error().1,
        "the token is malformed: its account is not 1 to 64 of A-Z a-z 0-9 _ -"
    );
    // And an admin token makes no sandbox call.
    let r = list(&t.app, &admin_token(&t, "test-a")).await;
    assert_eq!(r.status, StatusCode::UNAUTHORIZED);
    assert_eq!(r.error().1, "the token's subject may not make this call");
}

#[tokio::test]
async fn the_admin_route_checks_the_environment_id() {
    let t = api(true);
    let admin = admin_token(&t, "test-a");
    let cases = [
        ("default", "environment default is reserved for key mode"),
        (
            "a.b",
            "bad environment \"a.b\": use 1 to 64 of A-Z a-z 0-9 _ -",
        ),
    ];
    for (id, message) in cases {
        let path = format!("/v1/admin/environments/{id}");
        let r = delete_environment(&t.app, &path, Some(&admin)).await;
        assert_eq!(r.status, StatusCode::BAD_REQUEST, "{id}");
        assert_eq!(r.error(), ("bad-name".into(), message.into()), "{id}");
    }
    // An environment with no sandbox has none to delete.
    let r = delete_environment(&t.app, "/v1/admin/environments/empty", Some(&admin)).await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    assert_eq!(r.json(), json!({"deleted": 0}));
}

#[tokio::test]
async fn the_admin_route_takes_the_registry_token() {
    let Some(t) = kernel_api() else { return };
    let b_x = t.signer.token(&TokenSpec {
        account: "test-b".into(),
        ..spec("x")
    });
    // test-a: two in x, one created with a key; one in y. test-b: one in its own x.
    for (token, name, idem) in [
        (t.token("x"), "s", Some("k1")),
        (t.token("x"), "k", None),
        (t.token("y"), "s", None),
        (b_x.clone(), "s", None),
    ] {
        let body = Some(json!({"name": name, "keep": name == "k"}));
        let r = send(&t.app, "POST", "/v1/sandboxes", Some(&token), idem, body).await;
        assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    }
    let x = "/v1/admin/environments/x";
    let r = delete_environment(&t.app, x, Some(&admin_token(&t, "test-a"))).await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    assert_eq!(r.json(), json!({"deleted": 2}));
    // x's hosts and its idempotency answers go with it; y's hosts stay.
    assert_eq!(t.svc.hosts().get("test-a:x"), None);
    assert!(t.svc.hosts().get("test-a:y").is_some());
    assert_eq!(
        list(&t.app, &t.token("x")).await.names(),
        Vec::<String>::new()
    );
    assert_eq!(list(&t.app, &t.token("y")).await.names(), ["s"]);
    assert_eq!(list(&t.app, &b_x).await.names(), ["s"]);
    let body = serde_json::to_vec(&json!({"name": "s", "keep": false})).unwrap();
    let hash = idempotency::request_hash("POST", "/v1/sandboxes", &body);
    let store = Store::new(&t.dir.0);
    assert!(matches!(
        store.begin("test-a:x", "k1", &hash).await,
        Begin::Run(_)
    ));
}

#[tokio::test]
async fn a_second_delete_returns_0() {
    let Some(t) = kernel_api() else { return };
    let name = Some(json!({"name": "s"}));
    let r = send(
        &t.app,
        "POST",
        "/v1/sandboxes",
        Some(&t.token("x")),
        None,
        name,
    )
    .await;
    assert_eq!(r.status, StatusCode::CREATED, "{:?}", r.json());
    let admin = admin_token(&t, "test-a");
    let x = "/v1/admin/environments/x";
    for deleted in [1, 0] {
        let r = delete_environment(&t.app, x, Some(&admin)).await;
        assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
        assert_eq!(r.json(), json!({"deleted": deleted}));
    }
    // Then x takes no sandbox, and its calls store no host list.
    let name = Some(json!({"name": "s"}));
    let r = send(
        &t.app,
        "POST",
        "/v1/sandboxes",
        Some(&t.token("x")),
        None,
        name,
    )
    .await;
    assert_eq!(r.status, StatusCode::CONFLICT, "{:?}", r.json());
    assert_eq!(
        r.error(),
        ("busy".into(), "the environment was deleted".into())
    );
    assert_eq!(t.svc.hosts().get("test-a:x"), None);
}

#[tokio::test]
async fn key_mode_deletes_with_the_admin_key_and_an_account() {
    let admin_key = "test-admin-key";
    let with_key = |keys: bool| {
        let (dir, mut cfg, signer) = setup(keys);
        cfg.auth.admin_key_sha256 = Some(Sha256::digest(admin_key.as_bytes()).into());
        serve(dir, cfg, signer)
    };
    let t = with_key(true);
    let at = |q: &str| format!("/v1/admin/environments/default{q}");
    let r = delete_environment(&t.app, &at("?account=test-a"), Some(admin_key)).await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    assert_eq!(r.json(), json!({"deleted": 0}));
    let r = delete_environment(&t.app, &at(""), Some(admin_key)).await;
    assert_eq!(r.status, StatusCode::BAD_REQUEST);
    assert_eq!(
        r.error(),
        ("out-of-range".into(), "the query needs account=<id>".into())
    );
    let r = delete_environment(&t.app, &at("?account=a.b"), Some(admin_key)).await;
    assert_eq!(r.status, StatusCode::BAD_REQUEST);
    assert_eq!(r.error().0, "bad-name");
    // An account id that 0.1.x took, which a token could not name, is its own.
    let (dir, mut cfg, signer) = setup(true);
    cfg.auth.admin_key_sha256 = Some(Sha256::digest(admin_key.as_bytes()).into());
    cfg.accounts[0].id = "a.b".into();
    let old = serve(dir, cfg, signer);
    let r = delete_environment(&old.app, &at("?account=a.b"), Some(admin_key)).await;
    assert_eq!(r.status, StatusCode::OK, "{:?}", r.json());
    assert_eq!(r.json(), json!({"deleted": 0}));
    // An account's key is no admin key, nor is the admin key an account's.
    let r = delete_environment(&t.app, &at("?account=test-a"), Some("test-a-key")).await;
    assert_eq!(r.status, StatusCode::UNAUTHORIZED);
    assert_eq!(
        list(&t.app, admin_key).await.status,
        StatusCode::UNAUTHORIZED
    );
    // Without an admin key, or with the keys off, key mode has no admin route.
    for t in [api(true), with_key(false)] {
        let r = delete_environment(&t.app, &at("?account=test-a"), Some(admin_key)).await;
        assert_eq!(r.status, StatusCode::UNAUTHORIZED);
        assert_eq!(r.error().0, "unauthorized");
    }
}

#[tokio::test]
async fn a_sandbox_that_cannot_go_is_named_and_stays() {
    let (dir, cfg, signer) = setup(true);
    // An entry whose kernel set the config lacks: its profile cannot open, so it cannot end.
    {
        let reg = Registry::load(cfg.state_dir.join("registry.json"));
        let mut stuck = entry("test-a", "x", "stuck");
        stuck.profile.kernel_set = "gone".into();
        let mut r = reg.reserve("test-a", "x", "stuck").unwrap();
        r.commit(stuck).unwrap();
    }
    let t = serve(dir, cfg, signer);
    let admin = admin_token(&t, "test-a");
    let named = "the environment's sandboxes stuck were not deleted (0 were); call again";
    // Each call fails the same way, and in between x stays closed.
    for _ in 0..2 {
        let r = delete_environment(&t.app, "/v1/admin/environments/x", Some(&admin)).await;
        assert_eq!(r.status, StatusCode::CONFLICT);
        assert_eq!(r.error(), ("busy".into(), named.into()));
        let name = Some(json!({"name": "n"}));
        let r = send(
            &t.app,
            "POST",
            "/v1/sandboxes",
            Some(&t.token("x")),
            None,
            name,
        )
        .await;
        assert_eq!(r.status, StatusCode::CONFLICT, "{:?}", r.json());
        assert_eq!(
            r.error(),
            ("busy".into(), "the environment is being deleted".into())
        );
    }
    assert_eq!(list(&t.app, &t.token("x")).await.names(), ["stuck"]);
}

#[tokio::test]
async fn an_unusable_registry_refuses_the_delete_and_keeps_the_environment() {
    let (dir, cfg, signer) = setup(true);
    fs::write(cfg.state_dir.join("registry.json"), b"{ not json").unwrap();
    let t = serve(dir, cfg, signer);
    // x has a stored host list and a stored answer.
    let with_hosts = |hosts: &[&str]| {
        t.signer.token(&TokenSpec {
            hosts: hosts.iter().map(|h| h.to_string()).collect(),
            ..spec("x")
        })
    };
    assert_eq!(
        list(&t.app, &with_hosts(&["a.example"])).await.status,
        StatusCode::OK
    );
    let Begin::Run(g) = t.svc.idempotency().begin("test-a:x", "k", "h").await else {
        panic!("the key must run");
    };
    let answer = Answer {
        status: 201,
        content_type: None,
        body: b"made".to_vec(),
    };
    g.finish(&answer).await;

    let admin = admin_token(&t, "test-a");
    let r = delete_environment(&t.app, "/v1/admin/environments/x", Some(&admin)).await;
    assert_eq!(r.status, StatusCode::INTERNAL_SERVER_ERROR);
    assert_eq!(r.error(), ("internal".into(), "internal error".into()));
    // Nothing of x was forgotten, and no mark was left: x's next token stores its list.
    let stored = |hosts: &[&str]| {
        Some((
            Network::Mirrors,
            hosts.iter().map(|h| h.to_string()).collect(),
        ))
    };
    assert_eq!(t.svc.hosts().get("test-a:x"), stored(&["a.example"]));
    let kept = t.svc.idempotency().begin("test-a:x", "k", "h").await;
    assert!(matches!(kept, Begin::Replay(a) if a.body == b"made"));
    assert_eq!(
        list(&t.app, &with_hosts(&["b.example"])).await.status,
        StatusCode::OK
    );
    assert_eq!(t.svc.hosts().get("test-a:x"), stored(&["b.example"]));
}
