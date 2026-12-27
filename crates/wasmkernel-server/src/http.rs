// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The HTTP API under `/v1`: JSON in and out, a bearer key per account or a signed token per
//! call, and an `Idempotency-Key` on any call that changes state. Every `Service` call blocks, so
//! each runs in `spawn_blocking`, and so does a token check, which can reload the JWKS. The admin
//! routes under `/v1/admin` are outside the gate and check their own caller.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Debug;
use std::future::Future;
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use axum::body::{Body, Bytes, to_bytes};
use axum::extract::{DefaultBodyLimit, Extension, Path, Query, Request, State};
use axum::http::header::CONTENT_TYPE;
use axum::http::{HeaderMap, Method, StatusCode};
use axum::middleware::{self, Next};
use axum::response::{IntoResponse, Response};
use axum::routing::{self, get, post};
use axum::serve::Listener;
use axum::{Json, Router};
use serde::Deserialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use tokio::sync::Notify;
use wasmkernel_sandbox::{Exit, StateView};

use crate::archive::ARCHIVE_TAR_LIMIT;
use crate::auth::{self, Admin, Auth};
use crate::b64;
use crate::caller::{Caller, DEFAULT_ENVIRONMENT};
use crate::config::Network;
use crate::guest_http::{HttpAnswer, HttpCall};
use crate::hosts::Updated;
use crate::idempotency::{self, Answer, Begin, Store};
use crate::service::{
    AccountView, MAX_FILE_BYTES, RunRequest, RunResult, SandboxView, Service, ServiceError,
};
use crate::settings::Requested;

/// A request body: a file or stdin at the library's cap, as base64 when it is stdin, and room for
/// the rest of a run's JSON. axum's own default of 2 MB is too small for either.
const BODY_LIMIT: usize = MAX_FILE_BYTES / 3 * 4 + (1 << 20);
/// The body of the archive route: a raw tar at the archive caps.
const ARCHIVE_BODY_LIMIT: usize = ARCHIVE_TAR_LIMIT as usize;

#[derive(Clone)]
struct App {
    service: Arc<Service>,
    auth: Arc<Auth>,
    store: Arc<Store>,
    detached: Arc<Detached>,
}

/// The keyed calls running in tasks of their own, which outlive a client that went away.
#[derive(Default)]
struct Detached {
    running: Mutex<usize>,
    ended: Notify,
}

/// One running keyed call; its drop counts it out.
struct Running(Arc<Detached>);

impl Detached {
    fn begin(self: &Arc<Self>) -> Running {
        *self.running.lock().unwrap_or_else(|e| e.into_inner()) += 1;
        Running(self.clone())
    }

    fn count(&self) -> usize {
        *self.running.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Returns once none runs.
    async fn none(&self) {
        loop {
            let ended = self.ended.notified();
            tokio::pin!(ended);
            ended.as_mut().enable();
            if self.count() == 0 {
                return;
            }
            ended.await;
        }
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        let mut running = self.0.running.lock().unwrap_or_else(|e| e.into_inner());
        *running -= 1;
        if *running == 0 {
            self.0.ended.notify_waiters();
        }
    }
}

pub fn router(service: Arc<Service>, auth: Arc<Auth>) -> Router {
    app(service, auth).0
}

/// Serves the API on `listener` (TCP, or `tls::TlsListener`) until `stop` completes. Then it
/// takes no new request, lets the open ones end, and returns once every keyed call has stored
/// its answer, also one whose client went away: only then may the service shut down.
pub async fn serve<L>(
    listener: L,
    service: Arc<Service>,
    auth: Arc<Auth>,
    stop: impl Future<Output = ()> + Send + 'static,
) -> std::io::Result<()>
where
    L: Listener,
    L::Addr: Debug,
{
    let (router, detached) = app(service, auth);
    let served = axum::serve(listener, router)
        .with_graceful_shutdown(stop)
        .await;
    detached.none().await;
    served
}

fn app(service: Arc<Service>, auth: Arc<Auth>) -> (Router, Arc<Detached>) {
    let store = service.idempotency().clone();
    let detached = Arc::new(Detached::default());
    let app = App {
        service,
        auth,
        store,
        detached: detached.clone(),
    };
    let router = Router::new()
        .route("/v1/sandboxes", post(create).get(list))
        .route("/v1/sandboxes/{name}", get(show).delete(delete))
        .route("/v1/sandboxes/{name}/run", post(run))
        .route("/v1/sandboxes/{name}/files", get(read_file).put(write_file))
        .route("/v1/sandboxes/{name}/fork", post(fork))
        .route("/v1/sandboxes/{name}/keep", post(keep))
        .route("/v1/sandboxes/{name}/http", post(call_http))
        .route(
            "/v1/sandboxes/{name}/archive",
            get(get_archive)
                .put(put_archive)
                .layer(DefaultBodyLimit::max(ARCHIVE_BODY_LIMIT)),
        )
        .route("/v1/account", get(account))
        .fallback(|| async { ApiError::new(StatusCode::NOT_FOUND, "not-found", "no such route") })
        .layer(middleware::from_fn_with_state(app.clone(), gate))
        .layer(DefaultBodyLimit::max(BODY_LIMIT));
    // Added after the gate's layer, so the gate, which takes sandbox callers only, is not on it.
    let admin = Router::new().route(
        "/v1/admin/environments/{id}",
        routing::delete(delete_environment),
    );
    (router.merge(admin).with_state(app), detached)
}

struct ApiError {
    status: StatusCode,
    kind: &'static str,
    message: String,
}

impl ApiError {
    fn new(status: StatusCode, kind: &'static str, message: impl Into<String>) -> ApiError {
        ApiError {
            status,
            kind,
            message: message.into(),
        }
    }

    fn bad(message: impl Into<String>) -> ApiError {
        ApiError::new(StatusCode::BAD_REQUEST, "out-of-range", message)
    }
}

impl IntoResponse for ApiError {
    fn into_response(self) -> Response {
        let body = json!({"error": {"kind": self.kind, "message": self.message}});
        (self.status, Json(body)).into_response()
    }
}

impl From<auth::Refused> for ApiError {
    fn from(refused: auth::Refused) -> ApiError {
        ApiError::new(
            StatusCode::UNAUTHORIZED,
            "unauthorized",
            refused.to_string(),
        )
    }
}

impl From<ServiceError> for ApiError {
    fn from(e: ServiceError) -> ApiError {
        use ServiceError as E;
        let (status, kind) = match &e {
            E::OverCap(_) => (StatusCode::BAD_REQUEST, "over-cap"),
            E::OutOfRange(_) => (StatusCode::BAD_REQUEST, "out-of-range"),
            E::UnknownTemplate(_) => (StatusCode::BAD_REQUEST, "unknown-template"),
            E::BadName(_) => (StatusCode::BAD_REQUEST, "bad-name"),
            E::File(_) => (StatusCode::BAD_REQUEST, "file-error"),
            E::NotFound(_) => (StatusCode::NOT_FOUND, "not-found"),
            E::NameTaken(_) => (StatusCode::CONFLICT, "name-taken"),
            E::Busy(_) => (StatusCode::CONFLICT, "busy"),
            E::Quota(_) => (StatusCode::TOO_MANY_REQUESTS, "quota"),
            E::ServerFull(_) => (StatusCode::SERVICE_UNAVAILABLE, "server-full"),
            E::NothingListens(_) => (StatusCode::BAD_GATEWAY, "nothing-listens"),
            E::TimedOut(_) => (StatusCode::GATEWAY_TIMEOUT, "timeout"),
            E::BadResponse(_) => (StatusCode::BAD_GATEWAY, "bad-response"),
            E::OverLimit(_) => (StatusCode::BAD_REQUEST, "over-cap"),
            E::BadArchive(_) => (StatusCode::BAD_REQUEST, "bad-archive"),
            E::Internal(detail) => {
                // The detail can name host paths: it goes to the log, never to the client.
                eprintln!("wasmkernel-server: internal error: {detail}");
                (StatusCode::INTERNAL_SERVER_ERROR, "internal")
            }
            E::Ended(_) | E::NewBoot(_) | E::NoBase(_) => {
                // Answers from the machines that the service handles: never expected here.
                eprintln!("wasmkernel-server: internal error: {e:?} reached the API");
                (StatusCode::INTERNAL_SERVER_ERROR, "internal")
            }
        };
        // `Display` of `Internal` is already generic.
        ApiError::new(status, kind, e.to_string())
    }
}

/// The most bytes the gate reads of a request's body: the archive route's own limit for a push,
/// else `BODY_LIMIT`.
fn body_limit(method: &Method, path: &str) -> usize {
    let archive = path
        .strip_prefix("/v1/sandboxes/")
        .and_then(|rest| rest.strip_suffix("/archive"))
        .is_some_and(|name| !name.is_empty() && !name.contains('/'));
    match archive && *method == Method::PUT {
        true => ARCHIVE_BODY_LIMIT,
        false => BODY_LIMIT,
    }
}

/// Runs a blocking service call off the async threads.
async fn blocking<T: Send + 'static>(
    f: impl FnOnce() -> Result<T, ServiceError> + Send + 'static,
) -> Result<T, ApiError> {
    match tokio::task::spawn_blocking(f).await {
        Ok(r) => r.map_err(ApiError::from),
        Err(e) => Err(ServiceError::Internal(format!("service call failed: {e}")).into()),
    }
}

/// The key or token check, the caller's hosts, the idempotency check and the body limit, before
/// any handler. A token is checked here, at the start, and never again: a long `run` is not cut
/// when it expires. The handlers find the `Caller` and its hosts' `Updated` in the request's
/// extensions; the caller's owner key scopes the idempotency keys.
async fn gate(State(app): State<App>, req: Request, next: Next) -> Response {
    let bearer = auth::bearer(req.headers()).map(str::to_string);
    let (auth, service) = (app.auth.clone(), app.service.clone());
    let checked = tokio::task::spawn_blocking(move || {
        let caller = auth.caller(service.config(), bearer.as_deref(), SystemTime::now())?;
        let updated = service.update_hosts(&caller);
        Ok::<_, auth::Refused>((caller, updated))
    });
    let (caller, updated) = match checked.await {
        Ok(Ok((caller, Ok(updated)))) => (caller, updated),
        Ok(Ok((_, Err(e)))) => return ApiError::from(e).into_response(),
        Ok(Err(refused)) => return ApiError::from(refused).into_response(),
        Err(e) => {
            return ApiError::from(ServiceError::Internal(format!("auth failed: {e}")))
                .into_response();
        }
    };
    let limit = body_limit(req.method(), req.uri().path());
    let (mut parts, body) = req.into_parts();
    let Ok(bytes) = to_bytes(body, limit).await else {
        return ApiError::new(
            StatusCode::PAYLOAD_TOO_LARGE,
            "over-cap",
            format!("the request body is over the limit of {limit} bytes"),
        )
        .into_response();
    };
    let changes = !matches!(parts.method, Method::GET | Method::HEAD | Method::OPTIONS);
    let key = match parts.headers.get("idempotency-key").filter(|_| changes) {
        None => None,
        Some(v) => match v.to_str() {
            Ok(k) if !k.is_empty() && k.len() <= 255 => Some(k.to_string()),
            _ => {
                return ApiError::bad("Idempotency-Key must be 1 to 255 visible ASCII characters")
                    .into_response();
            }
        },
    };
    let guard = match key {
        None => None,
        Some(key) => {
            let target = parts
                .uri
                .path_and_query()
                .map_or(parts.uri.path(), |p| p.as_str());
            let hash = idempotency::request_hash(parts.method.as_str(), target, &bytes);
            match app.store.begin(&caller.owner_key(), &key, &hash).await {
                Begin::Replay(a) => return replay(a),
                Begin::Reused => {
                    return ApiError::new(
                        StatusCode::UNPROCESSABLE_ENTITY,
                        "idempotency-key-reused",
                        "this Idempotency-Key was used for a different request",
                    )
                    .into_response();
                }
                Begin::Run(g) => Some(g),
                // Without its marker a router that ended during the call could run it twice.
                Begin::Unmarked(e) => {
                    eprintln!("wasmkernel-server: a call was not recorded before it ran: {e}");
                    return match e.kind() == std::io::ErrorKind::StorageFull
                        || e.raw_os_error() == Some(28)
                    {
                        true => ApiError::new(
                            StatusCode::SERVICE_UNAVAILABLE,
                            "server-full",
                            "no space left on the router to record the call; it did not run",
                        ),
                        false => ApiError::new(
                            StatusCode::INTERNAL_SERVER_ERROR,
                            "internal",
                            "internal error",
                        ),
                    }
                    .into_response();
                }
            }
        }
    };
    parts.extensions.insert(caller);
    parts.extensions.insert(updated);
    let req = Request::from_parts(parts, Body::from(bytes));
    let Some(guard) = guard else {
        return next.run(req).await;
    };
    // The service call cannot be cancelled, so its answer must be stored even when the client
    // goes away: the work runs in its own task, and dropping this future only detaches it.
    let running = app.detached.begin();
    let task = tokio::spawn(async move {
        let _running = running;
        let (head, body) = next.run(req).await.into_parts();
        let body = to_bytes(body, usize::MAX).await.ok()?;
        let answer = Answer {
            status: head.status.as_u16(),
            content_type: head
                .headers
                .get(CONTENT_TYPE)
                .and_then(|v| v.to_str().ok())
                .map(str::to_string),
            body: body.to_vec(),
        };
        guard.finish(&answer).await;
        Some((head, body))
    });
    match task.await {
        Ok(Some((head, body))) => Response::from_parts(head, Body::from(body)),
        _ => ApiError::new(
            StatusCode::INTERNAL_SERVER_ERROR,
            "internal",
            "internal error",
        )
        .into_response(),
    }
}

fn replay(a: Answer) -> Response {
    let mut resp = Response::new(Body::from(a.body));
    *resp.status_mut() = StatusCode::from_u16(a.status).unwrap_or(StatusCode::OK);
    if let Some(ct) = a.content_type.and_then(|c| c.parse().ok()) {
        resp.headers_mut().insert(CONTENT_TYPE, ct);
    }
    resp
}

/// The JSON body of a request, `{}` when it is empty.
fn parse<T: DeserializeOwned>(body: &[u8]) -> Result<T, ApiError> {
    let body = if body.iter().all(u8::is_ascii_whitespace) {
        &b"{}"[..]
    } else {
        body
    };
    serde_json::from_slice(body).map_err(|e| ApiError::bad(format!("bad request body: {e}")))
}

fn unix(t: SystemTime) -> u64 {
    t.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

fn sandbox_json(v: &SandboxView) -> Value {
    let state = match v.state {
        StateView::Running => "running",
        StateView::Suspended => "suspended",
        StateView::Ended => "ended",
        StateView::SavedOnly => "saved",
    };
    json!({
        "name": v.name,
        "template": v.template,
        "cpus": v.cpus,
        "memory_mib": v.memory_mib,
        "disk_mib": v.disk_mib,
        "idle_minutes": v.idle_minutes,
        "keep": v.keep,
        "state": state,
        "created_at": unix(v.created_at),
        "expires_at": v.expires_at.map(unix),
    })
}

fn exit_json(exit: Exit) -> Value {
    match exit {
        Exit::Status(c) => json!({"kind": "status", "code": c}),
        Exit::Signal(s) => json!({"kind": "signal", "code": s}),
        Exit::TimedOut => json!({"kind": "timed_out", "code": null}),
        Exit::Interrupted => json!({"kind": "interrupted", "code": null}),
    }
}

fn run_json(r: &RunResult) -> Value {
    json!({
        "exit": exit_json(r.exit),
        "stdout_b64": b64::encode(&r.stdout),
        "stderr_b64": b64::encode(&r.stderr),
        "truncated": r.truncated,
        "duration_ms": u64::try_from(r.duration.as_millis()).unwrap_or(u64::MAX),
        "blocked": r.blocked.iter().map(|(host, port)| json!({"host": host, "port": port})).collect::<Vec<_>>(),
    })
}

/// The body as text when it is UTF-8, else as base64.
fn answer_json(a: &HttpAnswer) -> Value {
    let headers: Vec<Value> = a.headers.iter().map(|(k, v)| json!([k, v])).collect();
    let mut v = json!({"status": a.status, "headers": headers, "truncated": a.truncated});
    match std::str::from_utf8(&a.body) {
        Ok(text) => v["body"] = json!(text),
        Err(_) => v["body_b64"] = json!(b64::encode(&a.body)),
    }
    v
}

fn account_json(v: &AccountView) -> Value {
    let p = &v.plan;
    json!({
        "id": v.id,
        "plan": {
            "max_cpus": p.max_cpus,
            "max_memory_mib": p.max_memory_mib,
            "max_disk_mib": p.max_disk_mib,
            "max_time_limit_secs": p.max_time_limit_secs,
            "max_idle_secs": p.max_idle_secs,
            "max_age_secs": p.max_age_secs,
            "max_live": p.max_live,
            "max_kept": p.max_kept,
            "max_kept_bytes": p.max_kept_bytes,
            "network": match p.network { Network::Mirrors => "mirrors", Network::Open => "open" },
            "templates": p.templates,
        },
        "use": {
            "live": v.usage.live,
            "kept": v.usage.kept,
            "kept_bytes": v.usage.kept_bytes,
            "cpus": v.usage.cpus,
            "memory_mib": v.usage.memory_mib,
            "disk_mib": v.usage.disk_mib,
        },
    })
}

type Reply = Result<Response, ApiError>;

fn json_reply(status: StatusCode, v: Value) -> Reply {
    Ok((status, Json(v)).into_response())
}

#[derive(Deserialize)]
struct CreateBody {
    name: Option<String>,
    template: Option<String>,
    cpus: Option<u32>,
    memory_mib: Option<u64>,
    disk_mib: Option<u32>,
    idle_minutes: Option<u32>,
    keep: Option<bool>,
}

async fn create(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Extension(updated): Extension<Updated>,
    body: Bytes,
) -> Reply {
    let b: CreateBody = parse(&body)?;
    let req = Requested {
        name: b.name,
        template: b.template,
        cpus: b.cpus,
        memory_mib: b.memory_mib,
        disk_mib: b.disk_mib,
        idle_minutes: b.idle_minutes,
        keep: b.keep.unwrap_or(false),
    };
    let owner_key = caller.owner_key();
    let service = app.service.clone();
    let view = blocking(move || service.create(&caller, req)).await?;
    // The list in force for the environment, and what the gate cut from the caller's.
    let hosts = app
        .service
        .hosts()
        .get(&owner_key)
        .map_or_else(Vec::new, |(_, hosts)| hosts);
    let cut: Vec<Value> = updated
        .cut
        .iter()
        .map(|c| json!({"host": c.host, "reason": c.reason}))
        .collect();
    let mut v = sandbox_json(&view);
    v["hosts"] = json!(hosts);
    v["hosts_cut"] = json!(cut);
    json_reply(StatusCode::CREATED, v)
}

async fn list(State(app): State<App>, Extension(caller): Extension<Caller>) -> Reply {
    let views = blocking(move || app.service.list(&caller)).await?;
    let all: Vec<Value> = views.iter().map(sandbox_json).collect();
    json_reply(StatusCode::OK, json!({"sandboxes": all}))
}

async fn show(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
) -> Reply {
    let view = blocking(move || app.service.show(&caller, &name)).await?;
    json_reply(StatusCode::OK, sandbox_json(&view))
}

async fn delete(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
) -> Reply {
    blocking(move || app.service.delete(&caller, &name)).await?;
    Ok(StatusCode::NO_CONTENT.into_response())
}

#[derive(Deserialize)]
struct RunBody {
    script: String,
    cwd: Option<String>,
    env: Option<BTreeMap<String, String>>,
    stdin_b64: Option<String>,
    timeout_ms: Option<u64>,
    as_user: Option<bool>,
}

async fn run(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
    body: Bytes,
) -> Reply {
    let b: RunBody = parse(&body)?;
    let stdin = match b.stdin_b64 {
        None => Vec::new(),
        Some(text) => b64::decode(&text).ok_or_else(|| ApiError::bad("stdin_b64 is not base64"))?,
    };
    let req = RunRequest {
        script: b.script,
        cwd: b.cwd,
        env: b.env.unwrap_or_default().into_iter().collect(),
        stdin,
        timeout: b.timeout_ms,
        as_user: b.as_user.unwrap_or(false),
    };
    let out = blocking(move || app.service.run(&caller, &name, req)).await?;
    json_reply(StatusCode::OK, run_json(&out))
}

fn file_path(q: &HashMap<String, String>) -> Result<String, ApiError> {
    q.get("path")
        .filter(|p| !p.is_empty())
        .cloned()
        .ok_or_else(|| ApiError::bad("the query needs path=<file in the sandbox>"))
}

async fn write_file(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
    Query(q): Query<HashMap<String, String>>,
    body: Bytes,
) -> Reply {
    let path = file_path(&q)?;
    let n = blocking(move || app.service.write_file(&caller, &name, &path, body.to_vec())).await?;
    json_reply(StatusCode::OK, json!({"bytes": n}))
}

async fn read_file(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
    Query(q): Query<HashMap<String, String>>,
) -> Reply {
    let path = file_path(&q)?;
    let bytes = blocking(move || app.service.read_file(&caller, &name, &path)).await?;
    Ok(([(CONTENT_TYPE, "application/octet-stream")], bytes).into_response())
}

/// Unpacks the raw tar body at `path`; as root with `as_root=true`.
async fn put_archive(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
    Query(q): Query<HashMap<String, String>>,
    body: Bytes,
) -> Reply {
    let path = q.get("path").cloned().unwrap_or_default();
    let as_root = match q.get("as_root").map(String::as_str) {
        None | Some("false") => false,
        Some("true") => true,
        Some(_) => return Err(ApiError::bad("as_root must be true or false")),
    };
    let tar = Vec::from(body);
    let (files, bytes) =
        blocking(move || app.service.put_archive(&caller, &name, &path, tar, as_root)).await?;
    json_reply(StatusCode::OK, json!({"files": files, "bytes": bytes}))
}

/// A tar of `path`, with its count of entries in `X-Entries`.
async fn get_archive(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
    Query(q): Query<HashMap<String, String>>,
) -> Reply {
    let path = q.get("path").cloned().unwrap_or_default();
    let (tar, entries) = blocking(move || app.service.get_archive(&caller, &name, &path)).await?;
    let entries = [("x-entries", entries.to_string())];
    Ok(([(CONTENT_TYPE, "application/x-tar")], entries, tar).into_response())
}

#[derive(Deserialize)]
struct ForkBody {
    new_name: Option<String>,
}

async fn fork(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
    body: Bytes,
) -> Reply {
    let b: ForkBody = parse(&body)?;
    let view = blocking(move || app.service.fork(&caller, &name, b.new_name)).await?;
    json_reply(StatusCode::CREATED, sandbox_json(&view))
}

async fn keep(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
) -> Reply {
    let saved = blocking(move || app.service.keep(&caller, &name)).await?;
    json_reply(StatusCode::OK, json!({"kept": true, "saved_bytes": saved}))
}

#[derive(Deserialize)]
struct HttpBody {
    port: Option<u16>,
    method: Option<String>,
    path: String,
    headers: Option<Vec<(String, String)>>,
    body: Option<String>,
    body_b64: Option<String>,
    timeout_ms: Option<u64>,
}

async fn call_http(
    State(app): State<App>,
    Extension(caller): Extension<Caller>,
    Path(name): Path<String>,
    body: Bytes,
) -> Reply {
    let b: HttpBody = parse(&body)?;
    let body = match (b.body, b.body_b64) {
        (Some(_), Some(_)) => return Err(ApiError::bad("give body or body_b64, not both")),
        (Some(text), None) => text.into_bytes(),
        (None, Some(text)) => {
            b64::decode(&text).ok_or_else(|| ApiError::bad("body_b64 is not base64"))?
        }
        (None, None) => Vec::new(),
    };
    let mut default = HttpCall::default();
    // Unasked, the timeout is cut to the plan's limit; only an asked one over it is refused.
    if let Some(plan) = app.service.config().plans.get(&caller.plan) {
        let limit = Duration::from_secs(plan.max_time_limit_secs);
        default.timeout = default.timeout.min(limit);
    }
    let call = HttpCall {
        port: b.port.unwrap_or(default.port),
        method: b.method.unwrap_or(default.method),
        path: b.path,
        headers: b.headers.unwrap_or_default(),
        body,
        timeout: b.timeout_ms.map_or(default.timeout, Duration::from_millis),
    };
    let answer = blocking(move || app.service.http(&caller, &name, call)).await?;
    json_reply(StatusCode::OK, answer_json(&answer))
}

/// Deletes the environment `id` of the admin caller's account: the token's claim, or in key mode
/// the query's `account`. Key mode's `default` is no token environment.
async fn delete_environment(
    State(app): State<App>,
    Path(environment): Path<String>,
    Query(q): Query<HashMap<String, String>>,
    headers: HeaderMap,
) -> Reply {
    let bearer = auth::bearer(&headers).map(str::to_string);
    let (auth, service) = (app.auth.clone(), app.service.clone());
    let admin = tokio::task::spawn_blocking(move || {
        auth.admin(service.config(), bearer.as_deref(), SystemTime::now())
    })
    .await
    .map_err(|e| ServiceError::Internal(format!("auth failed: {e}")))??;
    let account = match admin {
        Admin::Key => q
            .get("account")
            .cloned()
            .ok_or_else(|| ApiError::bad("the query needs account=<id>"))?,
        Admin::Token { .. } if environment == DEFAULT_ENVIRONMENT => {
            return Err(ServiceError::BadName(format!(
                "environment {DEFAULT_ENVIRONMENT} is reserved for key mode"
            ))
            .into());
        }
        Admin::Token { account } => account,
    };
    let deleted = blocking(move || app.service.delete_environment(&account, &environment)).await?;
    json_reply(StatusCode::OK, json!({"deleted": deleted}))
}

async fn account(State(app): State<App>, Extension(caller): Extension<Caller>) -> Reply {
    let view = blocking(move || app.service.account_view(&caller)).await?;
    json_reply(StatusCode::OK, account_json(&view))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test]
    async fn none_waits_for_every_running_call() {
        let d = Arc::new(Detached::default());
        d.none().await;
        let (a, b) = (d.begin(), d.begin());
        let waiter = {
            let d = d.clone();
            tokio::spawn(async move { d.none().await })
        };
        tokio::time::sleep(std::time::Duration::from_millis(20)).await;
        drop(a);
        tokio::time::sleep(std::time::Duration::from_millis(20)).await;
        assert!(!waiter.is_finished());
        drop(b);
        waiter.await.unwrap();
    }

    #[test]
    fn an_internal_error_shows_no_detail() {
        let e = ApiError::from(ServiceError::Internal("open /Users/x/state: denied".into()));
        assert_eq!(
            (e.status, e.kind),
            (StatusCode::INTERNAL_SERVER_ERROR, "internal")
        );
        assert_eq!(e.message, "internal error");
    }

    #[test]
    fn every_error_has_its_kind_and_status() {
        let s = |t: &str| t.to_string();
        let cases = [
            (ServiceError::BadName(s("x")), 400, "bad-name"),
            (ServiceError::File(s("x")), 400, "file-error"),
            (ServiceError::NotFound(s("x")), 404, "not-found"),
            (ServiceError::NameTaken(s("x")), 409, "name-taken"),
            (ServiceError::Busy(s("x")), 409, "busy"),
            (ServiceError::Quota(s("x")), 429, "quota"),
            (ServiceError::ServerFull(s("x")), 503, "server-full"),
            (ServiceError::NothingListens(s("x")), 502, "nothing-listens"),
            (ServiceError::TimedOut(s("x")), 504, "timeout"),
            (ServiceError::BadResponse(s("x")), 502, "bad-response"),
            (ServiceError::OverLimit(s("x")), 400, "over-cap"),
            (ServiceError::BadArchive(s("x")), 400, "bad-archive"),
            // The machines' own answers, which the service handles, are a 500 if one comes here.
            (ServiceError::Ended(s("x")), 500, "internal"),
            (ServiceError::NewBoot(s("x")), 500, "internal"),
            (ServiceError::NoBase(s("x")), 500, "internal"),
        ];
        for (e, status, kind) in cases {
            let generic = matches!(
                e,
                ServiceError::Ended(_) | ServiceError::NewBoot(_) | ServiceError::NoBase(_)
            );
            let a = ApiError::from(e);
            assert_eq!((a.status.as_u16(), a.kind), (status, kind));
            if generic {
                assert_eq!(a.message, "internal error");
            }
        }
    }

    #[test]
    fn an_answer_body_is_text_when_it_is_utf8_else_base64() {
        let mut a = HttpAnswer {
            status: 200,
            headers: vec![("A".into(), "b".into())],
            body: "h\u{e9}".into(),
            truncated: false,
        };
        let v = answer_json(&a);
        let want =
            json!({"status": 200, "headers": [["A", "b"]], "body": "h\u{e9}", "truncated": false});
        assert_eq!(v, want);
        a.body = vec![0xff, 0];
        a.truncated = true;
        let v = answer_json(&a);
        assert_eq!(
            (&v["body_b64"], &v["truncated"]),
            (&json!("/wA="), &json!(true))
        );
        assert!(v.get("body").is_none(), "{v}");
    }

    #[test]
    fn the_body_limit_carries_a_file_at_the_cap_as_base64() {
        assert!(BODY_LIMIT > MAX_FILE_BYTES.div_ceil(3) * 4);
    }

    #[test]
    fn the_archive_route_has_its_own_body_limit() {
        let archive = usize::try_from(crate::archive::ARCHIVE_TAR_LIMIT).unwrap();
        for (method, path, want) in [
            (Method::PUT, "/v1/sandboxes/a/archive", archive),
            (Method::PUT, "/v1/sandboxes/a.b-c/archive", archive),
            (Method::GET, "/v1/sandboxes/a/archive", BODY_LIMIT),
            (Method::PUT, "/v1/sandboxes/a/files", BODY_LIMIT),
            (Method::PUT, "/v1/sandboxes//archive", BODY_LIMIT),
            (Method::PUT, "/v1/sandboxes/a/b/archive", BODY_LIMIT),
            (Method::PUT, "/v1/sandboxes/a/archive/", BODY_LIMIT),
            (Method::POST, "/v1/sandboxes/a/archive", BODY_LIMIT),
        ] {
            assert_eq!(body_limit(&method, path), want, "{method} {path}");
        }
        // An archive at the caps fits: each entry's header and padding, and the end.
        let entries = u64::from(crate::archive::ARCHIVE_CAP_ENTRIES);
        let most = crate::archive::ARCHIVE_CAP_BYTES + entries * 1024 + 1024;
        assert!(crate::archive::ARCHIVE_TAR_LIMIT > most);
    }

    #[test]
    fn exits_map_to_kinds() {
        assert_eq!(
            exit_json(Exit::Signal(9)),
            json!({"kind": "signal", "code": 9})
        );
        assert_eq!(
            exit_json(Exit::TimedOut),
            json!({"kind": "timed_out", "code": null})
        );
        assert_eq!(
            exit_json(Exit::Interrupted),
            json!({"kind": "interrupted", "code": null})
        );
    }
}
