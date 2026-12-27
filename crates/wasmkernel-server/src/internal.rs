// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The internal API between the router and a `sandboxes` process: each `Machines` method is
//! `POST /internal/v1/<method>`, served here over any `Machines` and called by `RemoteMachines`.
//! Small calls send and answer JSON. `write_file` and `put_archive` send their bytes as the body,
//! with the other arguments as JSON in `X-Wasmkernel-Call`; `read_file` and `get_archive` answer
//! bytes. Each request carries the shared secret and, when it has an owner, the owner's account;
//! each answer carries the process's boot id. A new process answers `new-boot` to every call but
//! four until the router sends `synced`. A worker serves the same calls to its supervisor, for
//! its own account only, with no secret and nothing to sync.

use std::collections::HashMap;
use std::fmt::Debug;
use std::future::Future;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use axum::Router;
use axum::body::Bytes;
use axum::extract::{DefaultBodyLimit, Path, Request, State};
use axum::http::header::CONTENT_TYPE;
use axum::http::{HeaderMap, HeaderValue, StatusCode};
use axum::middleware::{self, Next};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post};
use axum::serve::Listener;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest, Sha256};
use wasmkernel_sandbox::{Exit, StateView};

use crate::archive::ARCHIVE_TAR_LIMIT;
use crate::b64;
use crate::caller;
use crate::config::{self, Network};
use crate::guest_http::{HttpAnswer, HttpCall};
use crate::machines::{Machines, Place, Started};
use crate::names;
use crate::profiles::ProfileKey;
use crate::service::{RunRequest, RunResult, ServiceError};

/// The most bytes of an internal answer: the largest valid `get_archive`, and room for the JSON
/// and the headers. Requests are held to it too.
pub const INTERNAL_ANSWER_LIMIT: u64 = ARCHIVE_TAR_LIMIT + (1 << 20);
pub const SECRET_HEADER: &str = "x-wasmkernel-internal";
pub const ACCOUNT_HEADER: &str = "x-wasmkernel-account";
/// The plan of the entry a call is on, which sizes a new worker's cgroup.
pub const PLAN_HEADER: &str = "x-wasmkernel-plan";
pub const BOOT_HEADER: &str = "x-wasmkernel-boot";
/// A raw-body call's other arguments, as JSON in ASCII.
pub const CALL_HEADER: &str = "x-wasmkernel-call";
/// The entries of a `get_archive` tar.
pub const ENTRIES_HEADER: &str = "x-wasmkernel-entries";
/// The calls a new process runs before the router syncs it.
pub const BEFORE_SYNC: [&str; 4] = ["boot_id", "set_egress", "end", "synced"];
/// The path of each call, before its method.
pub const CALL_PATH: &str = "/internal/v1/";
/// A worker's quiet time, which its supervisor polls; the poll is not a call.
pub const QUIET_PATH: &str = "/internal/v1/_quiet";

/// `Place` on the wire.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PlaceWire {
    pub host: String,
    pub profile: ProfileKey,
    pub owner_key: String,
    pub plan: String,
}

impl From<&Place> for PlaceWire {
    fn from(at: &Place) -> PlaceWire {
        PlaceWire {
            host: at.host.clone(),
            profile: at.profile.clone(),
            owner_key: at.owner_key.clone(),
            plan: at.plan.clone(),
        }
    }
}

impl From<PlaceWire> for Place {
    fn from(at: PlaceWire) -> Place {
        Place {
            host: at.host,
            profile: at.profile,
            owner_key: at.owner_key,
            plan: at.plan,
        }
    }
}

/// The sandbox a call is on, and its entry's kept flag.
#[derive(Debug, Serialize, Deserialize)]
pub struct On {
    pub at: PlaceWire,
    pub name: String,
    #[serde(default)]
    pub kept: bool,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct OnPath {
    #[serde(flatten)]
    pub on: On,
    pub path: String,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct ForkCall {
    #[serde(flatten)]
    pub on: On,
    pub child: String,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct RunCall {
    #[serde(flatten)]
    pub on: On,
    pub req: RunRequestWire,
    pub limit: Duration,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct HttpCallWire {
    #[serde(flatten)]
    pub on: On,
    pub port: u16,
    pub method: String,
    pub path: String,
    pub headers: Vec<(String, String)>,
    pub body_b64: String,
    pub timeout: Duration,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct PutArchiveCall {
    #[serde(flatten)]
    pub on: On,
    pub path: String,
    pub as_root: bool,
    pub limit: Duration,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct GetArchiveCall {
    #[serde(flatten)]
    pub on: On,
    pub path: String,
    pub limit: Duration,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct StatesCall {
    pub at: PlaceWire,
    pub names: Vec<String>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct SetEgressCall {
    pub owner_key: String,
    pub network: Network,
    pub hosts: Vec<String>,
}

/// The host a `boot_id` call is for, as the router names it.
#[derive(Debug, Serialize, Deserialize)]
pub struct HostCall {
    pub host: String,
}

/// The process a `synced` call is for: the boot id the router's sync began with.
#[derive(Debug, Serialize, Deserialize)]
pub struct SyncedCall {
    pub host: String,
    pub boot_id: String,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct RunRequestWire {
    pub script: String,
    pub cwd: Option<String>,
    pub env: Vec<(String, String)>,
    pub stdin_b64: String,
    pub timeout: Option<u64>,
    pub as_user: bool,
}

impl From<&RunRequest> for RunRequestWire {
    fn from(r: &RunRequest) -> RunRequestWire {
        RunRequestWire {
            script: r.script.clone(),
            cwd: r.cwd.clone(),
            env: r.env.clone(),
            stdin_b64: b64::encode(&r.stdin),
            timeout: r.timeout,
            as_user: r.as_user,
        }
    }
}

impl RunRequestWire {
    fn decode(self) -> Result<RunRequest, ServiceError> {
        Ok(RunRequest {
            script: self.script,
            cwd: self.cwd,
            env: self.env,
            stdin: unb64(&self.stdin_b64, "stdin_b64")?,
            timeout: self.timeout,
            as_user: self.as_user,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "code", rename_all = "kebab-case")]
pub enum ExitWire {
    Status(u8),
    Signal(u8),
    TimedOut,
    Interrupted,
}

impl From<Exit> for ExitWire {
    fn from(e: Exit) -> ExitWire {
        match e {
            Exit::Status(c) => ExitWire::Status(c),
            Exit::Signal(s) => ExitWire::Signal(s),
            Exit::TimedOut => ExitWire::TimedOut,
            Exit::Interrupted => ExitWire::Interrupted,
        }
    }
}

impl From<ExitWire> for Exit {
    fn from(e: ExitWire) -> Exit {
        match e {
            ExitWire::Status(c) => Exit::Status(c),
            ExitWire::Signal(s) => Exit::Signal(s),
            ExitWire::TimedOut => Exit::TimedOut,
            ExitWire::Interrupted => Exit::Interrupted,
        }
    }
}

#[derive(Debug, Serialize, Deserialize)]
pub struct RunResultWire {
    pub exit: ExitWire,
    pub stdout_b64: String,
    pub stderr_b64: String,
    pub truncated: bool,
    pub duration: Duration,
    pub blocked: Vec<(String, u16)>,
}

impl From<&RunResult> for RunResultWire {
    fn from(r: &RunResult) -> RunResultWire {
        RunResultWire {
            exit: r.exit.into(),
            stdout_b64: b64::encode(&r.stdout),
            stderr_b64: b64::encode(&r.stderr),
            truncated: r.truncated,
            duration: r.duration,
            blocked: r.blocked.clone(),
        }
    }
}

impl RunResultWire {
    pub fn decode(self) -> Result<RunResult, ServiceError> {
        Ok(RunResult {
            exit: self.exit.into(),
            stdout: unb64(&self.stdout_b64, "stdout_b64")?,
            stderr: unb64(&self.stderr_b64, "stderr_b64")?,
            truncated: self.truncated,
            duration: self.duration,
            blocked: self.blocked,
        })
    }
}

impl HttpCallWire {
    pub fn new(on: On, call: &HttpCall) -> HttpCallWire {
        HttpCallWire {
            on,
            port: call.port,
            method: call.method.clone(),
            path: call.path.clone(),
            headers: call.headers.clone(),
            body_b64: b64::encode(&call.body),
            timeout: call.timeout,
        }
    }

    fn decode(self) -> Result<(On, HttpCall), ServiceError> {
        let body = unb64(&self.body_b64, "body_b64")?;
        let call = HttpCall {
            port: self.port,
            method: self.method,
            path: self.path,
            headers: self.headers,
            body,
            timeout: self.timeout,
        };
        Ok((self.on, call))
    }
}

#[derive(Debug, Serialize, Deserialize)]
pub struct HttpAnswerWire {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub body_b64: String,
    pub truncated: bool,
}

impl From<&HttpAnswer> for HttpAnswerWire {
    fn from(a: &HttpAnswer) -> HttpAnswerWire {
        HttpAnswerWire {
            status: a.status,
            headers: a.headers.clone(),
            body_b64: b64::encode(&a.body),
            truncated: a.truncated,
        }
    }
}

impl HttpAnswerWire {
    pub fn decode(self) -> Result<HttpAnswer, ServiceError> {
        Ok(HttpAnswer {
            status: self.status,
            headers: self.headers,
            body: unb64(&self.body_b64, "body_b64")?,
            truncated: self.truncated,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum StateWire {
    Running,
    Suspended,
    Ended,
    SavedOnly,
}

impl From<StateView> for StateWire {
    fn from(s: StateView) -> StateWire {
        match s {
            StateView::Running => StateWire::Running,
            StateView::Suspended => StateWire::Suspended,
            StateView::Ended => StateWire::Ended,
            StateView::SavedOnly => StateWire::SavedOnly,
        }
    }
}

impl From<StateWire> for StateView {
    fn from(s: StateWire) -> StateView {
        match s {
            StateWire::Running => StateView::Running,
            StateWire::Suspended => StateView::Suspended,
            StateWire::Ended => StateView::Ended,
            StateWire::SavedOnly => StateView::SavedOnly,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum StartedWire {
    Fresh,
    Leftover,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct StartAnswer {
    pub started: StartedWire,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct BootAnswer {
    pub boot_id: String,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct QuietAnswer {
    pub quiet_ms: u64,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct BytesAnswer {
    pub bytes: u64,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct UnpackAnswer {
    pub files: u32,
    pub bytes: u64,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct StatesAnswer {
    pub states: Vec<StateWire>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Empty {}

#[derive(Debug, Deserialize)]
pub struct ErrorAnswer {
    pub error: ErrorBody,
}

#[derive(Debug, Deserialize)]
pub struct ErrorBody {
    pub kind: String,
    pub message: String,
}

fn unb64(text: &str, field: &str) -> Result<Vec<u8>, ServiceError> {
    b64::decode(text).ok_or_else(|| ServiceError::Internal(format!("{field} is not base64")))
}

/// JSON with DEL and every character past ASCII escaped, so it fits a header value.
pub fn ascii_json(value: &impl Serialize) -> String {
    let text = serde_json::to_string(value).unwrap_or_default();
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        if c.is_ascii() && c != '\u{7f}' {
            out.push(c);
            continue;
        }
        let mut units = [0u16; 2];
        for unit in c.encode_utf16(&mut units) {
            out.push_str(&format!("\\u{unit:04x}"));
        }
    }
    out
}

/// The status, kind and message an error crosses the wire as. A settings error is made on the
/// router side only, so one here is `internal`.
pub fn error_kind(e: &ServiceError) -> (StatusCode, &'static str, String) {
    use ServiceError as E;
    let (status, kind) = match e {
        E::BadName(_) => (StatusCode::BAD_REQUEST, "bad-name"),
        E::NotFound(_) => (StatusCode::NOT_FOUND, "not-found"),
        E::NameTaken(_) => (StatusCode::CONFLICT, "name-taken"),
        E::Busy(_) => (StatusCode::CONFLICT, "busy"),
        E::Quota(_) => (StatusCode::TOO_MANY_REQUESTS, "quota"),
        E::ServerFull(_) => (StatusCode::SERVICE_UNAVAILABLE, "server-full"),
        E::File(_) => (StatusCode::BAD_REQUEST, "file-error"),
        E::NothingListens(_) => (StatusCode::BAD_GATEWAY, "nothing-listens"),
        E::TimedOut(_) => (StatusCode::GATEWAY_TIMEOUT, "timeout"),
        E::BadResponse(_) => (StatusCode::BAD_GATEWAY, "bad-response"),
        E::OverLimit(_) => (StatusCode::BAD_REQUEST, "over-limit"),
        E::BadArchive(_) => (StatusCode::BAD_REQUEST, "bad-archive"),
        E::Internal(_) => (StatusCode::INTERNAL_SERVER_ERROR, "internal"),
        E::Ended(_) => (StatusCode::GONE, "ended"),
        E::NewBoot(_) => (StatusCode::SERVICE_UNAVAILABLE, "new-boot"),
        E::NoBase(_) => (StatusCode::SERVICE_UNAVAILABLE, "no-base"),
        E::OverCap(s) | E::OutOfRange(s) | E::UnknownTemplate(s) => {
            let detail = format!("a settings error reached the sandbox host: {s}");
            return (StatusCode::INTERNAL_SERVER_ERROR, "internal", detail);
        }
    };
    let message = match e {
        E::BadName(t)
        | E::NotFound(t)
        | E::NameTaken(t)
        | E::Busy(t)
        | E::Quota(t)
        | E::ServerFull(t)
        | E::File(t)
        | E::NothingListens(t)
        | E::TimedOut(t)
        | E::BadResponse(t)
        | E::OverLimit(t)
        | E::BadArchive(t)
        | E::Internal(t)
        | E::Ended(t)
        | E::NewBoot(t)
        | E::NoBase(t) => t.clone(),
        E::OverCap(_) | E::OutOfRange(_) | E::UnknownTemplate(_) => String::new(),
    };
    (status, kind, message)
}

/// The error an answer of `host` with `kind` and `message` stands for.
pub fn error_of(host: &str, kind: &str, message: String) -> ServiceError {
    use ServiceError as E;
    match kind {
        "bad-name" => E::BadName(message),
        "not-found" => E::NotFound(message),
        "name-taken" => E::NameTaken(message),
        "busy" => E::Busy(message),
        "quota" => E::Quota(message),
        "server-full" => E::ServerFull(message),
        "file-error" => E::File(message),
        "nothing-listens" => E::NothingListens(message),
        "timeout" => E::TimedOut(message),
        "bad-response" => E::BadResponse(message),
        "over-limit" => E::OverLimit(message),
        "bad-archive" => E::BadArchive(message),
        "ended" => E::Ended(message),
        "new-boot" => E::NewBoot(host.to_string()),
        "no-base" => E::NoBase(message),
        "internal" => E::Internal(format!("the sandbox host {host}: {message}")),
        other => E::Internal(format!(
            "the sandbox host {host} answered {other}: {message}"
        )),
    }
}

pub fn error_answer(status: StatusCode, kind: &str, message: &str) -> Response {
    let body = json!({"error": {"kind": kind, "message": message}});
    (status, axum::Json(body)).into_response()
}

pub fn service_error(e: &ServiceError) -> Response {
    let (status, kind, message) = error_kind(e);
    error_answer(status, kind, &message)
}

/// Whether `headers` carry the secret whose SHA-256 is `digest`.
pub fn has_secret(headers: &HeaderMap, digest: &[u8; 32]) -> bool {
    let given = headers.get(SECRET_HEADER).map(HeaderValue::as_bytes);
    given.is_some_and(|given| {
        let hash: [u8; 32] = Sha256::digest(given).into();
        !given.is_empty() && config::ct_eq(&hash, digest)
    })
}

pub fn forbidden(message: &str) -> Response {
    error_answer(StatusCode::FORBIDDEN, "forbidden", message)
}

/// The refusal of a call on `path` that a process not yet synced does not run: before anything
/// reads its body.
pub fn refused_before_sync(path: &str) -> Option<Response> {
    let method = path.strip_prefix(CALL_PATH)?;
    if BEFORE_SYNC.contains(&method) {
        return None;
    }
    let refused = ServiceError::NewBoot(
        "this process started after the router's last sync; it ran nothing".into(),
    );
    Some(service_error(&refused))
}

/// The answer to a `synced` call for another process than `boot`.
pub fn not_this_boot(boot: &str, call: &SyncedCall) -> Option<ServiceError> {
    (call.boot_id != boot).then(|| {
        ServiceError::NewBoot(format!(
            "this process has the boot id {boot}, not {}; it was not synced",
            call.boot_id
        ))
    })
}

/// What a call answers on success.
enum Answer {
    Json(Vec<u8>),
    Bytes(Vec<u8>, Option<u32>),
}

fn to_json(value: &impl Serialize) -> Result<Answer, ServiceError> {
    serde_json::to_vec(value)
        .map(Answer::Json)
        .map_err(|e| ServiceError::Internal(format!("an answer did not serialize: {e}")))
}

pub(crate) fn parse<T: DeserializeOwned>(bytes: &[u8], what: &str) -> Result<T, ServiceError> {
    serde_json::from_slice(bytes)
        .map_err(|e| ServiceError::Internal(format!("bad {what} of an internal call: {e}")))
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Who may call an internal API.
enum Callers {
    /// Holders of the secret, by its SHA-256.
    Secret([u8; 32]),
    /// A worker's supervisor, for the worker's account; only the supervisor's uid reaches its
    /// socket.
    Account(String),
}

/// The internal API of one process over its machines.
pub struct InternalApi {
    machines: Arc<dyn Machines>,
    callers: Callers,
    boot: String,
    synced: AtomicBool,
    /// The sandboxes known as kept: named in a call with `kept`, or saved.
    kept: Mutex<HashMap<(String, String), Place>>,
    /// Calls being run now.
    running: AtomicUsize,
    /// When a call last ended, or something was last noted busy.
    busy_at: Mutex<Instant>,
}

impl InternalApi {
    /// The API of a new process: it refuses calls until the router syncs it.
    pub fn new(machines: Arc<dyn Machines>, secret: &str) -> Arc<InternalApi> {
        let digest = Sha256::digest(secret.as_bytes()).into();
        InternalApi::with(machines, Callers::Secret(digest), false)
    }

    /// The API of the worker of `account`: its supervisor answers the sync calls.
    pub fn worker(machines: Arc<dyn Machines>, account: &str) -> Arc<InternalApi> {
        InternalApi::with(machines, Callers::Account(account.to_string()), true)
    }

    fn with(machines: Arc<dyn Machines>, callers: Callers, synced: bool) -> Arc<InternalApi> {
        let host = machines.new_host();
        let boot = machines
            .boot_id(&host)
            .unwrap_or_else(|_| names::random_hex(8));
        Arc::new(InternalApi {
            machines,
            callers,
            boot,
            synced: AtomicBool::new(synced),
            kept: Mutex::new(HashMap::new()),
            running: AtomicUsize::new(0),
            busy_at: Mutex::new(Instant::now()),
        })
    }

    /// Restarts the quiet time, as a live sandbox does.
    pub fn note_busy(&self) {
        *lock(&self.busy_at) = Instant::now();
    }

    /// How long no call has run and nothing was noted busy.
    pub fn quiet_for(&self) -> Duration {
        match self.running.load(Ordering::SeqCst) {
            0 => lock(&self.busy_at).elapsed(),
            _ => Duration::ZERO,
        }
    }

    pub fn router(self: &Arc<Self>) -> Router {
        let mut routes = Router::new().route("/internal/v1/{method}", post(call));
        if matches!(self.callers, Callers::Account(_)) {
            routes = routes.route(QUIET_PATH, get(quiet));
        }
        routes
            .fallback(|| async {
                error_answer(StatusCode::NOT_FOUND, "internal", "no such internal route")
            })
            .layer(middleware::from_fn_with_state(self.clone(), guard))
            .layer(DefaultBodyLimit::max(INTERNAL_ANSWER_LIMIT as usize))
            .with_state(self.clone())
    }

    /// For the end of the process: saves each running sandbox known as kept, then stops every
    /// machine.
    pub fn shutdown(&self) {
        let kept: Vec<(Place, String)> = lock(&self.kept)
            .iter()
            .map(|((_, name), at)| (at.clone(), name.clone()))
            .collect();
        self.machines.save_running_kept(&kept);
        self.machines.shutdown();
    }

    fn note_kept(&self, on: &On, saved: bool) {
        if on.kept || saved {
            let key = (on.at.owner_key.clone(), on.name.clone());
            lock(&self.kept).insert(key, on.at.clone().into());
        }
    }

    /// Runs one call; it blocks.
    fn dispatch(
        &self,
        method: &str,
        headers: &HeaderMap,
        body: &[u8],
    ) -> Result<Answer, ServiceError> {
        let m = &self.machines;
        let account = |owner_key: &str| check_account(headers, owner_key);
        match method {
            "boot_id" => to_json(&BootAnswer {
                boot_id: self.boot.clone(),
            }),
            "synced" => {
                let c: SyncedCall = parse(body, "body")?;
                if let Some(e) = not_this_boot(&self.boot, &c) {
                    return Err(e);
                }
                m.synced(&c.host, &c.boot_id)?;
                self.synced.store(true, Ordering::SeqCst);
                to_json(&Empty {})
            }
            "set_egress" => {
                let c: SetEgressCall = parse(body, "body")?;
                account(&c.owner_key)?;
                let host = m.new_host();
                m.set_egress(&host, &c.owner_key, c.network, &c.hosts)?;
                to_json(&Empty {})
            }
            "start" => {
                let c: On = parse(body, "body")?;
                account(&c.at.owner_key)?;
                let started = match m.start(&c.at.into(), &c.name)? {
                    Started::Fresh => StartedWire::Fresh,
                    Started::Leftover => StartedWire::Leftover,
                };
                to_json(&StartAnswer { started })
            }
            "run" => {
                let c: RunCall = parse(body, "body")?;
                account(&c.on.at.owner_key)?;
                self.note_kept(&c.on, false);
                let at = c.on.at.into();
                let out = m.run(&at, &c.on.name, c.on.kept, c.req.decode()?, c.limit)?;
                to_json(&RunResultWire::from(&out))
            }
            "write_file" => {
                let c: OnPath = parse(call_header(headers)?, CALL_HEADER)?;
                account(&c.on.at.owner_key)?;
                self.note_kept(&c.on, false);
                let at = c.on.at.into();
                m.write_file(&at, &c.on.name, c.on.kept, &c.path, body)?;
                to_json(&Empty {})
            }
            "read_file" => {
                let c: OnPath = parse(body, "body")?;
                account(&c.on.at.owner_key)?;
                self.note_kept(&c.on, false);
                let at = c.on.at.into();
                let bytes = m.read_file(&at, &c.on.name, c.on.kept, &c.path)?;
                Ok(Answer::Bytes(bytes, None))
            }
            "fork" => {
                let c: ForkCall = parse(body, "body")?;
                account(&c.on.at.owner_key)?;
                self.note_kept(&c.on, false);
                let at = c.on.at.into();
                m.fork(&at, &c.on.name, c.on.kept, &c.child)?;
                to_json(&Empty {})
            }
            "save" => {
                let c: On = parse(body, "body")?;
                account(&c.at.owner_key)?;
                let at: Place = c.at.clone().into();
                let bytes = m.save(&at, &c.name, c.kept)?;
                self.note_kept(&c, true);
                to_json(&BytesAnswer { bytes })
            }
            "http" => {
                let c: HttpCallWire = parse(body, "body")?;
                account(&c.on.at.owner_key)?;
                let (on, call) = c.decode()?;
                self.note_kept(&on, false);
                let answer = m.http(&on.at.into(), &on.name, on.kept, call)?;
                to_json(&HttpAnswerWire::from(&answer))
            }
            "put_archive" => {
                let c: PutArchiveCall = parse(call_header(headers)?, CALL_HEADER)?;
                account(&c.on.at.owner_key)?;
                self.note_kept(&c.on, false);
                let at = c.on.at.into();
                let (files, bytes) = m.put_archive(
                    &at, &c.on.name, c.on.kept, &c.path, body, c.as_root, c.limit,
                )?;
                to_json(&UnpackAnswer { files, bytes })
            }
            "get_archive" => {
                let c: GetArchiveCall = parse(body, "body")?;
                account(&c.on.at.owner_key)?;
                self.note_kept(&c.on, false);
                let at = c.on.at.into();
                let (tar, entries) = m.get_archive(&at, &c.on.name, c.on.kept, &c.path, c.limit)?;
                Ok(Answer::Bytes(tar, Some(entries)))
            }
            "end" => {
                let c: On = parse(body, "body")?;
                account(&c.at.owner_key)?;
                m.end(&c.at.clone().into(), &c.name)?;
                lock(&self.kept).remove(&(c.at.owner_key, c.name));
                to_json(&Empty {})
            }
            "states" => {
                let c: StatesCall = parse(body, "body")?;
                account(&c.at.owner_key)?;
                let states = m.states(&c.at.into(), &c.names);
                to_json(&StatesAnswer {
                    states: states.into_iter().map(StateWire::from).collect(),
                })
            }
            "kept_bytes" => {
                let c: On = parse(body, "body")?;
                account(&c.at.owner_key)?;
                let bytes = m.kept_bytes(&c.at.into(), &c.name)?;
                to_json(&BytesAnswer { bytes })
            }
            other => Err(ServiceError::Internal(format!("no internal call {other}"))),
        }
    }
}

fn call_header(headers: &HeaderMap) -> Result<&[u8], ServiceError> {
    headers
        .get(CALL_HEADER)
        .map(HeaderValue::as_bytes)
        .ok_or_else(|| ServiceError::Internal(format!("the call has no {CALL_HEADER}")))
}

/// The account header names the account of the call's owner, so a router that sends calls by it
/// sends each where its owner's sandboxes are.
pub fn check_account(headers: &HeaderMap, owner_key: &str) -> Result<(), ServiceError> {
    let (account, _) = caller::split_owner_key(owner_key);
    match headers.get(ACCOUNT_HEADER).map(HeaderValue::as_bytes) {
        Some(given) if given == account.as_bytes() => Ok(()),
        _ => Err(ServiceError::Internal(format!(
            "the call's {ACCOUNT_HEADER} is not the account of its owner {owner_key}"
        ))),
    }
}

/// The caller check and the sync gate before anything reads the body, and the boot id on every
/// answer.
async fn guard(State(api): State<Arc<InternalApi>>, req: Request, next: Next) -> Response {
    let refused = match &api.callers {
        Callers::Secret(digest) if !has_secret(req.headers(), digest) => {
            Some(forbidden("missing or wrong X-Wasmkernel-Internal"))
        }
        Callers::Account(account)
            if req.headers().get(ACCOUNT_HEADER).map(HeaderValue::as_bytes)
                != Some(account.as_bytes()) =>
        {
            Some(forbidden("this worker serves another account"))
        }
        _ if !api.synced.load(Ordering::SeqCst) => refused_before_sync(req.uri().path()),
        _ => None,
    };
    let mut resp = match refused {
        Some(refused) => refused,
        None => next.run(req).await,
    };
    if let Ok(boot) = HeaderValue::from_str(&api.boot) {
        resp.headers_mut().insert(BOOT_HEADER, boot);
    }
    resp
}

/// A call's place in `InternalApi::running`, until it drops.
struct Running(Arc<InternalApi>);

impl Drop for Running {
    fn drop(&mut self) {
        self.0.note_busy();
        self.0.running.fetch_sub(1, Ordering::SeqCst);
    }
}

async fn quiet(State(api): State<Arc<InternalApi>>) -> Response {
    let quiet_ms = u64::try_from(api.quiet_for().as_millis()).unwrap_or(u64::MAX);
    axum::Json(QuietAnswer { quiet_ms }).into_response()
}

async fn call(
    State(api): State<Arc<InternalApi>>,
    Path(method): Path<String>,
    headers: HeaderMap,
    body: Bytes,
) -> Response {
    api.running.fetch_add(1, Ordering::SeqCst);
    let running = Running(api.clone());
    let ran = tokio::task::spawn_blocking(move || {
        let _running = running;
        api.dispatch(&method, &headers, &body)
    })
    .await;
    let done = ran.unwrap_or_else(|e| Err(ServiceError::Internal(format!("the call failed: {e}"))));
    match done {
        Ok(Answer::Json(bytes)) => ([(CONTENT_TYPE, "application/json")], bytes).into_response(),
        Ok(Answer::Bytes(bytes, entries)) => {
            let mut resp = ([(CONTENT_TYPE, "application/octet-stream")], bytes).into_response();
            if let Some(entries) = entries {
                resp.headers_mut()
                    .insert(ENTRIES_HEADER, HeaderValue::from(entries));
            }
            resp
        }
        Err(e) => {
            if let ServiceError::Internal(detail) = &e {
                eprintln!("wasmkernel-server: internal error: {detail}");
            }
            service_error(&e)
        }
    }
}

/// Serves the internal API on `listener` until `stop` completes; the open calls end first.
pub async fn serve<L>(
    listener: L,
    api: Arc<InternalApi>,
    stop: impl Future<Output = ()> + Send + 'static,
) -> std::io::Result<()>
where
    L: Listener,
    L::Addr: Debug,
{
    axum::serve(listener, api.router())
        .with_graceful_shutdown(stop)
        .await
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_error_crosses_as_its_own_kind_and_back() {
        let s = |t: &str| t.to_string();
        let cases = [
            ServiceError::BadName(s("a")),
            ServiceError::NotFound(s("b")),
            ServiceError::NameTaken(s("c")),
            ServiceError::Busy(s("d")),
            ServiceError::Quota(s("e")),
            ServiceError::ServerFull(s("f")),
            ServiceError::File(s("g")),
            ServiceError::NothingListens(s("h")),
            ServiceError::TimedOut(s("i")),
            ServiceError::BadResponse(s("j")),
            ServiceError::OverLimit(s("k")),
            ServiceError::BadArchive(s("l")),
            ServiceError::Ended(s("m")),
            ServiceError::NoBase(s("template minimal\n")),
        ];
        for e in cases {
            let (_, kind, message) = error_kind(&e);
            assert_eq!(error_of("h0", kind, message), e, "{kind}");
        }
        // The internal detail is kept for the router's log; `Display` shows none of it.
        let (status, kind, message) = error_kind(&ServiceError::Internal(s("/x/y gone")));
        assert_eq!((status.as_u16(), kind), (500, "internal"));
        let back = error_of("h0", kind, message);
        assert_eq!(
            back,
            ServiceError::Internal(s("the sandbox host h0: /x/y gone"))
        );
        assert_eq!(back.to_string(), "internal error");
        // A new process's refusal names the host the router called.
        let (status, kind, message) = error_kind(&ServiceError::NewBoot(s("not synced")));
        assert_eq!((status.as_u16(), kind), (503, "new-boot"));
        assert_eq!(
            error_of("h0", kind, message),
            ServiceError::NewBoot(s("h0"))
        );
        let e = error_of("h0", "teapot", s("x"));
        assert!(matches!(e, ServiceError::Internal(_)), "{e:?}");
    }

    #[test]
    fn a_settings_error_crosses_as_internal() {
        let e = ServiceError::OverCap(crate::settings::SettingsError::OverCap {
            setting: "cpus",
            asked: 8,
            cap: 4,
        });
        let (status, kind, message) = error_kind(&e);
        assert_eq!((status.as_u16(), kind), (500, "internal"));
        assert!(message.contains("cpus 8"), "{message}");
    }

    #[test]
    fn call_json_in_a_header_is_ascii() {
        let text = ascii_json(&json!({"path": "/root/é😀\n\u{7f}"}));
        assert!(text.is_ascii(), "{text}");
        let back: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(back["path"], "/root/é😀\n\u{7f}");
        assert!(HeaderValue::from_str(&text).is_ok());
    }

    #[test]
    fn wire_forms_round_trip() {
        let run = RunResult {
            exit: Exit::Signal(9),
            stdout: vec![0xff, 0],
            stderr: b"e".to_vec(),
            truncated: true,
            duration: Duration::from_micros(1500),
            blocked: vec![("a.example".into(), 443)],
        };
        let wire = serde_json::to_vec(&RunResultWire::from(&run)).unwrap();
        let back: RunResultWire = serde_json::from_slice(&wire).unwrap();
        assert_eq!(back.decode().unwrap(), run);
        for exit in [
            ExitWire::TimedOut,
            ExitWire::Interrupted,
            ExitWire::Status(3),
        ] {
            let text = serde_json::to_string(&exit).unwrap();
            assert_eq!(serde_json::from_str::<ExitWire>(&text).unwrap(), exit);
        }
        let saved = serde_json::to_string(&StateWire::from(StateView::SavedOnly)).unwrap();
        assert_eq!(saved, "\"saved-only\"");
    }
}
