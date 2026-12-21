// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The Golem tool `compute`: Golem agents create wasmkernel sandboxes and run commands in them
//! through wasmkernel-server's HTTP API. `api` builds each call and reads its answer; this file
//! holds the tool's commands, the HTTP client and the durability.

// `tool_definition` emits functions with one argument per command parameter.
#![allow(clippy::too_many_arguments)]

mod api;

use std::collections::BTreeMap;
use std::fmt::Debug;
use std::future::Future;
use std::pin::pin;
use std::task::Poll;

use golem_rust::bindings::golem::secrets::reveal;
use golem_rust::durability::{Durability, DurableFunctionType};
use golem_rust::http::{self as client, HeaderValue, Request, Uri, header};
use golem_rust::secrets::GuestSecretHandle;
use golem_rust::wasip3::clocks::monotonic_clock;
use golem_rust::wasip3::http::types;
use golem_rust::{
    FromSchema, FromWire, IntoSchema, IntoWire, ToolError, WireSchema, tool_definition,
    tool_implementation,
};
use serde::Deserialize;

/// A sandbox and its settings, as the server keeps them.
#[derive(
    Debug, Clone, PartialEq, Eq, Deserialize, IntoSchema, FromSchema, FromWire, IntoWire, WireSchema,
)]
pub struct SandboxView {
    #[schema(doc = "The sandbox's name, unique in the account.")]
    pub name: String,
    #[schema(doc = "The template it was made from.")]
    pub template: String,
    #[schema(doc = "CPUs.")]
    pub cpus: u32,
    #[schema(doc = "Memory in MiB.")]
    pub memory_mib: u64,
    #[schema(doc = "Disk in MiB.")]
    pub disk_mib: u32,
    #[schema(doc = "Minutes without a call before a temporary sandbox is deleted.")]
    pub idle_minutes: u32,
    #[schema(doc = "Whether it is kept: it stays until delete, also across server restarts.")]
    pub keep: bool,
    #[schema(doc = "running, suspended, ended or saved.")]
    pub state: String,
    #[schema(doc = "When it was made, in Unix seconds.")]
    pub created_at: u64,
    #[schema(
        doc = "When a temporary sandbox is deleted at the latest, in Unix seconds; none when kept."
    )]
    pub expires_at: Option<u64>,
}

/// A connection the sandbox's network refused.
#[derive(
    Debug, Clone, PartialEq, Eq, Deserialize, IntoSchema, FromSchema, FromWire, IntoWire, WireSchema,
)]
pub struct BlockedHost {
    #[schema(doc = "The host name or address the command tried to reach.")]
    pub host: String,
    #[schema(doc = "The port.")]
    pub port: u16,
}

/// The end of one `run`.
#[derive(Debug, Clone, PartialEq, Eq, IntoSchema, FromSchema, FromWire, IntoWire, WireSchema)]
pub struct RunOutput {
    #[schema(doc = "status, signal, timed_out or interrupted.")]
    pub exit_kind: String,
    #[schema(doc = "The exit status or the signal number; none when timed out or interrupted.")]
    pub exit_code: Option<i32>,
    #[schema(doc = "stdout as UTF-8 text; bytes that are not UTF-8 become U+FFFD.")]
    pub stdout: String,
    #[schema(doc = "stderr as UTF-8 text; bytes that are not UTF-8 become U+FFFD.")]
    pub stderr: String,
    #[schema(doc = "Whether stdout was not valid UTF-8.")]
    pub stdout_binary: bool,
    #[schema(doc = "Whether stderr was not valid UTF-8.")]
    pub stderr_binary: bool,
    #[schema(doc = "Whether the output was cut at the server's limit.")]
    pub truncated: bool,
    #[schema(doc = "How long the command ran, in ms.")]
    pub duration_ms: u64,
    #[schema(doc = "The connections the sandbox's network refused during the run.")]
    pub blocked: Vec<BlockedHost>,
}

/// A file read from a sandbox.
#[derive(Debug, Clone, PartialEq, Eq, IntoSchema, FromSchema, FromWire, IntoWire, WireSchema)]
pub struct FileContent {
    #[schema(doc = "The file's bytes: text, or base64 when base64 is true.")]
    pub content: String,
    #[schema(doc = "Whether content is base64: asked with --base64, or the bytes are not UTF-8.")]
    pub base64: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, ToolError)]
pub enum ComputeError {
    /// A setting is over the plan's cap; the message names the cap.
    #[tool_error(kind = "usage-error", exit_code = 2)]
    OverCap(String),
    /// A value is out of its allowed range, or the request is malformed.
    #[tool_error(kind = "usage-error", exit_code = 2)]
    OutOfRange(String),
    /// No such template, or the plan does not allow it.
    #[tool_error(kind = "usage-error", exit_code = 2)]
    UnknownTemplate(String),
    /// A sandbox or environment variable name breaks the naming rule.
    #[tool_error(kind = "usage-error", exit_code = 2)]
    BadName(String),
    /// A file in the sandbox is missing or over the file-size cap.
    #[tool_error(kind = "usage-error", exit_code = 2)]
    FileError(String),
    /// The key is missing, unknown or cannot be revealed.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    Unauthorized(String),
    /// No such sandbox in the account.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    NotFound(String),
    /// A sandbox with that name exists.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    NameTaken(String),
    /// The sandbox is busy with another call.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    Busy(String),
    /// The account is at its plan's limit of live or kept sandboxes.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    Quota(String),
    /// The server has no room for the sandbox now.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    ServerFull(String),
    /// The idempotency key was used for a different request.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    IdempotencyKeyReused(String),
    /// The server failed, or answered in a way the tool does not know.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    Server(String),
    /// The server could not be reached.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    Transport(String),
    /// No answer within the call's deadline.
    #[tool_error(kind = "runtime-error", exit_code = 1)]
    Timeout(String),
}

impl From<&ComputeError> for ComputeError {
    fn from(value: &ComputeError) -> Self {
        value.clone()
    }
}

/// Linux sandboxes for agents, from a wasmkernel-server: create a sandbox (a small Linux machine
/// with its own disk), run shell scripts in it, move files in and out, fork it, keep it and
/// delete it. Sandboxes belong to the account of the key, so the agents of one account share
/// them by name. Every call needs the account's key as the secret `api_key`.
#[tool_definition(version = "0.1.0")]
pub trait Compute {
    /// Creates a sandbox and starts it. Without `--name` the server picks a unique name
    /// (`sb-` and 8 hex digits); a name that exists is an error. A setting left out takes its
    /// default, lowered to the plan's cap when the cap is smaller; one given over the plan's cap
    /// is an error that names the cap. A temporary sandbox is deleted after `--idle-minutes`
    /// without a call; `--keep` makes one that stays until `delete`.
    #[command(annotations(
        read_only = false,
        destructive = false,
        idempotent = false,
        open_world = true
    ))]
    #[arg(
        api_key = "global",
        required = true,
        doc = "The account's key for wasmkernel-server."
    )]
    #[arg(
        server = "global",
        doc = "The server's URL (default http://127.0.0.1:7878)."
    )]
    #[arg(
        template = "option",
        doc = "The template, such as minimal or python (default minimal)."
    )]
    #[arg(
        cpus = "option",
        doc = "CPUs: 1, 2, 4, 8 or 16, rounded up (default 2)."
    )]
    #[arg(
        memory_mib = "option",
        doc = "Memory in MiB, 256 to 4096, rounded up to a power of two (default 512)."
    )]
    #[arg(
        disk_mib = "option",
        doc = "Disk in MiB, 1024 to 32768, rounded up to a power of two (default 1024)."
    )]
    #[arg(
        idle_minutes = "option",
        doc = "Minutes without a call before a temporary sandbox is deleted, 1 to 1440 (default 30)."
    )]
    #[arg(
        name = "option",
        doc = "The name: 1 to 63 of a-z 0-9 . _ -, the first a letter or a digit (default: a new unique name)."
    )]
    #[arg(keep = "flag", doc = "Make a kept sandbox, which stays until delete.")]
    async fn create(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        template: Option<String>,
        cpus: Option<u32>,
        memory_mib: Option<u64>,
        disk_mib: Option<u32>,
        idle_minutes: Option<u32>,
        name: Option<String>,
        keep: bool,
    ) -> Result<SandboxView, ComputeError>;

    /// Runs a shell script in a sandbox, as root unless `--as-user`, and waits for its end or
    /// its time limit. Returns how it ended (`status`, `signal`, `timed_out` or `interrupted`,
    /// with the code), stdout and stderr as text (marked binary when not UTF-8), whether the
    /// output was cut, how long it ran, and the hosts the sandbox's network refused. A connect
    /// to an IP address or a private address is refused too but never shows in `blocked`: the
    /// script only sees its connect fail. A non-zero exit is a result, not an error.
    #[command(annotations(
        read_only = false,
        destructive = false,
        idempotent = false,
        open_world = true
    ))]
    #[arg(
        api_key = "global",
        required = true,
        doc = "The account's key for wasmkernel-server."
    )]
    #[arg(
        server = "global",
        doc = "The server's URL (default http://127.0.0.1:7878)."
    )]
    #[arg(name = "positional", doc = "The sandbox.")]
    #[arg(script = "positional", doc = "The shell script.")]
    #[arg(
        timeout_ms = "option",
        doc = "The time limit in ms, 1000 to 1800000 (default 60000); the command is stopped at it."
    )]
    #[arg(cwd = "option", doc = "The working directory.")]
    #[arg(
        env = "option",
        repeatable = "repeated",
        value_name = "KEY=VALUE",
        default = [],
        doc = "An environment variable; repeat for more."
    )]
    #[arg(stdin = "option", doc = "Text for the script's stdin.")]
    #[arg(as_user = "flag", doc = "Run as the unprivileged user, not as root.")]
    async fn run(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
        script: String,
        timeout_ms: Option<u64>,
        cwd: Option<String>,
        env: BTreeMap<String, String>,
        stdin: Option<String>,
        as_user: bool,
    ) -> Result<RunOutput, ComputeError>;

    /// Writes a file into a sandbox as root, creating or replacing it. Returns the bytes
    /// written.
    #[command(annotations(
        read_only = false,
        destructive = false,
        idempotent = false,
        open_world = true
    ))]
    #[arg(
        api_key = "global",
        required = true,
        doc = "The account's key for wasmkernel-server."
    )]
    #[arg(
        server = "global",
        doc = "The server's URL (default http://127.0.0.1:7878)."
    )]
    #[arg(name = "positional", doc = "The sandbox.")]
    #[arg(path = "positional", doc = "The file's absolute path in the sandbox.")]
    #[arg(
        content = "positional",
        doc = "The content: text, or base64 with --base64."
    )]
    #[arg(
        base64 = "flag",
        doc = "The content is base64, for bytes that are not text."
    )]
    async fn write_file(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
        path: String,
        content: String,
        base64: bool,
    ) -> Result<u64, ComputeError>;

    /// Reads a file from a sandbox. Text comes back as it is; with `--base64`, or when the
    /// bytes are not UTF-8, the content is base64 and `base64` is true.
    #[command(annotations(
        read_only = true,
        destructive = false,
        idempotent = false,
        open_world = true
    ))]
    #[arg(
        api_key = "global",
        required = true,
        doc = "The account's key for wasmkernel-server."
    )]
    #[arg(
        server = "global",
        doc = "The server's URL (default http://127.0.0.1:7878)."
    )]
    #[arg(name = "positional", doc = "The sandbox.")]
    #[arg(path = "positional", doc = "The file's absolute path in the sandbox.")]
    #[arg(base64 = "flag", doc = "Return the content as base64.")]
    async fn read_file(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
        path: String,
        base64: bool,
    ) -> Result<FileContent, ComputeError>;

    /// Forks a sandbox: a new temporary sandbox that starts from the source's state now.
    /// Without a new name the server picks a unique one.
    #[command(annotations(
        read_only = false,
        destructive = false,
        idempotent = false,
        open_world = true
    ))]
    #[arg(
        api_key = "global",
        required = true,
        doc = "The account's key for wasmkernel-server."
    )]
    #[arg(
        server = "global",
        doc = "The server's URL (default http://127.0.0.1:7878)."
    )]
    #[arg(name = "positional", doc = "The sandbox to fork.")]
    #[arg(
        new_name = "positional",
        doc = "The new sandbox's name (default: a new unique name)."
    )]
    async fn fork(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
        new_name: Option<String>,
    ) -> Result<SandboxView, ComputeError>;

    /// Keeps a sandbox: saves its state, and it stays until `delete`, also across server
    /// restarts. Keeping a kept sandbox again saves a new checkpoint. Returns the bytes its
    /// saved state takes.
    #[command(annotations(
        read_only = false,
        destructive = false,
        idempotent = false,
        open_world = true
    ))]
    #[arg(
        api_key = "global",
        required = true,
        doc = "The account's key for wasmkernel-server."
    )]
    #[arg(
        server = "global",
        doc = "The server's URL (default http://127.0.0.1:7878)."
    )]
    #[arg(name = "positional", doc = "The sandbox.")]
    async fn keep(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
    ) -> Result<u64, ComputeError>;

    /// Deletes a sandbox, kept or not: its machine and its saved state.
    #[command(annotations(
        read_only = false,
        destructive = true,
        idempotent = false,
        open_world = true
    ))]
    #[arg(
        api_key = "global",
        required = true,
        doc = "The account's key for wasmkernel-server."
    )]
    #[arg(
        server = "global",
        doc = "The server's URL (default http://127.0.0.1:7878)."
    )]
    #[arg(name = "positional", doc = "The sandbox.")]
    async fn delete(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
    ) -> Result<(), ComputeError>;

    /// Lists the account's sandboxes with their settings and state.
    #[command(annotations(
        read_only = true,
        destructive = false,
        idempotent = false,
        open_world = true
    ))]
    #[arg(
        api_key = "global",
        required = true,
        doc = "The account's key for wasmkernel-server."
    )]
    #[arg(
        server = "global",
        doc = "The server's URL (default http://127.0.0.1:7878)."
    )]
    async fn list(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
    ) -> Result<Vec<SandboxView>, ComputeError>;
}

struct ComputeImpl;

#[tool_implementation]
impl Compute for ComputeImpl {
    async fn create(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        template: Option<String>,
        cpus: Option<u32>,
        memory_mib: Option<u64>,
        disk_mib: Option<u32>,
        idle_minutes: Option<u32>,
        name: Option<String>,
        keep: bool,
    ) -> Result<SandboxView, ComputeError> {
        let settings = api::Create {
            name,
            template,
            cpus,
            memory_mib,
            disk_mib,
            idle_minutes,
            keep,
        };
        let input = (
            server.clone(),
            settings.name.clone(),
            settings.template.clone(),
            cpus,
            memory_mib,
            disk_mib,
            idle_minutes,
            keep,
        );
        let call = api::create(&settings, idempotency_key());
        durable(
            "create",
            DurableFunctionType::WriteRemote,
            &input,
            || async { api::sandbox(&send(&api_key, server.as_deref(), call).await?) },
        )
        .await
    }

    async fn run(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
        script: String,
        timeout_ms: Option<u64>,
        cwd: Option<String>,
        env: BTreeMap<String, String>,
        stdin: Option<String>,
        as_user: bool,
    ) -> Result<RunOutput, ComputeError> {
        // stdin by its size only: it can be up to the server's file cap.
        let input = (
            server.clone(),
            name.clone(),
            script.clone(),
            timeout_ms,
            cwd.clone(),
            env.clone(),
            stdin.as_ref().map(|s| s.len() as u64),
            as_user,
        );
        let call = api::run(
            &name,
            &api::Run {
                script,
                cwd,
                env,
                stdin,
                timeout_ms,
                as_user,
            },
            idempotency_key(),
        );
        durable("run", DurableFunctionType::WriteRemote, &input, || async {
            api::run_output(&send(&api_key, server.as_deref(), call).await?)
        })
        .await
    }

    async fn write_file(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
        path: String,
        content: String,
        base64: bool,
    ) -> Result<u64, ComputeError> {
        // The content by its size only: it can be up to the server's file cap.
        let input = (
            server.clone(),
            name.clone(),
            path.clone(),
            content.len() as u64,
            base64,
        );
        let call = api::write_file(&name, &path, &content, base64, idempotency_key())?;
        durable(
            "write-file",
            DurableFunctionType::WriteRemote,
            &input,
            || async { api::bytes_written(&send(&api_key, server.as_deref(), call).await?) },
        )
        .await
    }

    async fn read_file(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
        path: String,
        base64: bool,
    ) -> Result<FileContent, ComputeError> {
        let input = (server.clone(), name.clone(), path.clone(), base64);
        let call = api::read_file(&name, &path);
        durable(
            "read-file",
            DurableFunctionType::ReadRemote,
            &input,
            || async {
                let bytes = send(&api_key, server.as_deref(), call).await?;
                Ok(api::file_content(bytes, base64))
            },
        )
        .await
    }

    async fn fork(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
        new_name: Option<String>,
    ) -> Result<SandboxView, ComputeError> {
        let input = (server.clone(), name.clone(), new_name.clone());
        let call = api::fork(&name, new_name.as_deref(), idempotency_key());
        durable("fork", DurableFunctionType::WriteRemote, &input, || async {
            api::sandbox(&send(&api_key, server.as_deref(), call).await?)
        })
        .await
    }

    async fn keep(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
    ) -> Result<u64, ComputeError> {
        let input = (server.clone(), name.clone());
        let call = api::keep(&name, idempotency_key());
        durable("keep", DurableFunctionType::WriteRemote, &input, || async {
            api::saved_bytes(&send(&api_key, server.as_deref(), call).await?)
        })
        .await
    }

    async fn delete(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
        name: String,
    ) -> Result<(), ComputeError> {
        let input = (server.clone(), name.clone());
        let call = api::delete(&name, idempotency_key());
        durable(
            "delete",
            DurableFunctionType::WriteRemote,
            &input,
            || async { send(&api_key, server.as_deref(), call).await.map(drop) },
        )
        .await
    }

    async fn list(
        &self,
        api_key: GuestSecretHandle,
        server: Option<String>,
    ) -> Result<Vec<SandboxView>, ComputeError> {
        let input = server.clone();
        durable("list", DurableFunctionType::ReadRemote, &input, || async {
            api::sandboxes(&send(&api_key, server.as_deref(), api::list()).await?)
        })
        .await
    }
}

/// A new key for a call that changes state. Golem records it in the oplog, so a recovery gets
/// the same key; it is taken before the durable block, whose body runs again after a crash.
fn idempotency_key() -> String {
    golem_rust::generate_idempotency_key().to_string()
}

/// Runs `body` once and records its result, so a replay returns it without calling again.
async fn durable<T, In, Fut>(
    command: &'static str,
    kind: DurableFunctionType,
    input: &In,
    body: impl FnOnce() -> Fut,
) -> Result<T, ComputeError>
where
    In: Clone + IntoSchema,
    T: Clone + IntoSchema + FromSchema,
    Result<T, ComputeError>: IntoSchema,
    Fut: Future<Output = Result<T, ComputeError>>,
{
    Durability::<T, ComputeError>::new("wasmkernel:compute", command, kind, input)
        .run_async(body)
        .await
}

/// Sends `call` with the account's key: the answer's body, or the error the server named. The
/// key is revealed only here, inside the durable body, so a replay does not reveal it again.
async fn send(
    api_key: &GuestSecretHandle,
    server: Option<&str>,
    call: api::Call,
) -> Result<Vec<u8>, ComputeError> {
    let base = api::base_url(server)?;
    let mut bearer =
        HeaderValue::try_from(format!("Bearer {}", reveal_key(api_key)?)).map_err(|_| {
            ComputeError::Unauthorized("the key has bytes an HTTP header cannot carry".into())
        })?;
    bearer.set_sensitive(true);
    let deadline_ms = call.deadline_ms;
    let mut request = request(&base, call, bearer)?;
    let timeout_ns = deadline_ms.saturating_mul(1_000_000);
    request
        .extensions_mut()
        .insert(client::RequestOptionsExtension(timeouts(timeout_ns)?));
    let deadline = monotonic_clock::now().saturating_add(timeout_ns);
    let exchange = async {
        let response = client::send(request).await?;
        let status = response.status().as_u16();
        let body = client::response_bytes(response).await?;
        Ok::<_, client::Error>((status, body.to_vec()))
    };
    let late = || {
        ComputeError::Timeout(format!(
            "no answer from {base} within {} s",
            deadline_ms / 1000
        ))
    };
    match within(deadline, exchange).await {
        None => Err(late()),
        Some(Ok((status, body))) => api::answer(status, body),
        Some(Err(e)) if timed_out(&e) || monotonic_clock::now() >= deadline => Err(late()),
        Some(Err(e)) => Err(ComputeError::Transport(format!("calling {base}: {e}"))),
    }
}

/// The HTTP request of `call`. A call that changes state carries its own `Idempotency-Key`, so
/// Golem adds none of its own.
fn request(
    base: &str,
    call: api::Call,
    bearer: HeaderValue,
) -> Result<Request<Vec<u8>>, ComputeError> {
    let uri = Uri::try_from(format!("{base}{}", call.target))
        .map_err(|e| ComputeError::OutOfRange(format!("bad --server URL {base:?}: {e}")))?;
    let mut request = Request::builder()
        .method(match call.method {
            api::Method::Get => client::Method::GET,
            api::Method::Post => client::Method::POST,
            api::Method::Put => client::Method::PUT,
            api::Method::Delete => client::Method::DELETE,
        })
        .uri(uri)
        .header(header::AUTHORIZATION, bearer);
    if let Some(content_type) = call.content_type {
        request = request.header(header::CONTENT_TYPE, content_type);
    }
    if let Some(key) = call.idempotency_key {
        request = request.header("idempotency-key", key);
    }
    request
        .body(call.body)
        .map_err(|e| ComputeError::Transport(format!("cannot build the request: {e}")))
}

/// The host's own connect, first-byte and between-bytes timeouts, so a long run is not cut by
/// the host's defaults.
fn timeouts(ns: u64) -> Result<types::RequestOptions, ComputeError> {
    fn set<E: Debug>(r: Result<(), E>) -> Result<(), ComputeError> {
        r.map_err(|e| ComputeError::Transport(format!("cannot set a request timeout: {e:?}")))
    }
    let options = types::RequestOptions::new();
    set(options.set_connect_timeout(Some(ns)))?;
    set(options.set_first_byte_timeout(Some(ns)))?;
    set(options.set_between_bytes_timeout(Some(ns)))?;
    Ok(options)
}

fn timed_out(e: &client::Error) -> bool {
    use types::ErrorCode as C;
    matches!(
        e,
        client::Error::Wasi(
            C::DnsTimeout
                | C::ConnectionTimeout
                | C::ConnectionReadTimeout
                | C::ConnectionWriteTimeout
                | C::HttpResponseTimeout
        )
    )
}

/// `fut`'s output, or `None` once the monotonic clock passes `deadline`.
async fn within<T>(deadline: u64, fut: impl Future<Output = T>) -> Option<T> {
    let mut fut = pin!(fut);
    let mut timer = pin!(monotonic_clock::wait_until(deadline));
    std::future::poll_fn(|cx| {
        if let Poll::Ready(out) = fut.as_mut().poll(cx) {
            return Poll::Ready(Some(out));
        }
        if timer.as_mut().poll(cx).is_ready() {
            return Poll::Ready(None);
        }
        Poll::Pending
    })
    .await
}

fn reveal_key(handle: &GuestSecretHandle) -> Result<String, ComputeError> {
    let refused = |why: String| {
        ComputeError::Unauthorized(format!("cannot reveal the api_key secret: {why}"))
    };
    let graph = golem_rust::schema::try_into_schema_graph::<String>()
        .map_err(|e| refused(e.to_string()))?;
    let expected = golem_rust::encode_schema_graph(&graph).map_err(|e| refused(e.to_string()))?;
    let value = handle
        .with_handle(|h| reveal::reveal(h, &expected))
        .ok_or_else(|| refused("the handle was passed on already".into()))?
        .map_err(|e| refused(format!("{e:?}")))?;
    let value = golem_rust::decode_schema_value(value).map_err(|e| refused(e.to_string()))?;
    String::from_value(&value).map_err(|e| refused(e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use golem_rust::SchemaType;
    use golem_rust::schema::tool::validation::validate_tool;
    use golem_rust::schema::tool::wit::decode_tool;
    use golem_rust::schema::tool::{CommandNode, OptionShape, Tool};

    /// The tool's metadata as Golem reads it from the component, checked as Golem checks it.
    fn tool() -> Tool {
        let schema = golem_rust::agentic::WireToolSchema::default();
        let wire = __golem_standalone_wire_tool_descriptor_for_Compute(&schema)
            .and_then(|tool| tool.into_wire(schema))
            .expect("the descriptor builds");
        let tool = decode_tool(wire).expect("the descriptor decodes");
        validate_tool(&tool).expect("Golem accepts the descriptor");
        tool
    }

    fn commands(tool: &Tool) -> Vec<&CommandNode> {
        let root = &tool.commands.nodes[0];
        assert_eq!(root.name, "compute");
        root.subcommands
            .iter()
            .map(|i| &tool.commands.nodes[i.0 as usize])
            .collect()
    }

    #[test]
    fn changing_calls_carry_their_idempotency_key_and_reads_none() {
        let key_of = |call: api::Call| {
            let req = request("http://h:1", call, HeaderValue::from_static("Bearer k")).unwrap();
            assert_eq!(req.headers()[header::AUTHORIZATION], "Bearer k");
            req.headers()
                .get("idempotency-key")
                .map(|v| v.to_str().unwrap().to_string())
        };
        let k = || "7f1c2a9e-0000-4000-8000-000000000001".to_string();
        let script = api::Run {
            script: "true".into(),
            ..api::Run::default()
        };
        let changing = [
            api::create(&api::Create::default(), k()),
            api::run("a", &script, k()),
            api::write_file("a", "/f", "x", false, k()).unwrap(),
            api::fork("a", None, k()),
            api::keep("a", k()),
            api::delete("a", k()),
        ];
        for call in changing {
            let target = call.target.clone();
            assert_eq!(key_of(call), Some(k()), "{target}");
        }
        for call in [api::list(), api::read_file("a", "/f")] {
            let target = call.target.clone();
            assert_eq!(key_of(call), None, "{target}");
        }
    }

    #[test]
    fn the_descriptor_passes_golems_checks() {
        let tool = tool();
        assert_eq!(tool.version, "0.1.0");
        let commands = commands(&tool);
        let names: Vec<&str> = commands.iter().map(|c| c.name.as_str()).collect();
        assert_eq!(
            names,
            [
                "create",
                "run",
                "write-file",
                "read-file",
                "fork",
                "keep",
                "delete",
                "list"
            ]
        );
        for c in &commands {
            let globals: Vec<(&str, bool)> = c
                .globals
                .options
                .iter()
                .map(|o| (o.long.as_str(), o.required))
                .collect();
            assert_eq!(
                globals,
                [("api-key", true), ("server", false)],
                "{}",
                c.name
            );
            assert!(
                matches!(
                    &c.globals.options[0].shape,
                    OptionShape::Scalar(SchemaType::Secret { .. })
                ),
                "{}: {:?}",
                c.name,
                c.globals.options[0].shape
            );
            let a = c.body.as_ref().unwrap().annotations.as_ref().unwrap();
            assert!(a.open_world && !a.idempotent, "{}", c.name);
            assert_eq!(a.read_only, matches!(c.name.as_str(), "list" | "read-file"));
            assert_eq!(a.destructive, c.name == "delete");
        }
        let run = commands.iter().find(|c| c.name == "run").unwrap();
        let env = run
            .body
            .as_ref()
            .unwrap()
            .options
            .iter()
            .find(|o| o.long == "env");
        assert!(matches!(
            env.map(|o| &o.shape),
            Some(OptionShape::RepeatableMap(_))
        ));
    }
}
