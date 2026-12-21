// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel-server API: request bodies, answer parsing and error mapping. No Golem call
//! here, so it tests on the host.

use std::collections::BTreeMap;
use std::net::IpAddr;

use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use golem_rust::http::Uri;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::{BlockedHost, ComputeError, FileContent, RunOutput, SandboxView};

/// The server's address when a call names none.
pub const DEFAULT_SERVER: &str = "http://127.0.0.1:7878";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Method {
    Get,
    Post,
    Put,
    Delete,
}

/// One call to the server, without the key and the server's address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Call {
    pub method: Method,
    /// The path and query, from `/v1/`.
    pub target: String,
    /// `None` for a call without a body.
    pub content_type: Option<&'static str>,
    pub body: Vec<u8>,
    /// How long the tool waits for the whole answer.
    pub deadline_ms: u64,
    /// The `Idempotency-Key` of a call that changes state; `None` for a read.
    pub idempotency_key: Option<String>,
}

/// The settings of `create`, in the order of the API's body.
#[derive(Debug, Default, Clone, Serialize)]
pub struct Create {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub template: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpus: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub memory_mib: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub disk_mib: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub idle_minutes: Option<u32>,
    #[serde(skip_serializing_if = "is_false")]
    pub keep: bool,
}

/// One command for `run`.
#[derive(Debug, Default, Clone)]
pub struct Run {
    pub script: String,
    pub cwd: Option<String>,
    pub env: BTreeMap<String, String>,
    pub stdin: Option<String>,
    pub timeout_ms: Option<u64>,
    pub as_user: bool,
}

fn is_false(b: &bool) -> bool {
    !*b
}

/// The server's own time limit for a run that names none.
const DEFAULT_RUN_LIMIT_MS: u64 = 60_000;
/// What a run may take beyond its time limit, for the answer to come back.
const RUN_SLACK_MS: u64 = 30_000;
/// A create or fork may build a template's base first.
const CREATE_DEADLINE_MS: u64 = 660_000;
const DEADLINE_MS: u64 = 60_000;
const JSON: &str = "application/json";

/// The server's base URL, from `--server` or the default, without a trailing `/`. The key goes
/// to this server, so plain `http://` is for a loopback host only.
pub fn base_url(server: Option<&str>) -> Result<String, ComputeError> {
    let url = server.unwrap_or(DEFAULT_SERVER).trim_end_matches('/');
    let refused = |why: &str| ComputeError::OutOfRange(format!("--server {url:?} {why}"));
    let uri = Uri::try_from(url).map_err(|_| refused("is not a URL"))?;
    let Some(authority) = uri.authority() else {
        return Err(refused("must be an http:// or https:// URL"));
    };
    if authority.as_str().contains('@') {
        return Err(refused("must not carry a user name"));
    }
    match uri.scheme_str() {
        Some("https") => Ok(url.to_string()),
        Some("http") if is_loopback(authority.host()) => Ok(url.to_string()),
        Some("http") => Err(refused(
            "is plain http:// to a host that is not loopback (127.0.0.0/8, ::1 or localhost): \
             use https://, since the account's key goes to that server",
        )),
        _ => Err(refused("must be an http:// or https:// URL")),
    }
}

/// `localhost`, or an IP literal in 127.0.0.0/8 or `[::1]`.
fn is_loopback(host: &str) -> bool {
    let ip = host.strip_prefix('[').and_then(|h| h.strip_suffix(']'));
    host.eq_ignore_ascii_case("localhost")
        || ip
            .unwrap_or(host)
            .parse::<IpAddr>()
            .is_ok_and(|ip| ip.is_loopback())
}

pub fn create_body(c: &Create) -> Vec<u8> {
    serde_json::to_vec(c).expect("a body of strings, numbers and booleans")
}

#[derive(Serialize)]
struct RunBody<'a> {
    script: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    cwd: Option<&'a str>,
    /// A `BTreeMap`, so the keys go out in one order.
    #[serde(skip_serializing_if = "Option::is_none")]
    env: Option<&'a BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stdin_b64: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    timeout_ms: Option<u64>,
    #[serde(skip_serializing_if = "is_false")]
    as_user: bool,
}

pub fn run_body(r: &Run) -> Vec<u8> {
    let body = RunBody {
        script: &r.script,
        cwd: r.cwd.as_deref(),
        env: (!r.env.is_empty()).then_some(&r.env),
        stdin_b64: r.stdin.as_ref().map(|s| STANDARD.encode(s)),
        timeout_ms: r.timeout_ms,
        as_user: r.as_user,
    };
    serde_json::to_vec(&body).expect("a body of strings, numbers and booleans")
}

pub fn list() -> Call {
    call(Method::Get, "/v1/sandboxes".into(), DEADLINE_MS)
}

pub fn create(c: &Create, key: String) -> Call {
    let target = "/v1/sandboxes".into();
    call(Method::Post, target, CREATE_DEADLINE_MS)
        .json(create_body(c))
        .keyed(key)
}

pub fn run(name: &str, r: &Run, key: String) -> Call {
    let deadline = r
        .timeout_ms
        .unwrap_or(DEFAULT_RUN_LIMIT_MS)
        .saturating_add(RUN_SLACK_MS);
    call(Method::Post, sandbox_target(name, "/run"), deadline)
        .json(run_body(r))
        .keyed(key)
}

/// `content` is base64 when `base64` is set; whitespace in it is skipped.
pub fn write_file(
    name: &str,
    path: &str,
    content: &str,
    base64: bool,
    key: String,
) -> Result<Call, ComputeError> {
    let bytes = if base64 {
        let packed: String = content.split_ascii_whitespace().collect();
        STANDARD
            .decode(packed)
            .map_err(|e| ComputeError::OutOfRange(format!("the content is not base64: {e}")))?
    } else {
        content.as_bytes().to_vec()
    };
    Ok(Call {
        content_type: Some("application/octet-stream"),
        body: bytes,
        ..call(Method::Put, files_target(name, path), DEADLINE_MS).keyed(key)
    })
}

pub fn read_file(name: &str, path: &str) -> Call {
    call(Method::Get, files_target(name, path), DEADLINE_MS)
}

pub fn fork(name: &str, new_name: Option<&str>, key: String) -> Call {
    #[derive(Serialize)]
    struct ForkBody<'a> {
        #[serde(skip_serializing_if = "Option::is_none")]
        new_name: Option<&'a str>,
    }
    let body = serde_json::to_vec(&ForkBody { new_name }).expect("a body of strings");
    call(
        Method::Post,
        sandbox_target(name, "/fork"),
        CREATE_DEADLINE_MS,
    )
    .json(body)
    .keyed(key)
}

pub fn keep(name: &str, key: String) -> Call {
    call(Method::Post, sandbox_target(name, "/keep"), DEADLINE_MS).keyed(key)
}

pub fn delete(name: &str, key: String) -> Call {
    call(Method::Delete, sandbox_target(name, ""), DEADLINE_MS).keyed(key)
}

fn call(method: Method, target: String, deadline_ms: u64) -> Call {
    Call {
        method,
        target,
        content_type: None,
        body: Vec::new(),
        deadline_ms,
        idempotency_key: None,
    }
}

impl Call {
    fn json(self, body: Vec<u8>) -> Call {
        Call {
            content_type: Some(JSON),
            body,
            ..self
        }
    }

    fn keyed(self, key: String) -> Call {
        Call {
            idempotency_key: Some(key),
            ..self
        }
    }
}

fn sandbox_target(name: &str, rest: &str) -> String {
    format!("/v1/sandboxes/{}{rest}", percent(name, b""))
}

fn files_target(name: &str, path: &str) -> String {
    format!(
        "/v1/sandboxes/{}/files?path={}",
        percent(name, b""),
        percent(path, b"/")
    )
}

/// `s` percent-encoded: every byte but the unreserved ones and `keep`.
fn percent(s: &str, keep: &[u8]) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || b"-._~".contains(&b) || keep.contains(&b) {
            out.push(char::from(b));
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

/// The body of a 2xx answer, else the error the server named.
pub fn answer(status: u16, body: Vec<u8>) -> Result<Vec<u8>, ComputeError> {
    if (200..300).contains(&status) {
        Ok(body)
    } else {
        Err(error(status, &body))
    }
}

#[derive(Deserialize)]
struct ErrorAnswer {
    error: ErrorBody,
}

#[derive(Deserialize)]
struct ErrorBody {
    kind: String,
    message: String,
}

/// The error of a non-2xx answer, by the API's error kind.
pub fn error(status: u16, body: &[u8]) -> ComputeError {
    use ComputeError as E;
    let Ok(ErrorAnswer {
        error: ErrorBody { kind, message },
    }) = serde_json::from_slice(body)
    else {
        return E::Server(format!(
            "HTTP {status} without an API error: {}",
            excerpt(body)
        ));
    };
    match kind.as_str() {
        "over-cap" => E::OverCap(message),
        "out-of-range" => E::OutOfRange(message),
        "unknown-template" => E::UnknownTemplate(message),
        "bad-name" => E::BadName(message),
        "file-error" => E::FileError(message),
        "unauthorized" => E::Unauthorized(message),
        "not-found" => E::NotFound(message),
        "name-taken" => E::NameTaken(message),
        "busy" => E::Busy(message),
        "idempotency-key-reused" => E::IdempotencyKeyReused(message),
        "quota" => E::Quota(message),
        "internal" => E::Server(message),
        "server-full" => E::ServerFull(message),
        _ => E::Server(format!("HTTP {status}, error kind {kind:?}: {message}")),
    }
}

/// The start of an answer, for an error message.
fn excerpt(body: &[u8]) -> String {
    const MAX: usize = 200;
    let text = String::from_utf8_lossy(&body[..body.len().min(MAX)]);
    if body.len() > MAX {
        format!("{text}...")
    } else {
        text.into_owned()
    }
}

fn parse<T: DeserializeOwned>(body: &[u8]) -> Result<T, ComputeError> {
    serde_json::from_slice(body)
        .map_err(|e| ComputeError::Server(format!("the server's answer does not parse: {e}")))
}

pub fn sandbox(body: &[u8]) -> Result<SandboxView, ComputeError> {
    parse(body)
}

pub fn sandboxes(body: &[u8]) -> Result<Vec<SandboxView>, ComputeError> {
    #[derive(Deserialize)]
    struct List {
        sandboxes: Vec<SandboxView>,
    }
    parse::<List>(body).map(|l| l.sandboxes)
}

pub fn bytes_written(body: &[u8]) -> Result<u64, ComputeError> {
    #[derive(Deserialize)]
    struct Written {
        bytes: u64,
    }
    parse::<Written>(body).map(|w| w.bytes)
}

pub fn saved_bytes(body: &[u8]) -> Result<u64, ComputeError> {
    #[derive(Deserialize)]
    struct Kept {
        saved_bytes: u64,
    }
    parse::<Kept>(body).map(|k| k.saved_bytes)
}

#[derive(Deserialize)]
struct RunAnswer {
    exit: Exit,
    stdout_b64: String,
    stderr_b64: String,
    truncated: bool,
    duration_ms: u64,
    blocked: Vec<BlockedHost>,
}

#[derive(Deserialize)]
struct Exit {
    kind: String,
    code: Option<i32>,
}

pub fn run_output(body: &[u8]) -> Result<RunOutput, ComputeError> {
    let a: RunAnswer = parse(body)?;
    let (stdout, stdout_binary) = text(decode(&a.stdout_b64, "stdout")?);
    let (stderr, stderr_binary) = text(decode(&a.stderr_b64, "stderr")?);
    Ok(RunOutput {
        exit_kind: a.exit.kind,
        exit_code: a.exit.code,
        stdout,
        stderr,
        stdout_binary,
        stderr_binary,
        truncated: a.truncated,
        duration_ms: a.duration_ms,
        blocked: a.blocked,
    })
}

fn decode(b64: &str, what: &str) -> Result<Vec<u8>, ComputeError> {
    STANDARD
        .decode(b64)
        .map_err(|e| ComputeError::Server(format!("the server's {what} is not base64: {e}")))
}

/// UTF-8 text, lossy, and whether the bytes were not UTF-8.
fn text(bytes: Vec<u8>) -> (String, bool) {
    match String::from_utf8(bytes) {
        Ok(s) => (s, false),
        Err(e) => (String::from_utf8_lossy(e.as_bytes()).into_owned(), true),
    }
}

/// A file's bytes as text, or as base64 when asked or when they are not UTF-8.
pub fn file_content(bytes: Vec<u8>, base64: bool) -> FileContent {
    match String::from_utf8(bytes) {
        Ok(content) if !base64 => FileContent {
            content,
            base64: false,
        },
        Ok(s) => FileContent {
            content: STANDARD.encode(s),
            base64: true,
        },
        Err(e) => FileContent {
            content: STANDARD.encode(e.as_bytes()),
            base64: true,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn text(bytes: Vec<u8>) -> String {
        String::from_utf8(bytes).unwrap()
    }

    fn run_answer(stdout_b64: &str, blocked: serde_json::Value) -> Vec<u8> {
        serde_json::to_vec(&json!({
            "blocked": blocked,
            "duration_ms": 229,
            "exit": {"code": 0, "kind": "status"},
            "stderr_b64": "",
            "stdout_b64": stdout_b64,
            "truncated": false,
        }))
        .unwrap()
    }

    #[test]
    fn create_body_has_only_given_fields() {
        assert_eq!(text(create_body(&Create::default())), "{}");
        let some = Create {
            template: Some("minimal".into()),
            cpus: Some(2),
            ..Create::default()
        };
        assert_eq!(
            text(create_body(&some)),
            r#"{"template":"minimal","cpus":2}"#
        );
        let all = Create {
            name: Some("demo".into()),
            template: Some("debian".into()),
            cpus: Some(4),
            memory_mib: Some(2048),
            disk_mib: Some(4096),
            idle_minutes: Some(10),
            keep: true,
        };
        assert_eq!(
            text(create_body(&all)),
            r#"{"name":"demo","template":"debian","cpus":4,"memory_mib":2048,"disk_mib":4096,"idle_minutes":10,"keep":true}"#
        );
    }

    #[test]
    fn run_body_encodes_stdin_as_base64() {
        let r = Run {
            script: "cat".into(),
            stdin: Some("hello\n".into()),
            ..Run::default()
        };
        assert_eq!(
            text(run_body(&r)),
            r#"{"script":"cat","stdin_b64":"aGVsbG8K"}"#
        );
        let bare = Run {
            script: "true".into(),
            ..Run::default()
        };
        assert_eq!(text(run_body(&bare)), r#"{"script":"true"}"#);
    }

    #[test]
    fn a_body_is_the_same_bytes_for_the_same_input() {
        // The server hashes the raw body per idempotency key: a retry must send the same bytes.
        let make = |order: &[(&str, &str)]| Run {
            script: "env".into(),
            cwd: Some("/tmp".into()),
            env: order
                .iter()
                .map(|(k, v)| (k.to_string(), v.to_string()))
                .collect(),
            stdin: Some("x".into()),
            timeout_ms: Some(5000),
            as_user: true,
        };
        let a = run_body(&make(&[("ZED", "1"), ("ALPHA", "2"), ("MID", "3")]));
        let b = run_body(&make(&[("MID", "3"), ("ZED", "1"), ("ALPHA", "2")]));
        assert_eq!(a, b);
        assert_eq!(
            text(a),
            r#"{"script":"env","cwd":"/tmp","env":{"ALPHA":"2","MID":"3","ZED":"1"},"stdin_b64":"eA==","timeout_ms":5000,"as_user":true}"#
        );
        let c = Create {
            name: Some("n".into()),
            keep: true,
            ..Create::default()
        };
        assert_eq!(create_body(&c), create_body(&c.clone()));
    }

    #[test]
    fn error_kinds_map_to_compute_errors() {
        let m = || "the message".to_string();
        let cases = [
            (400, "over-cap", ComputeError::OverCap(m())),
            (400, "out-of-range", ComputeError::OutOfRange(m())),
            (400, "unknown-template", ComputeError::UnknownTemplate(m())),
            (400, "bad-name", ComputeError::BadName(m())),
            (400, "file-error", ComputeError::FileError(m())),
            (401, "unauthorized", ComputeError::Unauthorized(m())),
            (404, "not-found", ComputeError::NotFound(m())),
            (409, "name-taken", ComputeError::NameTaken(m())),
            (409, "busy", ComputeError::Busy(m())),
            (
                422,
                "idempotency-key-reused",
                ComputeError::IdempotencyKeyReused(m()),
            ),
            (429, "quota", ComputeError::Quota(m())),
            (500, "internal", ComputeError::Server(m())),
            (503, "server-full", ComputeError::ServerFull(m())),
        ];
        for (status, kind, want) in cases {
            let body = json!({"error": {"kind": kind, "message": "the message"}});
            assert_eq!(error(status, &serde_json::to_vec(&body).unwrap()), want);
        }
        // A body over the limit is 413 with kind over-cap.
        let body = br#"{"error":{"kind":"over-cap","message":"too big"}}"#;
        assert_eq!(error(413, body), ComputeError::OverCap("too big".into()));
        // An unknown kind or a body that is no API error: Server, with the status.
        match error(
            418,
            br#"{"error":{"kind":"teapot","message":"short and stout"}}"#,
        ) {
            ComputeError::Server(msg) => assert!(
                msg.contains("418") && msg.contains("teapot") && msg.contains("short and stout"),
                "{msg}"
            ),
            other => panic!("{other:?}"),
        }
        match error(502, b"<html>bad gateway</html>") {
            ComputeError::Server(msg) => assert!(msg.contains("502"), "{msg}"),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn binary_output_is_marked() {
        // [0xff, 0xfe] as base64.
        let out = run_output(&run_answer("//4=", json!([]))).unwrap();
        assert!(out.stdout_binary);
        assert_eq!(out.stdout, "\u{fffd}\u{fffd}");
        assert!(!out.stderr_binary);
        assert_eq!(out.stderr, "");
    }

    #[test]
    fn run_result_parses_blocked_hosts() {
        let blocked =
            json!([{"host": "example.com", "port": 443}, {"host": "10.0.0.1", "port": 22}]);
        let out = run_output(&run_answer("aGVsbG8KTGludXggYWFyY2g2NAo=", blocked)).unwrap();
        assert_eq!(
            out,
            RunOutput {
                exit_kind: "status".into(),
                exit_code: Some(0),
                stdout: "hello\nLinux aarch64\n".into(),
                stderr: String::new(),
                stdout_binary: false,
                stderr_binary: false,
                truncated: false,
                duration_ms: 229,
                blocked: vec![
                    BlockedHost {
                        host: "example.com".into(),
                        port: 443
                    },
                    BlockedHost {
                        host: "10.0.0.1".into(),
                        port: 22
                    },
                ],
            }
        );
        let timed_out = br#"{"blocked":[],"duration_ms":1000,"exit":{"code":null,"kind":"timed_out"},"stderr_b64":"","stdout_b64":"","truncated":true}"#;
        let out = run_output(timed_out).unwrap();
        assert_eq!((out.exit_kind.as_str(), out.exit_code), ("timed_out", None));
        assert!(out.truncated);
    }

    #[test]
    fn a_sandbox_parses_with_unix_times() {
        let body = br#"{"cpus":2,"created_at":1797715426,"disk_mib":1024,"expires_at":null,"idle_minutes":30,"keep":true,"memory_mib":512,"name":"demo","state":"running","template":"minimal"}"#;
        let s = sandbox(body).unwrap();
        assert_eq!(
            (s.name.as_str(), s.created_at, s.expires_at),
            ("demo", 1797715426, None)
        );
        assert!(s.keep);
    }

    #[test]
    fn file_content_is_text_or_base64() {
        assert_eq!(
            file_content(b"hi\n".to_vec(), false),
            FileContent {
                content: "hi\n".into(),
                base64: false
            }
        );
        assert_eq!(
            file_content(b"hi\n".to_vec(), true),
            FileContent {
                content: "aGkK".into(),
                base64: true
            }
        );
        // Bytes that are not UTF-8 come back as base64 even without --base64.
        assert_eq!(
            file_content(vec![0xff, 0xfe], false),
            FileContent {
                content: "//4=".into(),
                base64: true
            }
        );
    }

    #[test]
    fn calls_carry_their_targets_and_bodies() {
        let k = || "k".to_string();
        let r = run(
            "demo",
            &Run {
                script: "true".into(),
                ..Run::default()
            },
            k(),
        );
        assert_eq!(
            (r.method, r.target.as_str(), r.content_type, r.deadline_ms),
            (
                Method::Post,
                "/v1/sandboxes/demo/run",
                Some("application/json"),
                90_000
            )
        );
        let long = Run {
            script: "sleep 500".into(),
            timeout_ms: Some(600_000),
            ..Run::default()
        };
        assert_eq!(run("demo", &long, k()).deadline_ms, 630_000);
        let c = create(&Create::default(), k());
        assert_eq!(
            (c.target.as_str(), c.deadline_ms),
            ("/v1/sandboxes", 660_000)
        );

        let w = write_file("demo", "/tmp/a b?.txt", "aG\nkK", true, k()).unwrap();
        assert_eq!(
            (
                w.method,
                w.target.as_str(),
                w.content_type,
                w.body.as_slice()
            ),
            (
                Method::Put,
                "/v1/sandboxes/demo/files?path=/tmp/a%20b%3F.txt",
                Some("application/octet-stream"),
                &b"hi\n"[..]
            )
        );
        assert_eq!(
            write_file("demo", "/a", "plain", false, k()).unwrap().body,
            b"plain"
        );
        assert!(matches!(
            write_file("demo", "/a", "not base64!", true, k()),
            Err(ComputeError::OutOfRange(_))
        ));
        assert_eq!(read_file("demo", "/etc/os-release").method, Method::Get);

        let f = fork("a/b", None, k());
        assert_eq!(
            (f.target.as_str(), f.body.as_slice(), f.deadline_ms),
            ("/v1/sandboxes/a%2Fb/fork", &b"{}"[..], 660_000)
        );
        assert_eq!(fork("a", Some("b"), k()).body, br#"{"new_name":"b"}"#);
        let kept = keep("demo", k());
        assert_eq!(
            (
                kept.method,
                kept.target.as_str(),
                kept.content_type,
                kept.body.len()
            ),
            (Method::Post, "/v1/sandboxes/demo/keep", None, 0)
        );
        let d = delete("demo", k());
        assert_eq!(
            (d.method, d.target.as_str()),
            (Method::Delete, "/v1/sandboxes/demo")
        );
        assert_eq!(
            (list().method, list().target.as_str()),
            (Method::Get, "/v1/sandboxes")
        );

        assert_eq!(base_url(None).unwrap(), "http://127.0.0.1:7878");
        assert_eq!(base_url(Some("https://h:1/")).unwrap(), "https://h:1");
        assert!(matches!(
            base_url(Some("ftp://h")),
            Err(ComputeError::OutOfRange(_))
        ));
    }

    #[test]
    fn plain_http_goes_only_to_a_loopback_server() {
        for ok in [
            "http://127.0.0.1:7878",
            "http://127.0.0.2:7878/",
            "http://[::1]:7878",
            "http://localhost:7878",
            "http://LOCALHOST",
            "https://compute.example.com",
            "https://203.0.113.7:8443",
        ] {
            assert_eq!(base_url(Some(ok)).unwrap(), ok.trim_end_matches('/'));
        }
        for refused in [
            "http://192.168.1.20:7878",
            "http://10.0.0.1",
            "http://compute.example.com",
            "http://203.0.113.7:7878",
            "http://[::ffff:127.0.0.1]:7878",
            "http://localhost.example.com",
            "http://127.0.0.1@attacker.example",
            "https://127.0.0.1@attacker.example",
            "127.0.0.1:7878",
            "http://",
        ] {
            let e = base_url(Some(refused)).unwrap_err();
            assert!(matches!(e, ComputeError::OutOfRange(_)), "{refused}: {e:?}");
        }
        assert_eq!(
            base_url(Some("http://compute.example.com")).unwrap_err(),
            ComputeError::OutOfRange(
                "--server \"http://compute.example.com\" is plain http:// to a host that is not \
                 loopback (127.0.0.0/8, ::1 or localhost): use https://, since the account's key \
                 goes to that server"
                    .into()
            )
        );
    }

    #[test]
    fn answers_parse_or_name_their_error() {
        assert_eq!(answer(204, Vec::new()), Ok(Vec::new()));
        let missing = br#"{"error":{"kind":"not-found","message":"no sandbox x"}}"#.to_vec();
        assert_eq!(
            answer(404, missing),
            Err(ComputeError::NotFound("no sandbox x".into()))
        );
        assert_eq!(bytes_written(br#"{"bytes":3}"#), Ok(3));
        assert_eq!(saved_bytes(br#"{"kept":true,"saved_bytes":42}"#), Ok(42));
        assert_eq!(sandboxes(br#"{"sandboxes":[]}"#), Ok(Vec::new()));
        assert!(matches!(sandbox(b"{}"), Err(ComputeError::Server(_))));
    }
}
