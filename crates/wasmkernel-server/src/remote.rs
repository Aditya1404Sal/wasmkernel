// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The machines of the router: each call goes to its host's `sandboxes` process over the
//! internal API (`internal.rs`), blocking. A host that does not answer is `Busy`, so a retry
//! under the same `Idempotency-Key` replays the answer and never runs a command twice. A stop of
//! the router leaves the hosts' sandboxes running.

use std::collections::{BTreeMap, HashMap};
use std::sync::{Mutex, MutexGuard};
use std::time::Duration;

use axum::http::HeaderValue;
use serde::Serialize;
use serde::de::DeserializeOwned;
use wasmkernel_sandbox::StateView;

use crate::caller;
use crate::config::Network;
use crate::guest_http::{HttpAnswer, HttpCall};
use crate::internal::{
    self, ACCOUNT_HEADER, BOOT_HEADER, BootAnswer, BytesAnswer, CALL_HEADER, ENTRIES_HEADER, Empty,
    ErrorAnswer, ForkCall, GetArchiveCall, HostCall, HttpAnswerWire, HttpCallWire,
    INTERNAL_ANSWER_LIMIT, On, OnPath, PLAN_HEADER, PutArchiveCall, RunCall, RunRequestWire,
    RunResultWire, SECRET_HEADER, SetEgressCall, StartAnswer, StartedWire, StatesAnswer,
    StatesCall, SyncedCall, UnpackAnswer,
};
use crate::machines::{Machines, Place, Started};
use crate::service::{RunRequest, RunResult, ServiceError};

/// The time of a call with no time of its own.
const CALL_TIME: Duration = Duration::from_secs(60);
/// `start` and `fork`, which may build a base first, and `save`, which copies the whole sandbox.
const BASE_BUILD_TIME: Duration = Duration::from_secs(660);
/// Past a command's own limit.
const RUN_MARGIN: Duration = Duration::from_secs(30);
/// Past an archive command's own limit.
const ARCHIVE_MARGIN: Duration = Duration::from_secs(60);
/// Past an `http` call's own timeout.
const HTTP_MARGIN: Duration = Duration::from_secs(10);

/// What a call sends.
enum Sent<'a> {
    Json(Vec<u8>),
    /// Bytes as the body, the other arguments in `X-Wasmkernel-Call`.
    Raw(String, &'a [u8]),
}

/// Whose a call is: the owner key, and the plan of the entry when the call is on one.
#[derive(Clone, Copy)]
struct Owner<'a> {
    key: &'a str,
    plan: Option<&'a str>,
}

impl<'a> Owner<'a> {
    fn of(at: &'a Place) -> Option<Owner<'a>> {
        Some(Owner {
            key: &at.owner_key,
            plan: Some(&at.plan),
        })
    }
}

/// A successful answer's body and its entries header.
struct Answer {
    body: Vec<u8>,
    entries: Option<u32>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// The sandbox hosts by name, each a `sandboxes` process's base URL.
pub struct RemoteMachines {
    hosts: BTreeMap<String, String>,
    secret: String,
    agent: ureq::Agent,
    /// The last boot id each host answered with, for the log.
    boots: Mutex<HashMap<String, String>>,
}

impl RemoteMachines {
    pub fn new(hosts: BTreeMap<String, String>, secret: String) -> RemoteMachines {
        let agent = ureq::Agent::config_builder()
            .http_status_as_error(false)
            .max_redirects(0)
            .proxy(None)
            .build()
            .into();
        RemoteMachines {
            hosts,
            secret,
            agent,
            boots: Mutex::new(HashMap::new()),
        }
    }

    /// One call of `method` on `host` within `time`, for `owner` when it has one.
    fn send(
        &self,
        host: &str,
        method: &str,
        owner: Option<Owner<'_>>,
        sent: Sent<'_>,
        time: Duration,
    ) -> Result<Answer, ServiceError> {
        let Some(base) = self.hosts.get(host) else {
            return Err(ServiceError::Internal(format!(
                "no sandbox host {host} in [router.sandboxes]"
            )));
        };
        let url = format!("{}/internal/v1/{method}", base.trim_end_matches('/'));
        let mut req = self
            .agent
            .post(url)
            .config()
            .timeout_global(Some(time))
            .build()
            .header(SECRET_HEADER, &self.secret);
        if let Some(owner) = owner {
            req = req.header(ACCOUNT_HEADER, caller::split_owner_key(owner.key).0);
            // A plan id that a header cannot carry is left out: the pod gives the server's caps.
            if let Some(plan) = owner.plan.filter(|p| HeaderValue::from_str(p).is_ok()) {
                req = req.header(PLAN_HEADER, plan);
            }
        }
        let sent = match sent {
            Sent::Json(body) => req
                .header("content-type", "application/json")
                .send(&body[..]),
            // A process that refuses the call answers before the bytes go.
            Sent::Raw(call, bytes) => req
                .header(CALL_HEADER, call)
                .header("content-type", "application/octet-stream")
                .header("expect", "100-continue")
                .send(bytes),
        };
        let did_not_answer = |e: ureq::Error| match e {
            ureq::Error::BodyExceedsLimit(limit) => ServiceError::Internal(format!(
                "the sandbox host {host} answered more than {limit} bytes"
            )),
            e => ServiceError::Busy(format!("the sandbox host {host} did not answer: {e}")),
        };
        let mut resp = sent.map_err(did_not_answer)?;
        if let Some(boot) = resp
            .headers()
            .get(BOOT_HEADER)
            .and_then(|v| v.to_str().ok())
        {
            self.note_boot(host, boot);
        }
        let status = resp.status();
        let entries = resp
            .headers()
            .get(ENTRIES_HEADER)
            .and_then(|v| v.to_str().ok())
            .and_then(|v| v.parse().ok());
        let body = resp
            .body_mut()
            .with_config()
            .limit(INTERNAL_ANSWER_LIMIT)
            .read_to_vec()
            .map_err(did_not_answer)?;
        if status.is_success() {
            return Ok(Answer { body, entries });
        }
        match serde_json::from_slice::<ErrorAnswer>(&body) {
            Ok(a) if a.error.kind == "forbidden" => Err(ServiceError::Internal(format!(
                "the sandbox host {host} answered {status}: {}",
                a.error.message
            ))),
            Ok(a) => Err(internal::error_of(host, &a.error.kind, a.error.message)),
            Err(_) => Err(ServiceError::Internal(format!(
                "the sandbox host {host} answered {status} with no error kind"
            ))),
        }
    }

    /// `send` with JSON both ways.
    fn json<A: Serialize, R: DeserializeOwned>(
        &self,
        host: &str,
        method: &str,
        owner: Option<Owner<'_>>,
        args: &A,
        time: Duration,
    ) -> Result<R, ServiceError> {
        let body = serde_json::to_vec(args)
            .map_err(|e| ServiceError::Internal(format!("a call did not serialize: {e}")))?;
        let answer = self.send(host, method, owner, Sent::Json(body), time)?;
        serde_json::from_slice(&answer.body).map_err(|e| {
            ServiceError::Internal(format!("the sandbox host {host} gave a bad answer: {e}"))
        })
    }

    fn note_boot(&self, host: &str, boot: &str) {
        let mut boots = lock(&self.boots);
        match boots.insert(host.to_string(), boot.to_string()) {
            Some(old) if old != boot => eprintln!(
                "wasmkernel-server: the sandbox host {host} has a new boot id {boot} (was {old})"
            ),
            _ => {}
        }
    }
}

fn on(at: &Place, name: &str, kept: bool) -> On {
    On {
        at: at.into(),
        name: name.to_string(),
        kept,
    }
}

impl Machines for RemoteMachines {
    fn boot_id(&self, host: &str) -> Result<String, ServiceError> {
        let call = HostCall { host: host.into() };
        let a: BootAnswer = self.json(host, "boot_id", None, &call, CALL_TIME)?;
        Ok(a.boot_id)
    }

    /// The first host by name: every create goes there in Phase 1.
    fn new_host(&self) -> String {
        self.hosts.keys().next().cloned().unwrap_or_default()
    }

    fn hosts(&self) -> Vec<String> {
        self.hosts.keys().cloned().collect()
    }

    fn synced(&self, host: &str, boot_id: &str) -> Result<(), ServiceError> {
        let call = SyncedCall {
            host: host.into(),
            boot_id: boot_id.into(),
        };
        let _: Empty = self.json(host, "synced", None, &call, CALL_TIME)?;
        Ok(())
    }

    fn start(&self, at: &Place, name: &str) -> Result<Started, ServiceError> {
        let owner = Owner::of(at);
        let call = on(at, name, false);
        let a: StartAnswer = self.json(&at.host, "start", owner, &call, BASE_BUILD_TIME)?;
        Ok(match a.started {
            StartedWire::Fresh => Started::Fresh,
            StartedWire::Leftover => Started::Leftover,
        })
    }

    fn run(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        req: RunRequest,
        limit: Duration,
    ) -> Result<RunResult, ServiceError> {
        let call = RunCall {
            on: on(at, name, kept),
            req: RunRequestWire::from(&req),
            limit,
        };
        let owner = Owner::of(at);
        let time = limit.saturating_add(RUN_MARGIN);
        let a: RunResultWire = self.json(&at.host, "run", owner, &call, time)?;
        a.decode()
    }

    fn write_file(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        bytes: &[u8],
    ) -> Result<(), ServiceError> {
        let call = OnPath {
            on: on(at, name, kept),
            path: path.to_string(),
        };
        let sent = Sent::Raw(internal::ascii_json(&call), bytes);
        let owner = Owner::of(at);
        self.send(&at.host, "write_file", owner, sent, CALL_TIME)?;
        Ok(())
    }

    fn read_file(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
    ) -> Result<Vec<u8>, ServiceError> {
        let call = OnPath {
            on: on(at, name, kept),
            path: path.to_string(),
        };
        let body = serde_json::to_vec(&call)
            .map_err(|e| ServiceError::Internal(format!("a call did not serialize: {e}")))?;
        let owner = Owner::of(at);
        let answer = self.send(&at.host, "read_file", owner, Sent::Json(body), CALL_TIME)?;
        Ok(answer.body)
    }

    fn fork(&self, at: &Place, name: &str, kept: bool, child: &str) -> Result<(), ServiceError> {
        let call = ForkCall {
            on: on(at, name, kept),
            child: child.to_string(),
        };
        let owner = Owner::of(at);
        let _: Empty = self.json(&at.host, "fork", owner, &call, BASE_BUILD_TIME)?;
        Ok(())
    }

    fn save(&self, at: &Place, name: &str, kept: bool) -> Result<u64, ServiceError> {
        let owner = Owner::of(at);
        let call = on(at, name, kept);
        let a: BytesAnswer = self.json(&at.host, "save", owner, &call, BASE_BUILD_TIME)?;
        Ok(a.bytes)
    }

    /// The call's own timeout bounds the exchange in the guest; this one also covers the hop.
    fn http(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        call: HttpCall,
    ) -> Result<HttpAnswer, ServiceError> {
        let time = call.timeout.saturating_add(HTTP_MARGIN);
        let wire = HttpCallWire::new(on(at, name, kept), &call);
        let owner = Owner::of(at);
        let a: HttpAnswerWire = self.json(&at.host, "http", owner, &wire, time)?;
        a.decode()
    }

    fn put_archive(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        tar: &[u8],
        as_root: bool,
        limit: Duration,
    ) -> Result<(u32, u64), ServiceError> {
        let call = PutArchiveCall {
            on: on(at, name, kept),
            path: path.to_string(),
            as_root,
            limit,
        };
        let sent = Sent::Raw(internal::ascii_json(&call), tar);
        let owner = Owner::of(at);
        let time = limit.saturating_add(ARCHIVE_MARGIN);
        let answer = self.send(&at.host, "put_archive", owner, sent, time)?;
        let a: UnpackAnswer = serde_json::from_slice(&answer.body).map_err(|e| {
            ServiceError::Internal(format!(
                "the sandbox host {} gave a bad answer: {e}",
                at.host
            ))
        })?;
        Ok((a.files, a.bytes))
    }

    fn get_archive(
        &self,
        at: &Place,
        name: &str,
        kept: bool,
        path: &str,
        limit: Duration,
    ) -> Result<(Vec<u8>, u32), ServiceError> {
        let call = GetArchiveCall {
            on: on(at, name, kept),
            path: path.to_string(),
            limit,
        };
        let body = serde_json::to_vec(&call)
            .map_err(|e| ServiceError::Internal(format!("a call did not serialize: {e}")))?;
        let owner = Owner::of(at);
        let time = limit.saturating_add(ARCHIVE_MARGIN);
        let answer = self.send(&at.host, "get_archive", owner, Sent::Json(body), time)?;
        let entries = answer.entries.ok_or_else(|| {
            ServiceError::Internal(format!(
                "the sandbox host {} sent a tar without {ENTRIES_HEADER}",
                at.host
            ))
        })?;
        Ok((answer.body, entries))
    }

    fn end(&self, at: &Place, name: &str) -> Result<(), ServiceError> {
        let owner = Owner::of(at);
        let call = on(at, name, false);
        let _: Empty = self.json(&at.host, "end", owner, &call, CALL_TIME)?;
        Ok(())
    }

    /// A host that does not answer has every name `Suspended` (logged); so has a new process
    /// before its sync, where nothing runs yet.
    fn states(&self, at: &Place, names: &[String]) -> Vec<StateView> {
        let call = StatesCall {
            at: at.into(),
            names: names.to_vec(),
        };
        let owner = Owner::of(at);
        let answered: Result<StatesAnswer, _> =
            self.json(&at.host, "states", owner, &call, CALL_TIME);
        match answered {
            Ok(a) if a.states.len() == names.len() => {
                return a.states.into_iter().map(StateView::from).collect();
            }
            Ok(a) => eprintln!(
                "wasmkernel-server: warning: the sandbox host {} gave {} states for {} names; \
                 each is shown suspended",
                at.host,
                a.states.len(),
                names.len()
            ),
            Err(ServiceError::NewBoot(_)) => {}
            Err(e) => eprintln!(
                "wasmkernel-server: warning: the sandbox host {} gave no states: {e:?}; each is \
                 shown suspended",
                at.host
            ),
        }
        vec![StateView::Suspended; names.len()]
    }

    fn kept_bytes(&self, at: &Place, name: &str) -> Result<u64, ServiceError> {
        let owner = Owner::of(at);
        let call = on(at, name, false);
        let a: BytesAnswer = self.json(&at.host, "kept_bytes", owner, &call, CALL_TIME)?;
        Ok(a.bytes)
    }

    fn set_egress(
        &self,
        host: &str,
        owner_key: &str,
        network: Network,
        hosts: &[String],
    ) -> Result<(), ServiceError> {
        let call = SetEgressCall {
            owner_key: owner_key.to_string(),
            network,
            hosts: hosts.to_vec(),
        };
        let owner = Owner {
            key: owner_key,
            plan: None,
        };
        let _: Empty = self.json(host, "set_egress", Some(owner), &call, CALL_TIME)?;
        Ok(())
    }

    /// The hosts close their own idle profiles.
    fn close_idle(&self, _older_than: Duration) {}

    /// A router stop leaves the hosts' sandboxes running; each host saves its own at its stop.
    fn save_running_kept(&self, _kept: &[(Place, String)]) {}

    fn shutdown(&self) {}
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::profiles::{CpuEngine, ProfileKey};
    use std::io::{Read, Write};

    /// The head of the one request that `call` sends to a host that answers 500.
    fn head_of(call: impl FnOnce(&RemoteMachines)) -> String {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let taken = std::thread::spawn(move || {
            let (mut s, _) = listener.accept().unwrap();
            let (mut head, mut byte) = (Vec::new(), [0u8]);
            while !head.ends_with(b"\r\n\r\n") {
                s.read_exact(&mut byte).unwrap();
                head.push(byte[0]);
            }
            let answer = "HTTP/1.1 500 Internal Server Error\r\ncontent-length: 0\r\n\r\n";
            s.write_all(answer.as_bytes()).unwrap();
            String::from_utf8(head).unwrap().to_lowercase()
        });
        call(&RemoteMachines::new(
            BTreeMap::from([("h".into(), url)]),
            "s".into(),
        ));
        taken.join().unwrap()
    }

    #[test]
    fn a_call_on_an_entry_names_its_plan_and_a_list_names_none() {
        let mut at = Place {
            host: "h".into(),
            profile: ProfileKey {
                template: "minimal".into(),
                cpus: 2,
                memory_mib: 512,
                disk_mib: 1024,
                kernel_set: "q".into(),
                cpu_engine: CpuEngine::Default,
            },
            owner_key: "acct:env".into(),
            plan: "dev".into(),
        };
        let head = head_of(|r| drop(r.kept_bytes(&at, "k")));
        assert!(
            head.contains("\r\nx-wasmkernel-account: acct\r\n"),
            "{head}"
        );
        assert!(head.contains("\r\nx-wasmkernel-plan: dev\r\n"), "{head}");
        let head = head_of(|r| drop(r.set_egress("h", "acct:env", Network::Open, &[])));
        assert!(
            head.contains("\r\nx-wasmkernel-account: acct\r\n"),
            "{head}"
        );
        assert!(!head.contains("x-wasmkernel-plan"), "{head}");
        // A plan id that a header cannot carry is left out.
        at.plan = "a\nb".into();
        let head = head_of(|r| drop(r.kept_bytes(&at, "k")));
        assert!(!head.contains("x-wasmkernel-plan"), "{head}");
    }
}
