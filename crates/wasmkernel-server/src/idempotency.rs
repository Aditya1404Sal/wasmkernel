// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Answers kept per (scope, `Idempotency-Key`), so a call a client repeats (a retry, or a replay
//! after the client crashed) gets the first answer and never runs twice. The scope is the
//! caller's owner key: one per (account, environment), the account id alone in `default`.
//!
//! One file per entry under `<state_dir>/idempotency/`, named by its scope's tag (the first 32
//! hex digits of the SHA-256 of `scope`), `-` and the SHA-256 hex of `scope + "\n" + key` (a key
//! never names a path), so `forget_scope` finds a scope's entries by name. An entry stored
//! before the tag, under the second part alone, is still read. The file is JSON:
//! `{"request_sha256", "status", "content_type", "body_b64", "stored_at"}`, written to a
//! temporary file, synced and renamed. An entry older than 24 hours is dropped when read, and a
//! sweep of the folder runs when a new answer is stored. A key whose first request is still
//! running in this process is in `inflight`: later requests wait on its `Notify`, then look at
//! the stored answer again. The map's lock is never held across the sandbox call.
//!
//! Before that request runs, its marker `<name>.running` (`{"request_sha256", "started_at"}`)
//! is written the same way, and its end removes it. A process that ends during the call, by a
//! crash or a kill, leaves the marker while the call may go on in a sandboxes pod: the next
//! `Store::start` stores the key's answer as `409 busy`, so a retry never runs it again.

use std::collections::HashMap;
use std::fs;
use std::io::Write;
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tokio::sync::Notify;

use crate::b64;

const MAX_AGE: Duration = Duration::from_secs(24 * 3600);
/// Hex digits of a scope's tag.
const SCOPE_TAG_LEN: usize = 32;
/// The least time between two sweeps of the folder.
const SWEEP_EVERY: Duration = Duration::from_secs(600);
/// The end of a request's marker's name.
const MARK_SUFFIX: &str = ".running";
/// The stored answer of a request that a process left running when it ended.
pub const ROUTER_RESTARTED: &str = "the router restarted during this call; it may have run";

/// An answer: what a replay sends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Answer {
    pub status: u16,
    pub content_type: Option<String>,
    pub body: Vec<u8>,
}

impl Answer {
    /// A retry can fix a 500 or a 503, so neither is kept.
    fn keepable(&self) -> bool {
        !matches!(self.status, 500 | 503)
    }
}

/// A request that runs: what its marker holds.
#[derive(Serialize, Deserialize)]
struct Mark {
    request_sha256: String,
    /// Unix seconds.
    started_at: u64,
}

#[derive(Serialize, Deserialize)]
struct File {
    request_sha256: String,
    status: u16,
    content_type: Option<String>,
    body_b64: String,
    /// Unix seconds.
    stored_at: u64,
}

pub enum Begin {
    /// The key has an answer to this request.
    Replay(Answer),
    /// The key has an answer to another request.
    Reused,
    /// First of its key: run the request, then `finish`.
    Run(Guard),
    /// First of its key, but its marker was not written: the request must not run.
    Unmarked(std::io::Error),
}

pub struct Store {
    dir: PathBuf,
    inflight: Mutex<HashMap<String, Arc<Notify>>>,
    last_sweep: AtomicU64,
}

enum Look {
    Wait(Arc<Notify>),
    Done(Begin),
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The first 32 hex digits of the SHA-256 of `scope`: the prefix of its entries' names.
fn scope_tag(scope: &str) -> String {
    let mut tag = hex(&Sha256::digest(scope.as_bytes()));
    tag.truncate(SCOPE_TAG_LEN);
    tag
}

fn unix(t: SystemTime) -> u64 {
    t.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// The SHA-256 of the method, the path with its query and the body.
pub fn request_hash(method: &str, path_and_query: &str, body: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(method.as_bytes());
    h.update(b"\n");
    h.update(path_and_query.as_bytes());
    h.update(b"\n");
    h.update(body);
    hex(&h.finalize())
}

impl Store {
    pub fn new(state_dir: &Path) -> Arc<Store> {
        Arc::new(Store {
            dir: state_dir.join("idempotency"),
            inflight: Mutex::new(HashMap::new()),
            last_sweep: AtomicU64::new(0),
        })
    }

    /// The store of a process that starts: each request that the last one left running (a
    /// marker with no answer) gets the stored answer `409 busy` with `ROUTER_RESTARTED`.
    pub fn start(state_dir: &Path) -> Arc<Store> {
        let store = Store::new(state_dir);
        store.end_left_running();
        store
    }

    fn end_left_running(&self) {
        let Ok(entries) = fs::read_dir(&self.dir) else {
            return;
        };
        let answer = Answer {
            status: 409,
            content_type: Some("application/json".into()),
            body: serde_json::json!({"error": {"kind": "busy", "message": ROUTER_RESTARTED}})
                .to_string()
                .into_bytes(),
        };
        let mut ended = 0;
        for e in entries.flatten() {
            let name = e.file_name();
            let Some(id) = name.to_str().and_then(|n| n.strip_suffix(MARK_SUFFIX)) else {
                continue;
            };
            if id.starts_with('.') {
                continue;
            }
            let mark = fs::read(e.path())
                .ok()
                .and_then(|b| serde_json::from_slice::<Mark>(&b).ok());
            if let Some(mark) = mark
                && self.read(id).is_none()
            {
                if let Err(err) = self.write(id, &mark.request_sha256, &answer, mark.started_at) {
                    eprintln!(
                        "wasmkernel-server: warning: the answer of a call left running was not \
                         stored: {err}; its marker stays for the next start"
                    );
                    continue;
                }
                ended += 1;
            }
            let _ = fs::remove_file(e.path());
        }
        if ended > 0 {
            eprintln!(
                "wasmkernel-server: {ended} call(s) with an Idempotency-Key ran when the last \
                 process ended; each answers 409 busy"
            );
        }
    }

    /// The file name of the entry of (`scope`, `key`).
    fn id(scope: &str, key: &str) -> String {
        let key = hex(&Sha256::digest(format!("{scope}\n{key}").as_bytes()));
        format!("{}-{key}", scope_tag(scope))
    }

    fn path(&self, id: &str) -> PathBuf {
        self.dir.join(id)
    }

    fn mark_path(&self, id: &str) -> PathBuf {
        self.dir.join(format!("{id}{MARK_SUFFIX}"))
    }

    /// Drops every stored answer of `scope`, for an environment that is deleted. One stored
    /// before the tag, or by a request still running, goes when it is 24 hours old.
    pub fn forget_scope(&self, scope: &str) {
        let prefix = format!("{}-", scope_tag(scope));
        let Ok(entries) = fs::read_dir(&self.dir) else {
            return;
        };
        for e in entries.flatten() {
            if e.file_name()
                .to_str()
                .is_some_and(|n| n.starts_with(&prefix))
            {
                let _ = fs::remove_file(e.path());
            }
        }
    }

    /// The stored answer of `id`, with its request hash, also one stored before the tag; None
    /// when absent, unreadable or old.
    fn read(&self, id: &str) -> Option<(String, Answer)> {
        let older = id.get(SCOPE_TAG_LEN + 1..);
        [Some(id), older]
            .into_iter()
            .flatten()
            .find_map(|name| self.read_at(&self.path(name)))
    }

    fn read_at(&self, path: &Path) -> Option<(String, Answer)> {
        let file: File = serde_json::from_slice(&fs::read(path).ok()?).ok()?;
        let age = unix(SystemTime::now()).saturating_sub(file.stored_at);
        let body = b64::decode(&file.body_b64);
        let (Some(body), true) = (body, age < MAX_AGE.as_secs()) else {
            let _ = fs::remove_file(path);
            return None;
        };
        Some((
            file.request_sha256,
            Answer {
                status: file.status,
                content_type: file.content_type,
                body,
            },
        ))
    }

    fn look(self: &Arc<Self>, id: &str, hash: &str) -> Look {
        let mut inflight = self.inflight.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(n) = inflight.get(id) {
            return Look::Wait(n.clone());
        }
        match self.read(id) {
            Some((stored, answer)) if stored == hash => Look::Done(Begin::Replay(answer)),
            Some(_) => Look::Done(Begin::Reused),
            None => {
                let notify = Arc::new(Notify::new());
                inflight.insert(id.to_string(), notify.clone());
                Look::Done(Begin::Run(Guard {
                    store: self.clone(),
                    id: id.to_string(),
                    hash: hash.to_string(),
                    notify,
                }))
            }
        }
    }

    fn pending(&self, id: &str, notify: &Arc<Notify>) -> bool {
        let inflight = self.inflight.lock().unwrap_or_else(|e| e.into_inner());
        inflight.get(id).is_some_and(|n| Arc::ptr_eq(n, notify))
    }

    /// What the key stands for now. A key in flight waits for the first request to end, then
    /// looks again: a stored answer replays, and an unstored end (a 500, or a request that was
    /// dropped) lets this request run.
    pub async fn begin(self: &Arc<Self>, scope: &str, key: &str, hash: &str) -> Begin {
        let id = Self::id(scope, key);
        loop {
            match self.look(&id, hash) {
                Look::Done(Begin::Run(guard)) => return guard.marked().await,
                Look::Done(b) => return b,
                Look::Wait(notify) => {
                    let wake = notify.notified();
                    tokio::pin!(wake);
                    wake.as_mut().enable();
                    // The first request may have ended between `look` and `enable`.
                    if self.pending(&id, &notify) {
                        wake.await;
                    }
                }
            }
        }
    }

    fn store(&self, id: &str, hash: &str, answer: &Answer) -> std::io::Result<()> {
        self.write(id, hash, answer, unix(SystemTime::now()))?;
        self.sweep();
        Ok(())
    }

    /// The answer of `id` on disk, as of `stored_at`.
    fn write(&self, id: &str, hash: &str, answer: &Answer, stored_at: u64) -> std::io::Result<()> {
        let file = File {
            request_sha256: hash.to_string(),
            status: answer.status,
            content_type: answer.content_type.clone(),
            body_b64: b64::encode(&answer.body),
            stored_at,
        };
        self.put(id, &self.path(id), &file)
    }

    /// The marker of `id`'s request, synced before the request runs.
    fn mark(&self, id: &str, hash: &str) -> std::io::Result<()> {
        let mark = Mark {
            request_sha256: hash.to_string(),
            started_at: unix(SystemTime::now()),
        };
        self.put(id, &self.mark_path(id), &mark)
    }

    fn unmark(&self, id: &str) {
        match fs::remove_file(self.mark_path(id)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                eprintln!("wasmkernel-server: warning: an idempotency marker stays: {e}");
            }
            _ => {}
        }
    }

    /// `value` as JSON at `path`, through a temporary file of `id` that is synced and renamed.
    fn put(&self, id: &str, path: &Path, value: &impl Serialize) -> std::io::Result<()> {
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&self.dir)?;
        static N: AtomicU64 = AtomicU64::new(0);
        let tmp = self.dir.join(format!(
            ".{id}.{}.{}.tmp",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        let written = (|| {
            let mut f = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(&tmp)?;
            f.write_all(&serde_json::to_vec(value).map_err(std::io::Error::other)?)?;
            f.sync_all()?;
            fs::rename(&tmp, path)
        })();
        if written.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        written
    }

    /// Drops the files older than 24 hours, at most once every ten minutes.
    fn sweep(&self) {
        let now = unix(SystemTime::now());
        let last = self.last_sweep.load(Ordering::Relaxed);
        if now.saturating_sub(last) < SWEEP_EVERY.as_secs()
            || self
                .last_sweep
                .compare_exchange(last, now, Ordering::Relaxed, Ordering::Relaxed)
                .is_err()
        {
            return;
        }
        let Ok(entries) = fs::read_dir(&self.dir) else {
            return;
        };
        for e in entries.flatten() {
            let old = e
                .metadata()
                .and_then(|m| m.modified())
                .ok()
                .is_some_and(|t| unix(t) + MAX_AGE.as_secs() < now);
            if old {
                let _ = fs::remove_file(e.path());
            }
        }
    }
}

/// The right to run the first request of a key. Dropping it, finished or not, lets the waiters
/// go on; only `finish` removes its marker, so a request that never finished leaves it for the
/// next start.
pub struct Guard {
    store: Arc<Store>,
    id: String,
    hash: String,
    notify: Arc<Notify>,
}

impl Guard {
    /// `Run` once the marker is on disk, else `Unmarked`, the key released.
    async fn marked(self) -> Begin {
        let (store, id, hash) = (self.store.clone(), self.id.clone(), self.hash.clone());
        match tokio::task::spawn_blocking(move || store.mark(&id, &hash)).await {
            Ok(Ok(())) => Begin::Run(self),
            Ok(Err(e)) => Begin::Unmarked(e),
            Err(e) => Begin::Unmarked(std::io::Error::other(e.to_string())),
        }
    }

    /// Keeps `answer` (unless a retry could fix it), removes the marker and releases the
    /// waiters, who then replay it. An answer that was not stored leaves the marker.
    pub async fn finish(self, answer: &Answer) {
        let store = self.store.clone();
        let (id, hash, answer) = (self.id.clone(), self.hash.clone(), answer.clone());
        let ended = tokio::task::spawn_blocking(move || {
            if answer.keepable() {
                store.store(&id, &hash, &answer)?;
            }
            store.unmark(&id);
            Ok::<(), std::io::Error>(())
        });
        match ended.await {
            Ok(Ok(())) => {}
            Ok(Err(e)) => eprintln!("wasmkernel-server: idempotency entry not stored: {e}"),
            Err(e) => eprintln!("wasmkernel-server: idempotency entry not stored: {e}"),
        }
    }
}

impl Drop for Guard {
    fn drop(&mut self) {
        let mut inflight = self
            .store
            .inflight
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        inflight.remove(&self.id);
        self.notify.notify_waiters();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dir(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("wks-idem-{}-{tag}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    fn answer(status: u16) -> Answer {
        Answer {
            status,
            content_type: Some("application/json".into()),
            body: b"{}".to_vec(),
        }
    }

    #[tokio::test]
    async fn a_500_is_not_stored_and_a_waiter_then_runs() {
        let d = dir("500");
        let store = Store::new(&d);
        let Begin::Run(first) = store.begin("a", "k", "h").await else {
            panic!("first must run");
        };
        let waiter = {
            let store = store.clone();
            tokio::spawn(async move { store.begin("a", "k", "h").await })
        };
        tokio::task::yield_now().await;
        first.finish(&answer(500)).await;
        let Begin::Run(second) = waiter.await.unwrap() else {
            panic!("the waiter must run after an unstored end");
        };
        second.finish(&answer(201)).await;
        assert!(matches!(store.begin("a", "k", "h").await, Begin::Replay(a) if a.status == 201));
        assert!(matches!(store.begin("a", "k", "x").await, Begin::Reused));
        assert!(matches!(store.begin("b", "k", "x").await, Begin::Run(_)));
        let _ = fs::remove_dir_all(d);
    }

    #[tokio::test]
    async fn a_503_is_not_stored_and_a_panic_releases_the_key() {
        let d = dir("503");
        let store = Store::new(&d);
        let Begin::Run(g) = store.begin("a", "k", "h").await else {
            panic!()
        };
        g.finish(&answer(503)).await;
        let Begin::Run(g) = store.begin("a", "k", "h").await else {
            panic!("a 503 is not stored")
        };
        // A panic in the task that holds the guard is not a cancellation: the key is released.
        let task = tokio::spawn(async move {
            let _g = g;
            panic!("the request task failed");
        });
        assert!(task.await.is_err());
        assert!(matches!(store.begin("a", "k", "h").await, Begin::Run(_)));
        let _ = fs::remove_dir_all(d);
    }

    #[tokio::test]
    async fn the_waiter_replays_the_stored_answer() {
        let d = dir("wait");
        let store = Store::new(&d);
        let Begin::Run(first) = store.begin("a", "k", "h").await else {
            panic!()
        };
        let waiter = {
            let store = store.clone();
            tokio::spawn(async move { store.begin("a", "k", "h").await })
        };
        tokio::time::sleep(Duration::from_millis(50)).await;
        assert!(!waiter.is_finished());
        first.finish(&answer(201)).await;
        assert!(matches!(waiter.await.unwrap(), Begin::Replay(a) if a.status == 201));
        let _ = fs::remove_dir_all(d);
    }

    #[tokio::test]
    async fn forget_scope_drops_the_answers_of_that_scope_only() {
        let d = dir("forget");
        let store = Store::new(&d);
        let stored = [("a:x", "k1"), ("a:x", "k2"), ("a:y", "k1"), ("a", "k1")];
        for (scope, key) in stored {
            let Begin::Run(g) = store.begin(scope, key, "h").await else {
                panic!("{scope} {key} must run");
            };
            g.finish(&answer(201)).await;
        }
        store.forget_scope("a:x");
        for key in ["k1", "k2"] {
            assert!(matches!(store.begin("a:x", key, "h").await, Begin::Run(_)));
        }
        for scope in ["a:y", "a"] {
            let got = store.begin(scope, "k1", "h").await;
            assert!(
                matches!(got, Begin::Replay(a) if a.status == 201),
                "{scope}"
            );
        }
        let _ = fs::remove_dir_all(d);
    }

    #[tokio::test]
    async fn an_answer_stored_under_the_older_name_is_replayed() {
        let d = dir("older");
        let store = Store::new(&d);
        let Begin::Run(g) = store.begin("a:x", "k", "h").await else {
            panic!()
        };
        g.finish(&answer(201)).await;
        // The name before the scope's tag: its second part alone.
        let id = Store::id("a:x", "k");
        let older = &id[SCOPE_TAG_LEN + 1..];
        assert_eq!(older.len(), 64);
        fs::rename(store.path(&id), store.path(older)).unwrap();
        let got = store.begin("a:x", "k", "h").await;
        assert!(matches!(got, Begin::Replay(a) if a.status == 201));
        let _ = fs::remove_dir_all(d);
    }

    /// The names of the markers in `d`'s store.
    fn marks(d: &Path) -> Vec<String> {
        let names = fs::read_dir(d.join("idempotency")).unwrap().flatten();
        let names = names.map(|e| e.file_name().into_string().unwrap());
        names.filter(|n| n.ends_with(MARK_SUFFIX)).collect()
    }

    #[tokio::test]
    async fn a_request_left_running_answers_409_at_the_next_start() {
        let d = dir("left");
        let store = Store::new(&d);
        let Begin::Run(g) = store.begin("a", "k", "h").await else {
            panic!("first must run");
        };
        assert_eq!(marks(&d), [format!("{}{MARK_SUFFIX}", Store::id("a", "k"))]);
        // The process ends during the request: neither `finish` nor the guard's drop runs.
        std::mem::forget(g);
        let started = Store::start(&d);
        let Begin::Replay(a) = started.begin("a", "k", "h").await else {
            panic!("no stored answer");
        };
        assert_eq!(a.status, 409);
        let body: serde_json::Value = serde_json::from_slice(&a.body).unwrap();
        let want = serde_json::json!({"error": {"kind": "busy", "message": ROUTER_RESTARTED}});
        assert_eq!(body, want);
        assert!(matches!(started.begin("a", "k", "x").await, Begin::Reused));
        // A finished request leaves no marker, also one whose answer is not kept.
        for (key, status) in [("k2", 201), ("k3", 503)] {
            let Begin::Run(g) = started.begin("a", key, "h").await else {
                panic!("{key} must run");
            };
            g.finish(&answer(status)).await;
        }
        assert!(marks(&d).is_empty(), "{:?}", marks(&d));
        // A marker beside its answer (an end between the two writes) leaves the answer.
        started.mark(&Store::id("a", "k2"), "h").unwrap();
        drop(started);
        let again = Store::start(&d);
        assert!(marks(&d).is_empty(), "{:?}", marks(&d));
        let got = again.begin("a", "k2", "h").await;
        assert!(matches!(got, Begin::Replay(a) if a.status == 201));
        assert!(matches!(again.begin("a", "k", "h").await, Begin::Replay(a) if a.status == 409));
        let _ = fs::remove_dir_all(d);
    }

    #[tokio::test]
    async fn a_request_whose_marker_cannot_be_written_does_not_run() {
        let d = dir("unmarked");
        fs::write(d.join("idempotency"), "a file, not a folder").unwrap();
        let store = Store::new(&d);
        assert!(matches!(
            store.begin("a", "k", "h").await,
            Begin::Unmarked(_)
        ));
        // The key is not held: the next request tries again.
        assert!(matches!(
            store.begin("a", "k", "h").await,
            Begin::Unmarked(_)
        ));
        let _ = fs::remove_dir_all(d);
    }

    #[tokio::test]
    async fn the_sweep_drops_old_files() {
        let d = dir("sweep");
        let store = Store::new(&d);
        fs::create_dir_all(d.join("idempotency")).unwrap();
        let old = d.join("idempotency").join("old");
        fs::write(&old, "x").unwrap();
        let day = SystemTime::now() - Duration::from_secs(25 * 3600);
        fs::File::options()
            .write(true)
            .open(&old)
            .unwrap()
            .set_modified(day)
            .unwrap();
        let Begin::Run(g) = store.begin("a", "k", "h").await else {
            panic!()
        };
        g.finish(&answer(200)).await;
        assert!(!old.exists());
        let _ = fs::remove_dir_all(d);
    }
}
