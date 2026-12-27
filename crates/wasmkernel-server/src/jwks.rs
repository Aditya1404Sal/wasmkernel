// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The keys tokens are checked with: the Ed25519 keys (`OKP`) of a JWKS, by `kid`. A file is
//! read at start; a URL is fetched at start and every 5 minutes on a thread of its own. A `kid`
//! it does not have makes one reload, at most one in 30 s; a reload that fails keeps the keys.

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, RwLock, Weak};
use std::time::{Duration, Instant};

use serde::Deserialize;

use crate::b64;
use crate::config::JwksSource;

/// A URL's keys are fetched again after this.
const REFRESH_EVERY: Duration = Duration::from_secs(5 * 60);
/// The least time between two reloads for a `kid` that is not loaded.
const RELOAD_GAP: Duration = Duration::from_secs(30);
/// A fetch, from the connect to the last byte: the longest a request waits for a reload.
const FETCH_TIMEOUT: Duration = Duration::from_secs(5);
/// A JWKS holds a few keys; a larger answer is not one.
const MAX_JWKS_BYTES: u64 = 1 << 20;

/// An Ed25519 public key.
pub type PublicKey = [u8; 32];

pub struct Jwks {
    inner: Arc<Inner>,
}

enum Source {
    File(PathBuf),
    Url(String, ureq::Agent),
}

struct Inner {
    source: Source,
    /// The source as the config names it, for the log.
    name: String,
    keys: RwLock<HashMap<String, PublicKey>>,
    /// When the last reload for an unknown `kid` ran; held during one, so a burst waits for it.
    unknown_reload: Mutex<Option<Instant>>,
    reloads: AtomicU64,
}

#[derive(Deserialize)]
struct Doc {
    keys: Vec<Jwk>,
}

#[derive(Deserialize)]
struct Jwk {
    kty: Option<String>,
    crv: Option<String>,
    kid: Option<String>,
    x: Option<String>,
    alg: Option<String>,
    #[serde(rename = "use")]
    use_: Option<String>,
}

impl Jwks {
    /// The keys of `source` now: an error when they cannot be read or none is Ed25519.
    pub fn load(source: &JwksSource) -> Result<Jwks, String> {
        let name = source.to_string();
        let source = match source {
            JwksSource::File(path) => Source::File(path.clone()),
            JwksSource::Url(url) => Source::Url(url.clone(), agent()),
        };
        let inner = Inner {
            source,
            name,
            keys: RwLock::new(HashMap::new()),
            unknown_reload: Mutex::new(None),
            reloads: AtomicU64::new(0),
        };
        let keys = inner.fetch().and_then(|text| parse(&text))?;
        if keys.is_empty() {
            return Err(format!("{} has no Ed25519 signing key", inner.name));
        }
        *inner.keys.write().unwrap_or_else(|e| e.into_inner()) = keys;
        let inner = Arc::new(inner);
        if let Source::Url(..) = inner.source {
            let weak = Arc::downgrade(&inner);
            std::thread::Builder::new()
                .name("jwks-refresh".into())
                .spawn(move || refresh(weak))
                .map_err(|e| format!("no jwks refresh thread: {e}"))?;
        }
        Ok(Jwks { inner })
    }

    /// The key of `kid`. One not loaded makes a reload unless one ran in the last 30 s; a
    /// call that waited for another's reload looks again first.
    pub fn key(&self, kid: &str) -> Option<PublicKey> {
        if let Some(key) = self.inner.get(kid) {
            return Some(key);
        }
        let mut last = self
            .inner
            .unknown_reload
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(key) = self.inner.get(kid) {
            return Some(key);
        }
        if last.is_some_and(|at| at.elapsed() < RELOAD_GAP) {
            return None;
        }
        *last = Some(Instant::now());
        self.inner.reload();
        self.inner.get(kid)
    }

    /// The reloads since the start, for tests.
    #[doc(hidden)]
    pub fn reloads(&self) -> u64 {
        self.inner.reloads.load(Ordering::Relaxed)
    }
}

/// No redirect: the URL is the configured one, and a redirect could leave https.
fn agent() -> ureq::Agent {
    ureq::Agent::config_builder()
        .timeout_global(Some(FETCH_TIMEOUT))
        .max_redirects(0)
        .build()
        .into()
}

fn refresh(inner: Weak<Inner>) {
    loop {
        std::thread::sleep(REFRESH_EVERY);
        let Some(inner) = inner.upgrade() else {
            return;
        };
        inner.reload();
    }
}

impl Inner {
    fn get(&self, kid: &str) -> Option<PublicKey> {
        let keys = self.keys.read().unwrap_or_else(|e| e.into_inner());
        keys.get(kid).copied()
    }

    fn fetch(&self) -> Result<String, String> {
        match &self.source {
            Source::File(path) => std::fs::read_to_string(path)
                .map_err(|e| format!("cannot read {}: {e}", path.display())),
            Source::Url(url, agent) => {
                let resp = agent
                    .get(url)
                    .call()
                    .map_err(|e| format!("GET {url}: {e}"))?;
                if !resp.status().is_success() {
                    return Err(format!("GET {url}: status {}", resp.status().as_u16()));
                }
                resp.into_body()
                    .into_with_config()
                    .limit(MAX_JWKS_BYTES)
                    .read_to_string()
                    .map_err(|e| format!("GET {url}: {e}"))
            }
        }
    }

    /// A key set that parses replaces the keys, also one without an Ed25519 key: a key Golem
    /// took out is out. A read or parse that fails keeps them.
    fn reload(&self) {
        self.reloads.fetch_add(1, Ordering::Relaxed);
        match self.fetch().and_then(|text| parse(&text)) {
            Ok(keys) => {
                if keys.is_empty() {
                    eprintln!(
                        "wasmkernel-server: warning: the jwks {} has no Ed25519 signing key: no \
                         token passes",
                        self.name
                    );
                }
                *self.keys.write().unwrap_or_else(|e| e.into_inner()) = keys;
            }
            Err(e) => eprintln!(
                "wasmkernel-server: warning: the jwks reload failed, the keys stay as they were: \
                 {e}"
            ),
        }
    }
}

/// The Ed25519 signing keys of a JWKS by `kid`. Other key types are left out; a bad Ed25519 key
/// is left out and logged, and a `kid` on two keys is left out, so neither one is guessed.
fn parse(text: &str) -> Result<HashMap<String, PublicKey>, String> {
    let doc: Doc = serde_json::from_str(text).map_err(|e| format!("not a jwks: {e}"))?;
    let mut keys = HashMap::new();
    let mut twice = HashSet::new();
    for k in doc.keys {
        let ed25519 = k.kty.as_deref() == Some("OKP") && k.crv.as_deref() == Some("Ed25519");
        let signs = k.use_.as_deref().is_none_or(|u| u == "sig")
            && k.alg.as_deref().is_none_or(|a| a == "EdDSA");
        if !ed25519 || !signs {
            continue;
        }
        let Some(kid) = k.kid.filter(|kid| !kid.is_empty()) else {
            eprintln!("wasmkernel-server: warning: a jwks key has no kid: left out");
            continue;
        };
        let x = k.x.as_deref().and_then(b64::decode_url);
        let Some(x) = x.and_then(|x| PublicKey::try_from(x).ok()) else {
            eprintln!(
                "wasmkernel-server: warning: the jwks key {kid}: x is not 32 bytes of base64url: \
                 left out"
            );
            continue;
        };
        if keys.insert(kid.clone(), x).is_some() {
            twice.insert(kid);
        }
    }
    for kid in twice {
        keys.remove(&kid);
        eprintln!("wasmkernel-server: warning: two jwks keys have the kid {kid}: both left out");
    }
    Ok(keys)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testsigner::Signer;
    use serde_json::{Value, json};
    use std::fs;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::path::Path;

    struct Tmp(PathBuf);

    impl Tmp {
        fn new(tag: &str) -> Tmp {
            let d = std::env::temp_dir().join(format!("wks-jwks-{}-{tag}", std::process::id()));
            let _ = fs::remove_dir_all(&d);
            fs::create_dir_all(&d).unwrap();
            Tmp(d)
        }

        fn file(&self) -> PathBuf {
            self.0.join("jwks.json")
        }
    }

    impl Drop for Tmp {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn write(path: &Path, keys: &[Value]) {
        fs::write(path, json!({"keys": keys}).to_string()).unwrap();
    }

    #[test]
    fn only_ed25519_signing_keys_are_kept() {
        let s = Signer::generate();
        let good = s.jwk();
        let with = |field: &str, v: Value| {
            let mut k = good.clone();
            k[field] = v;
            k["kid"] = json!(format!("{field}-{}", k[field]));
            k
        };
        let short = b64::encode_url(&[7; 31]);
        let mut no_kid = good.clone();
        no_kid.as_object_mut().unwrap().remove("kid");
        let doc = json!({"keys": [
            good,
            {"kty": "RSA", "kid": "rsa", "n": "AQAB", "e": "AQAB"},
            with("crv", json!("X25519")),
            with("kty", json!("EC")),
            with("use", json!("enc")),
            with("alg", json!("ES256")),
            with("x", json!(short)),
            with("x", json!(format!("{}=", s.jwk()["x"].as_str().unwrap()))),
            no_kid,
        ]});
        let keys = parse(&doc.to_string()).unwrap();
        let kids: Vec<&String> = keys.keys().collect();
        assert_eq!(kids, [&s.kid()]);
        assert_eq!(keys[&s.kid()], s.public_key());
        // `use` and `alg` may be left out.
        let mut bare = s.jwk();
        bare.as_object_mut().unwrap().remove("use");
        bare.as_object_mut().unwrap().remove("alg");
        assert_eq!(
            parse(&json!({"keys": [bare]}).to_string()).unwrap().len(),
            1
        );
    }

    #[test]
    fn a_kid_on_two_keys_is_left_out() {
        let (a, b) = (Signer::generate(), Signer::generate());
        let mut b_as_a = b.jwk();
        b_as_a["kid"] = json!(a.kid());
        let c = Signer::generate();
        let keys = parse(&json!({"keys": [a.jwk(), b_as_a, c.jwk()]}).to_string()).unwrap();
        assert_eq!(keys.len(), 1);
        assert!(keys.contains_key(&c.kid()));
    }

    #[test]
    fn a_start_needs_a_jwks_with_an_ed25519_key() {
        let t = Tmp::new("start");
        let file = JwksSource::File(t.file());
        let e = Jwks::load(&file).err().unwrap();
        assert!(e.starts_with("cannot read "), "{e}");
        for text in ["", "{}", "not json", "{\"keys\": {}}"] {
            fs::write(t.file(), text).unwrap();
            let e = Jwks::load(&file).err().unwrap();
            assert!(e.starts_with("not a jwks: "), "{text}: {e}");
        }
        fs::write(t.file(), r#"{"keys": [{"kty": "RSA", "kid": "r"}]}"#).unwrap();
        let e = Jwks::load(&file).err().unwrap();
        assert!(e.ends_with("has no Ed25519 signing key"), "{e}");
        let s = Signer::generate();
        write(&t.file(), &[s.jwk()]);
        let jwks = Jwks::load(&file).unwrap();
        assert_eq!(jwks.key(&s.kid()), Some(s.public_key()));
        assert_eq!(jwks.reloads(), 0);
    }

    #[test]
    fn callers_that_wait_for_a_reload_share_it() {
        let t = Tmp::new("burst");
        let (a, b) = (Signer::generate(), Signer::generate());
        write(&t.file(), &[a.jwk()]);
        let jwks = Arc::new(Jwks::load(&JwksSource::File(t.file())).unwrap());
        write(&t.file(), &[a.jwk(), b.jwk()]);
        let found: Vec<Option<PublicKey>> = std::thread::scope(|s| {
            let all: Vec<_> = (0..8).map(|_| s.spawn(|| jwks.key(&b.kid()))).collect();
            all.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert!(
            found.iter().all(|k| *k == Some(b.public_key())),
            "{found:?}"
        );
        assert_eq!(jwks.reloads(), 1);
        // Within 30 s an unknown kid reloads no more.
        assert_eq!(jwks.key("not-there"), None);
        assert_eq!(jwks.reloads(), 1);
    }

    #[test]
    fn a_failed_reload_keeps_the_keys_and_a_new_set_replaces_them() {
        let t = Tmp::new("reload");
        let (a, b) = (Signer::generate(), Signer::generate());
        write(&t.file(), &[a.jwk()]);
        let jwks = Jwks::load(&JwksSource::File(t.file())).unwrap();
        fs::write(t.file(), "{\"keys\": [").unwrap();
        jwks.inner.reload();
        assert_eq!(jwks.inner.get(&a.kid()), Some(a.public_key()));
        fs::remove_file(t.file()).unwrap();
        jwks.inner.reload();
        assert_eq!(jwks.inner.get(&a.kid()), Some(a.public_key()));
        // Golem took a's key out: it no longer passes.
        write(&t.file(), &[b.jwk()]);
        jwks.inner.reload();
        assert_eq!(jwks.inner.get(&a.kid()), None);
        assert_eq!(jwks.inner.get(&b.kid()), Some(b.public_key()));
        write(&t.file(), &[]);
        jwks.inner.reload();
        assert_eq!(jwks.inner.get(&b.kid()), None);
        assert_eq!(jwks.reloads(), 4);
    }

    /// A server on 127.0.0.1 that answers each connection with the next of `answers`; `None`
    /// reads the request and never answers.
    fn serve(answers: Vec<Option<(u16, String)>>) -> String {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/jwks.json", listener.local_addr().unwrap());
        std::thread::spawn(move || {
            let mut held = Vec::new();
            for answer in answers {
                let Ok((mut conn, _)) = listener.accept() else {
                    return;
                };
                let mut buf = [0u8; 4096];
                let _ = conn.read(&mut buf);
                match answer {
                    Some((status, body)) => {
                        let head = format!(
                            "HTTP/1.1 {status} X\r\ncontent-length: {}\r\nconnection: close\r\n\r\n",
                            body.len()
                        );
                        let _ = conn.write_all(head.as_bytes());
                        let _ = conn.write_all(body.as_bytes());
                    }
                    None => held.push(conn),
                }
            }
            std::thread::sleep(Duration::from_secs(20));
        });
        url
    }

    #[test]
    fn a_url_is_fetched_and_a_failed_or_slow_fetch_keeps_the_keys() {
        let (a, b) = (Signer::generate(), Signer::generate());
        let url = serve(vec![
            Some((200, a.jwks())),
            Some((500, b.jwks())),
            None,
            Some((200, b.jwks())),
        ]);
        let jwks = Jwks::load(&JwksSource::Url(url)).unwrap();
        assert_eq!(jwks.key(&a.kid()), Some(a.public_key()));
        // A 500, then no answer: a's key stays, and the slow fetch ends at its timeout.
        jwks.inner.reload();
        let started = Instant::now();
        jwks.inner.reload();
        let waited = started.elapsed();
        assert!(
            waited >= FETCH_TIMEOUT - Duration::from_millis(100),
            "{waited:?}"
        );
        assert!(
            waited < FETCH_TIMEOUT + Duration::from_secs(2),
            "{waited:?}"
        );
        assert_eq!(jwks.inner.get(&a.kid()), Some(a.public_key()));
        assert_eq!(jwks.inner.get(&b.kid()), None);
        jwks.inner.reload();
        assert_eq!(jwks.inner.get(&b.kid()), Some(b.public_key()));
        assert_eq!(jwks.inner.get(&a.kid()), None);
    }
}
