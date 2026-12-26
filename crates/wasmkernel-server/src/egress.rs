// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The network rule each sandbox's guest traffic is checked against, and the log of what it
//! refused. The log lets a later `run` tell an agent which hosts were blocked.

use std::collections::{HashMap, VecDeque};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::SystemTime;

use wasmkernel_sandbox::Egress;

use crate::config::{Network, ServerConfig};

/// Package and source hosts every sandbox may reach on ports 80 and 443. Matched exactly, ignoring case.
pub const MIRRORS: &[&str] = &[
    "dl-cdn.alpinelinux.org",
    "pypi.org",
    "files.pythonhosted.org",
    "registry.npmjs.org",
    "crates.io",
    "index.crates.io",
    "static.crates.io",
    "github.com",
    "codeload.github.com",
    "objects.githubusercontent.com",
    "raw.githubusercontent.com",
];

/// Refusals kept for one sandbox; the oldest are dropped.
const KEPT: usize = 64;

struct Entry {
    host: String,
    port: u16,
    at: SystemTime,
}

type Log = HashMap<(String, String), VecDeque<Entry>>;

/// What each sandbox's policy refused, shared between the policy and the service.
/// Port 0 = the name lookup was refused.
#[derive(Clone, Default)]
pub struct Refusals {
    inner: Arc<Mutex<Log>>,
}

impl Refusals {
    pub fn new() -> Refusals {
        Refusals::default()
    }

    fn lock(&self) -> MutexGuard<'_, Log> {
        self.inner.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Notes a refusal now. A repeat of a `(host, port)` already kept only refreshes its time,
    /// so one `wget` that asks several times takes one place. Only an in-memory push runs under
    /// the lock, because the policy callback must not block.
    pub fn record(&self, owner: &str, sandbox: &str, host: &str, port: u16) {
        let at = SystemTime::now();
        let mut map = self.lock();
        let q = map
            .entry((owner.to_string(), sandbox.to_string()))
            .or_default();
        if let Some(e) = q.iter_mut().find(|e| e.port == port && e.host == host) {
            e.at = at;
            return;
        }
        if q.len() == KEPT {
            q.pop_front();
        }
        q.push_back(Entry {
            host: host.to_string(),
            port,
            at,
        });
    }

    /// The distinct `(host, port)` pairs refused at or after `t`, in first-seen order.
    pub fn since(&self, owner: &str, sandbox: &str, t: SystemTime) -> Vec<(String, u16)> {
        let map = self.lock();
        let Some(q) = map.get(&(owner.to_string(), sandbox.to_string())) else {
            return Vec::new();
        };
        q.iter()
            .filter(|e| e.at >= t)
            .map(|e| (e.host.clone(), e.port))
            .collect()
    }

    pub fn forget(&self, owner: &str, sandbox: &str) {
        self.lock()
            .remove(&(owner.to_string(), sandbox.to_string()));
    }
}

fn is_mirror(host: &str) -> bool {
    MIRRORS.iter().any(|m| m.eq_ignore_ascii_case(host))
}

/// The whole rule. A connection needs port 80 or 443. A DNS lookup (scheme "dns", port 0) is
/// decided by the host alone, by the same rule as a connection: on a `mirrors` plan it reaches
/// the host's resolver only for the mirrors and the account's hosts, so no other name carries
/// data out; on an `open` plan every name is looked up. The owner is the owner key: one without
/// `:` (environment `default`) is the account id. The empty owner (`prepare`), an owner key of
/// another environment and one that matches no account get the mirrors only.
pub fn allows(cfg: &ServerConfig, scheme: &str, host: &str, port: u16, owner: &str) -> bool {
    if scheme != "dns" && port != 80 && port != 443 {
        return false;
    }
    if is_mirror(host) {
        return true;
    }
    if owner.is_empty() || owner.contains(':') {
        return false;
    }
    let Some(account) = cfg.accounts.iter().find(|a| a.id == owner) else {
        return false;
    };
    let open = cfg
        .plan_of(account)
        .is_some_and(|p| p.network == Network::Open);
    open || account.hosts.iter().any(|h| h.eq_ignore_ascii_case(host))
}

/// `allows`, and a refusal is recorded as `(host, port)` under `(owner, sandbox)`.
pub fn decide_and_record(
    cfg: &ServerConfig,
    refusals: &Refusals,
    scheme: &str,
    host: &str,
    port: u16,
    owner: &str,
    sandbox: &str,
) -> bool {
    let ok = allows(cfg, scheme, host, port, owner);
    if !ok {
        refusals.record(owner, sandbox, host, port);
    }
    ok
}

/// The egress for the sandbox `Config`. It runs on the library's `net-policy` threads, so it
/// does no I/O and no lookup.
pub fn policy(cfg: Arc<ServerConfig>, refusals: Refusals) -> Egress {
    Egress::Policy(Arc::new(move |req| {
        decide_and_record(
            &cfg,
            &refusals,
            req.scheme,
            req.host,
            req.port,
            req.owner,
            req.sandbox,
        )
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Network;
    use std::path::Path;
    use std::time::Duration;

    /// The example config plus an account on an `open` plan.
    fn cfg() -> ServerConfig {
        let mut cfg = ServerConfig::load(Path::new(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/config.example.toml"
        )))
        .unwrap();
        let mut wide = cfg.plans["dev"].clone();
        wide.network = Network::Open;
        cfg.plans.insert("wide".into(), wide);
        let mut open = cfg.accounts[1].clone();
        open.id = "test-open".into();
        open.plan = "wide".into();
        cfg.accounts.push(open);
        cfg
    }

    #[test]
    fn mirrors_are_allowed_on_443() {
        let cfg = cfg();
        for m in MIRRORS {
            assert!(allows(&cfg, "https", m, 443, "test-b"), "{m}");
            assert!(allows(&cfg, "http", m, 80, "test-b"), "{m}");
        }
        assert!(allows(&cfg, "https", "PyPI.org", 443, "test-b"));
        assert!(allows(&cfg, "https", "pypi.org", 443, "test-a"));
        assert!(!allows(&cfg, "https", "evil.example", 443, "test-b"));
        assert!(!allows(&cfg, "https", "sub.pypi.org", 443, "test-b"));
    }

    #[test]
    fn port_25_is_refused_on_every_plan() {
        let cfg = cfg();
        for owner in ["test-a", "test-b", "test-open", ""] {
            assert!(!allows(&cfg, "tcp", "pypi.org", 25, owner), "{owner}");
            assert!(!allows(&cfg, "tcp", "example.org", 25, owner), "{owner}");
            assert!(!allows(&cfg, "tcp", "anything.test", 25, owner), "{owner}");
        }
    }

    #[test]
    fn an_account_host_is_allowed_only_for_its_account() {
        let cfg = cfg();
        assert!(allows(&cfg, "https", "example.org", 443, "test-a"));
        assert!(allows(&cfg, "https", "Example.ORG", 80, "test-a"));
        assert!(!allows(&cfg, "https", "example.org", 443, "test-b"));
        assert!(!allows(&cfg, "https", "example.org", 443, ""));
        assert!(!allows(&cfg, "https", "example.org", 443, "nobody"));
        assert!(allows(&cfg, "https", "pypi.org", 443, "nobody"));
        // The owner key of another environment does not name the account's hosts or plan.
        assert!(!allows(&cfg, "https", "example.org", 443, "test-a:x"));
        assert!(!allows(&cfg, "https", "anything.test", 443, "test-open:x"));
        assert!(allows(&cfg, "https", "pypi.org", 443, "test-a:x"));
    }

    #[test]
    fn open_plan_allows_any_host_on_80_and_443() {
        let cfg = cfg();
        assert!(allows(&cfg, "https", "anything.test", 443, "test-open"));
        assert!(allows(&cfg, "http", "anything.test", 80, "test-open"));
        assert!(!allows(&cfg, "tcp", "anything.test", 8080, "test-open"));
        assert!(!allows(&cfg, "https", "anything.test", 443, "test-b"));
    }

    #[test]
    fn prepare_gets_mirrors_only() {
        let cfg = cfg();
        assert!(allows(&cfg, "https", "dl-cdn.alpinelinux.org", 443, ""));
        assert!(!allows(&cfg, "https", "example.org", 443, ""));
        assert!(!allows(&cfg, "https", "anything.test", 443, ""));
    }

    #[test]
    fn prepare_gets_mirrors_only_even_if_an_account_id_is_empty() {
        // parse refuses an empty id, so the account is pushed in directly.
        let mut cfg = cfg();
        let mut blank = cfg.accounts[0].clone();
        blank.id = String::new();
        blank.plan = "wide".into();
        cfg.accounts.push(blank);
        assert!(allows(&cfg, "https", "dl-cdn.alpinelinux.org", 443, ""));
        assert!(!allows(&cfg, "https", "example.org", 443, ""));
        assert!(!allows(&cfg, "https", "anything.test", 443, ""));
        assert!(!allows(&cfg, "dns", "anything.test", 0, ""));
    }

    #[test]
    fn a_dns_lookup_follows_the_host_rule_on_port_0() {
        let cfg = cfg();
        let refusals = Refusals::new();
        let t0 = SystemTime::now() - Duration::from_secs(1);
        let ask = |host: &str, owner: &str| {
            decide_and_record(&cfg, &refusals, "dns", host, 0, owner, "s1")
        };
        assert!(ask("pypi.org", "test-b"));
        assert!(!ask("unknown.test", "test-b"));
        assert!(ask("example.org", "test-a"));
        assert!(!ask("example.org", "test-b"));
        assert!(ask("anything.test", "test-open"));
        assert!(ask("pypi.org", ""));
        assert!(!ask("example.org", ""));
        assert_eq!(
            refusals.since("test-b", "s1", t0),
            [
                ("unknown.test".to_string(), 0),
                ("example.org".to_string(), 0)
            ]
        );
        assert!(refusals.since("test-a", "s1", t0).is_empty());
    }

    #[test]
    fn a_refusal_is_recorded_and_found_by_since() {
        let cfg = cfg();
        let refusals = Refusals::new();
        let before = SystemTime::now() - Duration::from_secs(1);
        assert!(!decide_and_record(
            &cfg,
            &refusals,
            "https",
            "evil.test",
            443,
            "test-b",
            "s1"
        ));
        assert!(!decide_and_record(
            &cfg, &refusals, "tcp", "pypi.org", 25, "test-b", "s1"
        ));
        // A repeat collapses; an allowed request is not recorded.
        assert!(!decide_and_record(
            &cfg,
            &refusals,
            "https",
            "evil.test",
            443,
            "test-b",
            "s1"
        ));
        assert!(decide_and_record(
            &cfg, &refusals, "https", "pypi.org", 443, "test-b", "s1"
        ));
        assert_eq!(
            refusals.since("test-b", "s1", before),
            [("evil.test".to_string(), 443), ("pypi.org".to_string(), 25)]
        );
        // Other sandboxes and owners see nothing; a later time sees nothing.
        assert!(refusals.since("test-b", "s2", before).is_empty());
        assert!(refusals.since("test-a", "s1", before).is_empty());
        let after = SystemTime::now() + Duration::from_secs(1);
        assert!(refusals.since("test-b", "s1", after).is_empty());
        refusals.forget("test-b", "s1");
        assert!(refusals.since("test-b", "s1", before).is_empty());
    }

    #[test]
    fn only_64_refusals_are_kept_per_sandbox_and_the_oldest_go() {
        let refusals = Refusals::new();
        let t0 = SystemTime::now() - Duration::from_secs(1);
        for i in 0..70 {
            refusals.record("a", "s", &format!("h{i}.test"), 443);
        }
        let got = refusals.since("a", "s", t0);
        assert_eq!(got.len(), 64);
        assert_eq!(got[0].0, "h6.test");
        assert_eq!(got[63].0, "h69.test");
    }
}
