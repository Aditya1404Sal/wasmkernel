// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Each environment's extra hosts and network, as its latest call gave them. The egress policy
//! decides later, with no request in flight, so the service sends them to the machines' egress
//! table by owner key.
//! `<state_dir>/hosts.json` keeps them across restarts; every change is written through a
//! temporary file, a sync and a rename.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};

use serde::{Deserialize, Serialize};

use crate::caller::Caller;
use crate::config::{Network, Plan, ServerConfig};
use crate::registry::write_atomic;

/// A host cut because the plan allows fewer.
pub const OVER_CAP: &str = "over-cap";
/// An IP address, a `*`, an empty name, or one that is not a host name.
pub const NOT_A_HOST_NAME: &str = "not-a-host-name";
const FILE: &str = "hosts.json";
const VERSION: u32 = 1;
const MAX_NAME_LEN: usize = 253;
const MAX_LABEL_LEN: usize = 63;

/// A host of the caller's list that is not in force, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CutHost {
    /// As the caller gave it.
    pub host: String,
    pub reason: &'static str,
}

/// What an `update` did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Updated {
    /// In the caller's order.
    pub cut: Vec<CutHost>,
    /// The stored entry changed; only then is the file written.
    pub changed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Stored {
    network: Network,
    hosts: Vec<String>,
}

#[derive(Serialize)]
struct FileOut<'a> {
    version: u32,
    environments: &'a BTreeMap<String, Stored>,
}

#[derive(Deserialize)]
struct FileIn {
    version: u32,
    environments: BTreeMap<String, Stored>,
}

struct State {
    lists: BTreeMap<String, Stored>,
    /// Bumped by each change; the file holds `written` of them.
    changes: u64,
}

struct Inner {
    path: PathBuf,
    state: Mutex<State>,
    /// Held while the file is written, so one write runs at a time.
    written: Mutex<u64>,
}

/// The stored lists by owner key.
#[derive(Clone)]
pub struct HostLists {
    inner: Arc<Inner>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

impl HostLists {
    /// The lists in `<state_dir>/hosts.json`; none there is none stored. A file that cannot be
    /// read is logged and left out: each environment stores its own again on its next call.
    pub fn load(state_dir: &Path) -> HostLists {
        let path = state_dir.join(FILE);
        let lists = read(&path).unwrap_or_else(|why| {
            eprintln!(
                "wasmkernel-server: warning: the host lists {} are unusable ({why}); each \
                 environment gets its hosts again on its next call",
                path.display()
            );
            BTreeMap::new()
        });
        HostLists {
            inner: Arc::new(Inner {
                path,
                state: Mutex::new(State { lists, changes: 0 }),
                written: Mutex::new(0),
            }),
        }
    }

    /// Stores what `plan` lets the caller have (`effective`) under its owner key; the file is
    /// written only when that entry changes.
    pub fn update(&self, caller: &Caller, plan: &Plan) -> Updated {
        let (network, hosts, cut) = effective(caller, plan);
        let entry = Stored { network, hosts };
        let changed = {
            let mut state = lock(&self.inner.state);
            let key = caller.owner_key();
            let changed = state.lists.get(&key) != Some(&entry);
            if changed {
                state.lists.insert(key, entry);
                state.changes += 1;
            }
            changed
        };
        if changed {
            self.persist();
        }
        Updated { cut, changed }
    }

    /// The stored network and hosts of `owner_key`.
    pub fn get(&self, owner_key: &str) -> Option<(Network, Vec<String>)> {
        let state = lock(&self.inner.state);
        let s = state.lists.get(owner_key)?;
        Some((s.network, s.hosts.clone()))
    }

    /// What the egress tables start with: every stored entry, and each key-mode account's TOML
    /// list and plan where it has none stored.
    pub fn in_force(&self, cfg: &ServerConfig) -> Vec<(String, Network, Vec<String>)> {
        let state = lock(&self.inner.state);
        let stored = state
            .lists
            .iter()
            .map(|(owner_key, s)| (owner_key.clone(), s.network, s.hosts.clone()));
        let unstored = cfg
            .accounts
            .iter()
            .filter(|a| !state.lists.contains_key(&a.id));
        let toml = unstored.filter_map(|a| {
            let (network, hosts, _) = effective(&Caller::from_account(a, cfg), cfg.plan_of(a)?);
            Some((a.id.clone(), network, hosts))
        });
        stored.chain(toml).collect()
    }

    /// Drops the entry of `owner_key`, for an environment that is deleted.
    pub fn forget(&self, owner_key: &str) {
        let removed = {
            let mut state = lock(&self.inner.state);
            let removed = state.lists.remove(owner_key).is_some();
            if removed {
                state.changes += 1;
            }
            removed
        };
        if removed {
            self.persist();
        }
    }

    /// Writes the lists unless a later write has them, without the state lock, which each call
    /// reads. A failed write is logged; the next change writes them all.
    fn persist(&self) {
        let inner = &self.inner;
        let mut written = lock(&inner.written);
        let (changes, bytes) = {
            let state = lock(&inner.state);
            if *written >= state.changes {
                return;
            }
            let file = FileOut {
                version: VERSION,
                environments: &state.lists,
            };
            (state.changes, serde_json::to_vec_pretty(&file))
        };
        let written_now = bytes
            .map_err(io::Error::from)
            .and_then(|bytes| write_atomic(&inner.path, &bytes));
        match written_now {
            Ok(()) => *written = changes,
            Err(e) => eprintln!(
                "wasmkernel-server: warning: cannot write {}: {e}",
                inner.path.display()
            ),
        }
    }
}

/// The file's lists; a missing file has none.
fn read(path: &Path) -> Result<BTreeMap<String, Stored>, String> {
    let bytes = match fs::read(path) {
        Ok(b) => b,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(BTreeMap::new()),
        Err(e) => return Err(e.to_string()),
    };
    let file: FileIn = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    if file.version != VERSION {
        return Err(format!("version {} is not {VERSION}", file.version));
    }
    Ok(file.environments)
}

/// What `plan` lets `caller` have: `open` only when both say so (D1), the first `max_hosts`
/// distinct host names lowercased, without one trailing dot, and the rest of its list as cut.
pub(crate) fn effective(caller: &Caller, plan: &Plan) -> (Network, Vec<String>, Vec<CutHost>) {
    let network = match (plan.network, caller.network) {
        (Network::Open, Network::Open) => Network::Open,
        _ => Network::Mirrors,
    };
    let cap = plan.max_hosts as usize;
    let (mut hosts, mut cut) = (Vec::new(), Vec::new());
    for given in &caller.hosts {
        let reason = match host_name(given) {
            None => NOT_A_HOST_NAME,
            Some(name) if hosts.contains(&name) => continue,
            Some(_) if hosts.len() >= cap => OVER_CAP,
            Some(name) => {
                hosts.push(name);
                continue;
            }
        };
        cut.push(CutHost {
            host: given.clone(),
            reason,
        });
    }
    (network, hosts, cut)
}

/// `given` lowercased in ASCII without one trailing dot, if a host name: at most 253 bytes, labels
/// of 1 to 63 of `[a-z0-9-]` with no `-` at an end, the last starting with a letter (no top-level
/// domain starts otherwise, and a resolver reads `127.1` or `2130706433` as an address).
fn host_name(given: &str) -> Option<String> {
    let lower = given.to_ascii_lowercase();
    let name = lower.strip_suffix('.').unwrap_or(&lower);
    let label_ok = |l: &str| {
        (1..=MAX_LABEL_LEN).contains(&l.len())
            && l.bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
            && !l.starts_with('-')
            && !l.ends_with('-')
    };
    let last = name.rsplit('.').next().unwrap_or_default();
    let ok = name.len() <= MAX_NAME_LEN
        && name.split('.').all(label_ok)
        && last.starts_with(|c: char| c.is_ascii_lowercase());
    ok.then(|| name.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::ServerConfig;
    use std::thread;

    struct Tmp(PathBuf);

    impl Tmp {
        fn new(tag: &str) -> Tmp {
            let d = std::env::temp_dir().join(format!("wks-hosts-{}-{tag}", std::process::id()));
            let _ = fs::remove_dir_all(&d);
            fs::create_dir_all(&d).unwrap();
            Tmp(d)
        }

        fn file(&self) -> PathBuf {
            self.0.join("hosts.json")
        }
    }

    impl Drop for Tmp {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn plan(network: Network, max_hosts: u32) -> Plan {
        let cfg = ServerConfig::parse(include_str!("../config.example.toml")).unwrap();
        Plan {
            network,
            max_hosts,
            ..cfg.plans["dev"].clone()
        }
    }

    fn dev() -> Plan {
        plan(Network::Mirrors, 16)
    }

    fn caller(environment: &str, network: Network, hosts: &[&str]) -> Caller {
        Caller {
            account: "test-a".into(),
            environment: environment.into(),
            plan: "dev".into(),
            network,
            hosts: hosts.iter().map(|h| h.to_string()).collect(),
        }
    }

    fn in_x(hosts: &[&str]) -> Caller {
        caller("x", Network::Mirrors, hosts)
    }

    fn cut(host: &str, reason: &'static str) -> CutHost {
        CutHost {
            host: host.into(),
            reason,
        }
    }

    fn names(hosts: &[&str]) -> Vec<String> {
        hosts.iter().map(|h| h.to_string()).collect()
    }

    #[test]
    fn hosts_are_lowercased_and_lose_a_trailing_dot() {
        let tmp = Tmp::new("lower");
        let lists = HostLists::load(&tmp.0);
        let given = [
            "Example.COM.",
            "api.example.org",
            "API.Example.org.",
            "xn--bcher-kva.example",
        ];
        let up = lists.update(&in_x(&given), &dev());
        assert_eq!(
            up,
            Updated {
                cut: vec![],
                changed: true
            }
        );
        let kept = names(&["example.com", "api.example.org", "xn--bcher-kva.example"]);
        assert_eq!(lists.get("test-a:x"), Some((Network::Mirrors, kept)));
        // One dot goes, not two.
        let up = lists.update(&in_x(&["example.com.."]), &dev());
        assert_eq!(up.cut, [cut("example.com..", NOT_A_HOST_NAME)]);
        assert_eq!(lists.get("test-a:x"), Some((Network::Mirrors, vec![])));
    }

    #[test]
    fn over_the_cap_is_cut_with_over_cap() {
        let tmp = Tmp::new("cap");
        let lists = HostLists::load(&tmp.0);
        // A bad name takes no place; a repeat takes none and is not cut, as it is in force.
        let given = [
            "a.example",
            "*",
            "b.example",
            "A.example.",
            "c.example",
            "d.example",
        ];
        let up = lists.update(&in_x(&given), &plan(Network::Mirrors, 2));
        assert_eq!(
            up.cut,
            [
                cut("*", NOT_A_HOST_NAME),
                cut("c.example", OVER_CAP),
                cut("d.example", OVER_CAP)
            ]
        );
        let kept = names(&["a.example", "b.example"]);
        assert_eq!(lists.get("test-a:x"), Some((Network::Mirrors, kept)));
        let up = lists.update(&in_x(&["a.example"]), &plan(Network::Mirrors, 0));
        assert_eq!(up.cut, [cut("a.example", OVER_CAP)]);
        assert_eq!(lists.get("test-a:x"), Some((Network::Mirrors, vec![])));
    }

    #[test]
    fn ips_wildcards_and_bad_names_are_cut() {
        let tmp = Tmp::new("bad");
        let lists = HostLists::load(&tmp.0);
        let label_64 = format!("{}.example", "a".repeat(64));
        let over_253 = format!(
            "{}.{}.{}.{}",
            "a".repeat(63),
            "b".repeat(63),
            "c".repeat(63),
            "d".repeat(62)
        );
        assert_eq!(over_253.len(), 254);
        let bad = [
            // Addresses, also as a resolver reads them.
            "1.2.3.4",
            "127.1",
            "2130706433",
            "0x7f000001",
            "0x7f.0.0.1",
            "::1",
            "[::1]",
            "::ffff:10.0.0.1",
            "*",
            "*.example.com",
            "",
            ".",
            "a_b.example",
            "bücher.example",
            // The Kelvin sign lowercases to `k` outside ASCII.
            "\u{212A}.example",
            "a..example",
            ".example",
            "-a.example",
            "a-.example",
            "a.example:443",
            "a example",
            "http://a.example",
            "a.example/",
            label_64.as_str(),
            over_253.as_str(),
        ];
        let up = lists.update(&in_x(&bad), &dev());
        let want: Vec<CutHost> = bad.iter().map(|h| cut(h, NOT_A_HOST_NAME)).collect();
        assert_eq!(up.cut, want);
        assert_eq!(lists.get("test-a:x"), Some((Network::Mirrors, vec![])));

        let longest = format!(
            "{}.{}.{}.{}",
            "a".repeat(63),
            "b".repeat(63),
            "c".repeat(63),
            "d".repeat(61)
        );
        assert_eq!(longest.len(), 253);
        let longest_dot = format!("{longest}.");
        let good = [
            longest_dot.as_str(),
            "a-b.example",
            "1.example",
            "0x7f.example",
            "localhost",
        ];
        let up = lists.update(&in_x(&good), &dev());
        assert_eq!(up.cut, []);
        let kept = names(&[
            &longest,
            "a-b.example",
            "1.example",
            "0x7f.example",
            "localhost",
        ]);
        assert_eq!(lists.get("test-a:x"), Some((Network::Mirrors, kept)));
    }

    #[test]
    fn open_needs_the_plan_and_the_claim() {
        let tmp = Tmp::new("open");
        let lists = HostLists::load(&tmp.0);
        use Network::{Mirrors, Open};
        for (planned, claimed, stored) in [
            (Open, Open, Open),
            (Open, Mirrors, Mirrors),
            (Mirrors, Open, Mirrors),
            (Mirrors, Mirrors, Mirrors),
        ] {
            lists.update(&caller("x", claimed, &[]), &plan(planned, 16));
            assert_eq!(
                lists.get("test-a:x"),
                Some((stored, vec![])),
                "plan {planned:?}, claim {claimed:?}"
            );
        }
    }

    #[test]
    fn a_call_that_changes_nothing_writes_nothing() {
        let tmp = Tmp::new("unchanged");
        let lists = HostLists::load(&tmp.0);
        let x = in_x(&["a.example"]);
        assert!(lists.update(&x, &dev()).changed);
        assert!(tmp.file().is_file());
        fs::remove_file(tmp.file()).unwrap();
        // The same list, also as given another way: no write.
        assert!(!lists.update(&x, &dev()).changed);
        assert!(!lists.update(&in_x(&["A.example."]), &dev()).changed);
        assert!(!tmp.file().exists());
        // A token that drops its hosts: the stored list follows it.
        assert!(lists.update(&in_x(&[]), &dev()).changed);
        assert_eq!(lists.get("test-a:x"), Some((Network::Mirrors, vec![])));
        let back = HostLists::load(&tmp.0);
        assert_eq!(back.get("test-a:x"), Some((Network::Mirrors, vec![])));
        // So does a network the plan no longer grants.
        let open = caller("x", Network::Open, &[]);
        assert!(lists.update(&open, &plan(Network::Open, 16)).changed);
        assert!(lists.update(&open, &dev()).changed);
        assert_eq!(lists.get("test-a:x"), Some((Network::Mirrors, vec![])));
    }

    #[test]
    fn the_lists_survive_a_restart_and_forget_drops_one() {
        let tmp = Tmp::new("restart");
        let lists = HostLists::load(&tmp.0);
        lists.update(&in_x(&["a.example"]), &dev());
        lists.update(&caller("y", Network::Mirrors, &["b.example"]), &dev());
        let back = HostLists::load(&tmp.0);
        let a = Some((Network::Mirrors, names(&["a.example"])));
        let b = Some((Network::Mirrors, names(&["b.example"])));
        assert_eq!(
            (back.get("test-a:x"), back.get("test-a:y")),
            (a.clone(), b.clone())
        );
        assert_eq!(back.get("test-a"), None);

        back.forget("test-a:x");
        assert_eq!(back.get("test-a:x"), None);
        let again = HostLists::load(&tmp.0);
        assert_eq!((again.get("test-a:x"), again.get("test-a:y")), (None, b));
        // Forgetting none writes nothing.
        fs::remove_file(tmp.file()).unwrap();
        again.forget("test-a:nope");
        assert!(!tmp.file().exists());
        // No temporary file is left.
        let left: Vec<_> = fs::read_dir(&tmp.0)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert!(left.is_empty(), "{left:?}");
    }

    #[test]
    fn concurrent_updates_lose_nothing() {
        let tmp = Tmp::new("concurrent");
        let lists = HostLists::load(&tmp.0);
        thread::scope(|s| {
            for i in 0..16 {
                let lists = lists.clone();
                s.spawn(move || {
                    let env = format!("e{i}");
                    for round in 0..5 {
                        let host = format!("h{i}-{round}.example");
                        lists.update(&caller(&env, Network::Mirrors, &[&host]), &dev());
                    }
                });
            }
        });
        let back = HostLists::load(&tmp.0);
        for i in 0..16 {
            let want = Some((Network::Mirrors, vec![format!("h{i}-4.example")]));
            assert_eq!(back.get(&format!("test-a:e{i}")), want, "e{i}");
        }
        let left: Vec<_> = fs::read_dir(&tmp.0)
            .unwrap()
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert_eq!(left, ["hosts.json"]);
    }

    #[test]
    fn an_unusable_file_starts_empty() {
        let tmp = Tmp::new("unusable");
        fs::write(tmp.file(), b"{ not json").unwrap();
        let lists = HostLists::load(&tmp.0);
        assert_eq!(lists.get("test-a:x"), None);
        // The next change writes a file that loads.
        lists.update(&in_x(&["a.example"]), &dev());
        let back = HostLists::load(&tmp.0);
        let a = Some((Network::Mirrors, names(&["a.example"])));
        assert_eq!(back.get("test-a:x"), a);
    }
}
