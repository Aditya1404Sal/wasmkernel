// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Lifetimes on the real kernel with a clock moved by hand: expiry, restarts, shutdown, caps and
//! usage records. Each test has its own folder.

use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant, UNIX_EPOCH};

use serde_json::Value;
use wasmkernel_server::caller::Caller;
use wasmkernel_server::clock::{Clock, ManualClock};
use wasmkernel_server::config::{Network, ServerConfig};
use wasmkernel_server::egress::Refusals;
use wasmkernel_server::egress_table::EgressTable;
use wasmkernel_server::guest_http::HttpCall;
use wasmkernel_server::lifetime;
use wasmkernel_server::profiles::{Bases, CpuEngine, ProfileKey, Profiles};
use wasmkernel_server::service::{RunRequest, Service, ServiceError};
use wasmkernel_server::settings::Requested;
use wasmkernel_server::usage;

/// 2025-12-17T19:33:20Z: the day's usage file is `2025-12-17.jsonl`.
const T0: u64 = 1_766_000_000;
/// S2's offline HTTP server, from BusyBox alone, detached so it outlives the run that starts it.
const WEB: &str = r#"setsid nc -lk -p 8080 -e sh -c 'while read -r l && [ -n "${l%?}" ]; do :; done; printf "HTTP/1.0 200 OK\r\nContent-Length: 3\r\n\r\nok\n"' >/dev/null 2>&1 < /dev/null &"#;

/// A fresh folder (mode 0700), removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new() -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-life-{}-{n}", std::process::id()));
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

struct Life {
    cfg: ServerConfig,
    clock: Arc<ManualClock>,
    dir: TempDir,
}

impl Life {
    fn start(&self) -> Service {
        Service::start(self.cfg.clone(), self.clock.clone())
    }

    /// The key-mode caller of the account: its `default` environment.
    fn account(&self, id: &str) -> Caller {
        let found = self.cfg.accounts.iter().find(|a| a.id == id);
        Caller::from_account(found.unwrap(), &self.cfg)
    }

    fn state_dir(&self) -> &Path {
        &self.cfg.state_dir
    }

    fn advance(&self, secs: u64) {
        self.clock.advance(Duration::from_secs(secs));
    }

    /// The profile of a default create.
    fn default_key(&self) -> ProfileKey {
        ProfileKey {
            template: "minimal".into(),
            cpus: 2,
            memory_mib: 512,
            disk_mib: 1024,
            kernel_set: self.cfg.kernel_set.clone(),
            cpu_engine: CpuEngine::Default,
        }
    }

    fn registry(&self) -> Vec<Value> {
        self.registry_file()["sandboxes"]
            .as_array()
            .unwrap()
            .clone()
    }

    fn registry_file(&self) -> Value {
        let text = fs::read_to_string(self.state_dir().join("registry.json")).unwrap();
        serde_json::from_str(&text).unwrap()
    }
}

/// The example config with the test kernel set and a `state_dir` in a new folder, on a clock
/// at `T0`; None after the skip line when `WASMKERNEL_TEST_SET` is not set.
fn life() -> Option<Life> {
    let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") else {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return None;
    };
    let dir = TempDir::new();
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut cfg = ServerConfig::load(&example).unwrap();
    cfg.state_dir = dir.0.join("state");
    cfg.kernel_sets
        .insert(cfg.kernel_set.clone(), PathBuf::from(set));
    let clock = Arc::new(ManualClock::new(UNIX_EPOCH + Duration::from_secs(T0)));
    Some(Life { cfg, clock, dir })
}

fn named(name: &str) -> Requested {
    Requested {
        name: Some(name.into()),
        ..Default::default()
    }
}

fn kept(name: &str) -> Requested {
    Requested {
        keep: true,
        ..named(name)
    }
}

fn cmd(script: &str) -> RunRequest {
    RunRequest {
        script: script.into(),
        ..Default::default()
    }
}

/// Every file under `dir` whose name is `<name>.` and more: what the library keeps of a sandbox.
fn files_of(dir: &Path, name: &str) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let Ok(entries) = fs::read_dir(dir) else {
        return found;
    };
    for e in entries.flatten() {
        let path = e.path();
        if e.file_type().is_ok_and(|t| t.is_dir()) {
            found.extend(files_of(&path, name));
        } else if e
            .file_name()
            .to_string_lossy()
            .starts_with(&format!("{name}."))
        {
            found.push(path);
        }
    }
    found
}

fn not_found<T: std::fmt::Debug>(r: Result<T, ServiceError>) {
    assert!(matches!(r, Err(ServiceError::NotFound(_))), "{r:?}");
}

#[test]
fn a_temporary_sandbox_goes_after_its_idle_time() {
    let Some(mut l) = life() else { return };
    l.cfg.plans.get_mut("dev").unwrap().max_age_secs = 120;
    let svc = l.start();
    let a = l.account("test-a");
    let one_minute = |name: &str| Requested {
        idle_minutes: Some(1),
        ..named(name)
    };
    let t = svc.create(&a, one_minute("t")).unwrap();
    assert_eq!(t.idle_minutes, 1);
    let live = l.state_dir().join("profiles");
    assert!(!files_of(&live, "t").is_empty(), "no live disk of t");

    l.advance(59);
    lifetime::sweep(&svc);
    assert_eq!(svc.show(&a, "t").unwrap().name, "t");
    l.advance(2);
    lifetime::sweep(&svc);
    not_found(svc.show(&a, "t"));
    assert_eq!(files_of(l.state_dir(), "t"), Vec::<PathBuf>::new());
    assert!(l.registry().iter().all(|e| e["name"] != "t"));

    // Used every 50 s, a sandbox still goes at the plan's age (120 s here).
    svc.create(&a, one_minute("u")).unwrap();
    for _ in 0..2 {
        l.advance(50);
        svc.run(&a, "u", cmd("true")).unwrap();
        lifetime::sweep(&svc);
        assert_eq!(svc.show(&a, "u").unwrap().name, "u");
    }
    l.advance(21);
    lifetime::sweep(&svc);
    not_found(svc.show(&a, "u"));
}

#[test]
fn an_http_call_is_a_use_of_its_sandbox() {
    let Some(mut l) = life() else { return };
    l.cfg.plans.get_mut("dev").unwrap().max_age_secs = 600;
    let svc = l.start();
    let a = l.account("test-a");
    let req = Requested {
        idle_minutes: Some(1),
        ..named("web")
    };
    svc.create(&a, req).unwrap();
    svc.run(&a, "web", cmd(WEB)).unwrap();
    // The port, waited for at T0: the clock moves only by hand.
    let until = Instant::now() + Duration::from_secs(10);
    let first = loop {
        match svc.http(&a, "web", HttpCall::default()) {
            Err(ServiceError::NothingListens(_)) if Instant::now() < until => {
                thread::sleep(Duration::from_millis(200));
            }
            other => break other,
        }
    };
    assert_eq!(first.unwrap().status, 200);

    // Only http calls use it now: at T0 + 100 s it would have gone without them.
    for _ in 0..2 {
        l.advance(50);
        assert_eq!(
            svc.http(&a, "web", HttpCall::default()).unwrap().status,
            200
        );
        lifetime::sweep(&svc);
        assert_eq!(svc.show(&a, "web").unwrap().name, "web");
    }
    l.advance(50);
    lifetime::sweep(&svc);
    assert_eq!(svc.show(&a, "web").unwrap().name, "web");
    l.advance(11);
    lifetime::sweep(&svc);
    not_found(svc.show(&a, "web"));
}

#[test]
fn a_base_build_is_not_idle_time() {
    let Some(l) = life() else { return };
    let svc = l.start();
    let a = l.account("test-a");
    let req = Requested {
        idle_minutes: Some(1),
        ..named("t")
    };
    // The clock runs fast while the first create builds the base.
    let done = AtomicBool::new(false);
    let created = thread::scope(|s| {
        s.spawn(|| {
            while !done.load(Ordering::SeqCst) {
                l.advance(5);
                thread::sleep(Duration::from_millis(5));
            }
        });
        let created = svc.create(&a, req);
        done.store(true, Ordering::SeqCst);
        created
    });
    let t = created.unwrap();
    assert!(
        l.clock.now().duration_since(t.created_at).unwrap() < Duration::from_secs(60),
        "created at {:?}, now {:?}",
        t.created_at,
        l.clock.now()
    );
    lifetime::sweep(&svc);
    assert_eq!(svc.show(&a, "t").unwrap().name, "t");
}

#[test]
fn a_profile_in_use_is_not_closed() {
    let Some(l) = life() else { return };
    let svc = l.start();
    let a = l.account("test-a");
    // Ten idle minutes pass again and again while the first create builds the base.
    let done = AtomicBool::new(false);
    let created = thread::scope(|s| {
        s.spawn(|| {
            while !done.load(Ordering::SeqCst) {
                l.advance(601);
                svc.local()
                    .unwrap()
                    .profiles()
                    .close_idle(Duration::from_secs(600));
                thread::sleep(Duration::from_millis(5));
            }
        });
        let created = svc.create(&a, kept("k"));
        done.store(true, Ordering::SeqCst);
        created
    });
    assert_eq!(created.unwrap().name, "k");
    let out = svc.run(&a, "k", cmd("echo up")).unwrap();
    assert_eq!(out.stdout, b"up\n");
}

#[test]
fn profiles_refuse_an_owner_after_shutdown() {
    let Some(l) = life() else { return };
    let profiles = Profiles::new(
        Arc::new(l.cfg.clone()),
        Bases::Own,
        Refusals::new(),
        EgressTable::new(),
        l.clock.clone(),
    );
    let key = l.default_key();
    profiles.owner(&key, "test-a").unwrap();
    profiles.shutdown();
    assert!(profiles.peek(&key, "test-a").is_none());
    let e = profiles.owner(&key, "test-a").unwrap_err();
    assert!(
        matches!(&e, ServiceError::ServerFull(m) if m.contains("shutting down")),
        "{e:?}"
    );
    assert!(profiles.peek(&key, "test-a").is_none());
}

#[test]
fn restart_drops_temporaries_and_keeps_kept() {
    let Some(l) = life() else { return };
    let a = l.account("test-a");
    let svc = l.start();
    svc.create(&a, named("t")).unwrap();
    svc.create(&a, named("k")).unwrap();
    let n = svc.write_file(&a, "k", "/root/f", b"kept\n".to_vec());
    assert_eq!(n.unwrap(), 5);
    svc.keep(&a, "k").unwrap();
    // Gone without a shutdown, as in a crash.
    drop(svc);
    // A saved state of `t`, as an idle suspend leaves one.
    let planter = Profiles::new(
        Arc::new(l.cfg.clone()),
        Bases::Own,
        Refusals::new(),
        EgressTable::new(),
        l.clock.clone(),
    );
    let sb = planter.owner(&l.default_key(), "test-a").unwrap();
    sb.open("t").unwrap().save().unwrap();
    drop(sb);
    planter.shutdown();
    assert!(!files_of(l.state_dir(), "t").is_empty());

    let svc = l.start();
    not_found(svc.show(&a, "t"));
    not_found(svc.run(&a, "t", cmd("true")));
    assert_eq!(files_of(l.state_dir(), "t"), Vec::<PathBuf>::new());
    let names: Vec<_> = l.registry().iter().map(|e| e["name"].clone()).collect();
    assert_eq!(names, ["k"]);
    assert_eq!(svc.read_file(&a, "k", "/root/f").unwrap(), b"kept\n");
    let list = svc.list(&a).unwrap();
    let shown: Vec<(&str, bool)> = list.iter().map(|v| (v.name.as_str(), v.keep)).collect();
    assert_eq!(shown, [("k", true)]);
}

#[test]
fn shutdown_saves_live_kept_sandboxes() {
    let Some(l) = life() else { return };
    let a = l.account("test-a");
    let svc = l.start();
    svc.create(&a, kept("k")).unwrap();
    let n = svc.write_file(&a, "k", "/root/late", b"after the keep\n".to_vec());
    assert_eq!(n.unwrap(), 15);
    svc.shutdown();
    let e = svc.create(&a, named("late")).unwrap_err();
    assert!(matches!(e, ServiceError::ServerFull(_)), "{e:?}");
    drop(svc);

    let svc = l.start();
    // The view reads the registry and the files: it opens no profile.
    let view = svc.account_view(&a).unwrap();
    assert_eq!((view.usage.kept, view.usage.live), (1, 0), "{view:?}");
    assert!(view.usage.kept_bytes > 0, "{view:?}");
    assert!(
        svc.local()
            .unwrap()
            .profiles()
            .peek(&l.default_key(), "test-a")
            .is_none()
    );
    let back = svc.read_file(&a, "k", "/root/late").unwrap();
    assert_eq!(back, b"after the keep\n");
    let view = svc.account_view(&a).unwrap();
    assert_eq!((view.usage.kept, view.usage.live), (1, 1), "{view:?}");
    assert_eq!(view.usage.cpus, 2);
}

#[test]
fn keep_over_the_kept_cap_is_a_quota_error_with_numbers() {
    let Some(mut l) = life() else { return };
    l.cfg.plans.get_mut("dev").unwrap().max_kept = 1;
    let mut tiny = l.cfg.plans["dev"].clone();
    tiny.max_kept = 5;
    tiny.max_kept_bytes = 1000;
    l.cfg.plans.insert("tiny".into(), tiny);
    l.cfg.accounts[1].plan = "tiny".into();
    let (a, b) = (l.account("test-a"), l.account("test-b"));
    let svc = l.start();

    // Count: one kept sandbox for test-a.
    svc.create(&a, named("a1")).unwrap();
    assert!(svc.keep(&a, "a1").unwrap() > 0);
    // Keeping a kept one again is a checkpoint, not one more.
    assert!(svc.keep(&a, "a1").unwrap() > 0);
    svc.create(&a, named("a2")).unwrap();
    let e = svc.keep(&a, "a2").unwrap_err();
    let count = "the account would have 2 kept sandboxes, over the plan's cap of 1";
    assert_eq!(e, ServiceError::Quota(count.into()));
    assert!(!svc.show(&a, "a2").unwrap().keep);
    let e = svc.create(&a, kept("a3")).unwrap_err();
    assert_eq!(e, ServiceError::Quota(count.into()));
    not_found(svc.show(&a, "a3"));

    // Bytes: test-b may keep 1000 bytes, and a saved sandbox takes more.
    svc.create(&b, named("b1")).unwrap();
    let e = svc.keep(&b, "b1").unwrap_err();
    let ServiceError::Quota(m) = &e else {
        panic!("{e:?}")
    };
    let rest = m
        .strip_prefix("keeping b1 would make the kept sandboxes take ")
        .unwrap_or_else(|| panic!("{m}"));
    let (bytes, cap) = rest.split_once(" bytes, ").unwrap();
    assert!(bytes.parse::<u64>().unwrap() > 1000, "{m}");
    assert_eq!(cap, "over the plan's cap of 1000 bytes");
    let b1 = svc.show(&b, "b1").unwrap();
    assert!(!b1.keep && b1.expires_at.is_some());
    assert_eq!(svc.account_view(&b).unwrap().usage.kept, 0);
    // It still runs as a temporary sandbox.
    assert_eq!(svc.run(&b, "b1", cmd("echo on")).unwrap().stdout, b"on\n");
}

#[test]
fn a_kept_sandbox_keeps_its_kernel_set_after_an_upgrade() {
    let Some(mut l) = life() else { return };
    // Two sets with the files of set Q, copied (clones on APFS); set Q itself is only read.
    let q = l.cfg.kernel_sets[&l.cfg.kernel_set].clone();
    let mut sets = BTreeMap::new();
    for name in ["q1", "q2"] {
        let dir = l.dir.0.join(name);
        fs::create_dir(&dir).unwrap();
        for e in fs::read_dir(&q).unwrap().flatten() {
            if e.file_type().unwrap().is_file() {
                fs::copy(e.path(), dir.join(e.file_name())).unwrap();
            }
        }
        sets.insert(name.to_string(), dir);
    }
    l.cfg.kernel_sets = sets;
    l.cfg.kernel_set = "q1".into();
    let a = l.account("test-a");
    let svc = l.start();
    svc.create(&a, named("k")).unwrap();
    let n = svc.write_file(&a, "k", "/root/f", b"on q1\n".to_vec());
    assert_eq!(n.unwrap(), 6);
    svc.keep(&a, "k").unwrap();
    svc.shutdown();
    drop(svc);

    // The upgrade: new sandboxes use q2; k keeps q1.
    l.cfg.kernel_set = "q2".into();
    let svc = l.start();
    assert_eq!(svc.read_file(&a, "k", "/root/f").unwrap(), b"on q1\n");
    let mut q1 = l.default_key();
    q1.kernel_set = "q1".into();
    assert!(
        svc.local()
            .unwrap()
            .profiles()
            .peek(&q1, "test-a")
            .is_some()
    );
    svc.create(&a, named("n")).unwrap();
    let sets: Vec<(Value, Value)> = l
        .registry()
        .iter()
        .map(|e| (e["name"].clone(), e["profile"]["kernel_set"].clone()))
        .collect();
    assert_eq!(sets, [("k".into(), "q1".into()), ("n".into(), "q2".into())]);
}

#[test]
fn over_the_server_cpus_is_server_full() {
    let Some(mut l) = life() else { return };
    l.cfg.server.max_cpus = 5;
    let mut one = l.cfg.plans["dev"].clone();
    one.max_live = 1;
    l.cfg.plans.insert("one".into(), one);
    l.cfg.accounts[1].plan = "one".into();
    let (a, b) = (l.account("test-a"), l.account("test-b"));
    let svc = l.start();
    svc.create(&a, named("a")).unwrap();
    svc.create(&b, named("b1")).unwrap();
    // Over the account's own cap first.
    let e = svc.create(&b, named("b2")).unwrap_err();
    let live = "the account would have 2 live sandboxes, over the plan's cap of 1";
    assert_eq!(e, ServiceError::Quota(live.into()));
    // Another profile, so the library's own per-profile cap does not stand in.
    let wide = Requested {
        disk_mib: Some(2048),
        ..named("a2")
    };
    let e = svc.create(&a, wide).unwrap_err();
    let full = "the server would promise 6 cpus, over its cap of 5";
    assert_eq!(e, ServiceError::ServerFull(full.into()));
    let e = svc.fork(&a, "a", Some("a3".into())).unwrap_err();
    assert_eq!(e, ServiceError::ServerFull(full.into()));
    // Nothing was started for the refused ones.
    let names = |acct: &Caller| -> Vec<String> {
        svc.list(acct)
            .unwrap()
            .into_iter()
            .map(|v| v.name)
            .collect()
    };
    assert_eq!(
        (names(&a), names(&b)),
        (vec!["a".into()], vec!["b1".into()])
    );
    // A delete frees its cpus.
    svc.delete(&b, "b1").unwrap();
    svc.fork(&a, "a", Some("a3".into())).unwrap();
}

#[test]
fn usage_lines_are_written_for_create_run_and_delete() {
    let Some(l) = life() else { return };
    let a = l.account("test-a");
    let svc = l.start();
    svc.create(&a, named("s")).unwrap();
    svc.run(&a, "s", cmd("true")).unwrap();
    svc.create(&a, kept("k")).unwrap();
    usage::sample(&svc);
    svc.delete(&a, "s").unwrap();

    let file = l.state_dir().join("usage").join("2025-12-17.jsonl");
    let text = fs::read_to_string(&file).unwrap();
    let lines: Vec<Value> = text
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let of = |name: &str| -> Vec<&Value> { lines.iter().filter(|v| v["name"] == name).collect() };
    let events = |name: &str| -> Vec<&str> {
        of(name)
            .iter()
            .map(|v| v["event"].as_str().unwrap())
            .collect()
    };
    assert_eq!(events("s"), ["create", "run", "sample", "delete"], "{text}");
    assert_eq!(events("k"), ["create", "keep", "sample"], "{text}");
    for v in &lines {
        assert_eq!(v["at"], T0, "{v}");
        assert_eq!(v["account"], "test-a", "{v}");
        assert_eq!(
            (&v["cpus"], &v["memory_mib"], &v["disk_mib"]),
            (&2.into(), &512.into(), &1024.into()),
            "{v}"
        );
        let has = |field: &str| v.get(field).is_some();
        assert_eq!(has("duration_ms"), v["event"] == "run", "{v}");
        assert_eq!(
            has("kept_bytes"),
            v["name"] == "k" && v["event"] != "create",
            "{v}"
        );
    }
    assert!(of("s")[1]["duration_ms"].is_u64());
    assert!(of("k")[1]["kept_bytes"].as_u64().unwrap() > 0);
    // The fields in the documented order.
    let first = text.lines().next().unwrap();
    assert!(
        first.starts_with(
            r#"{"at":1766000000,"event":"create","account":"test-a","environment":"default","host":"local","name":"s","#
        ),
        "{first}"
    );
}

#[test]
fn a_kept_sandbox_comes_back_through_run_after_its_profile_closed() {
    let Some(l) = life() else { return };
    let a = l.account("test-a");
    let svc = l.start();
    svc.create(&a, named("k")).unwrap();
    let n = svc.write_file(&a, "k", "/root/f", b"kept\n".to_vec());
    assert_eq!(n.unwrap(), 5);
    svc.keep(&a, "k").unwrap();
    // Its machine ends; with none live, the profile closes once ten idle minutes pass.
    let _ = svc.run(&a, "k", cmd("poweroff -f"));
    let key = l.default_key();
    let end = Instant::now() + Duration::from_secs(20);
    while svc
        .local()
        .unwrap()
        .profiles()
        .peek(&key, "test-a")
        .is_some()
        && Instant::now() < end
    {
        l.advance(601);
        lifetime::sweep(&svc);
        thread::sleep(Duration::from_millis(50));
    }
    assert!(
        svc.local()
            .unwrap()
            .profiles()
            .peek(&key, "test-a")
            .is_none()
    );
    let out = svc.run(&a, "k", cmd("cat /root/f")).unwrap();
    assert_eq!(out.stdout, b"kept\n", "{out:?}");
    assert!(svc.show(&a, "k").unwrap().keep);
}

#[test]
fn a_temporary_that_powers_itself_off_is_not_found_and_its_entry_goes() {
    let Some(l) = life() else { return };
    let a = l.account("test-a");
    let svc = l.start();
    svc.create(&a, named("t")).unwrap();
    // The poweroff's own answer can already be the end; else the next call finds it.
    let e = match svc.run(&a, "t", cmd("poweroff -f")) {
        Err(e) => e,
        Ok(_) => svc.run(&a, "t", cmd("true")).unwrap_err(),
    };
    assert!(
        matches!(&e, ServiceError::NotFound(m) if m.contains("ended")),
        "{e:?}"
    );
    not_found(svc.show(&a, "t"));
    assert!(svc.list(&a).unwrap().is_empty());
    assert!(l.registry().iter().all(|e| e["name"] != "t"));
}

#[test]
fn a_version_1_registry_loads_into_default() {
    let Some(l) = life() else { return };
    let a = l.account("test-a");
    let svc = l.start();
    svc.create(&a, named("k")).unwrap();
    let n = svc.write_file(&a, "k", "/root/f", b"from 0.1\n".to_vec());
    assert_eq!(n.unwrap(), 9);
    svc.keep(&a, "k").unwrap();
    // The saved state is where 0.1.x put it: the owner key of `default` is the account id.
    let save_dir = svc.local().unwrap().profiles().save_dir(&l.default_key());
    let saved = wasmkernel_sandbox::testing::saved_disk(&save_dir, "test-a", "k");
    assert!(saved.is_some(), "no saved state of test-a's k");
    drop(svc);

    // The file as 0.1.x wrote it: version 1, no environment, no host.
    let path = l.state_dir().join("registry.json");
    let mut file = l.registry_file();
    assert_eq!(file["version"], 2);
    file["version"] = 1.into();
    for e in file["sandboxes"].as_array_mut().unwrap() {
        let e = e.as_object_mut().unwrap();
        assert_eq!(e.remove("environment"), Some("default".into()));
        assert_eq!(e.remove("host"), Some("local".into()));
        assert_eq!(e.remove("plan"), Some("dev".into()));
    }
    let v1 = serde_json::to_vec_pretty(&file).unwrap();
    fs::write(&path, &v1).unwrap();

    let svc = l.start();
    let list = svc.list(&a).unwrap();
    let shown: Vec<(&str, bool)> = list.iter().map(|v| (v.name.as_str(), v.keep)).collect();
    assert_eq!(shown, [("k", true)]);
    assert_eq!(svc.read_file(&a, "k", "/root/f").unwrap(), b"from 0.1\n");
    // Nothing changed yet, so the file is as it was; the next change writes version 2.
    assert_eq!(fs::read(&path).unwrap(), v1);
    svc.create(&a, named("n")).unwrap();
    let file = l.registry_file();
    assert_eq!(file["version"], 2);
    let entries: Vec<(&str, &str, &str)> = file["sandboxes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| {
            let field = |k: &str| e[k].as_str().unwrap();
            (field("name"), field("environment"), field("host"))
        })
        .collect();
    assert_eq!(
        entries,
        [("k", "default", "local"), ("n", "default", "local")]
    );
}

#[test]
fn a_token_callers_temporary_sandbox_goes_at_its_plans_age() {
    let Some(mut l) = life() else { return };
    l.cfg.plans.get_mut("dev").unwrap().max_age_secs = 120;
    let svc = l.start();
    // A token's account: no [[accounts]] table names it.
    let c = Caller {
        account: "golem-acct".into(),
        environment: "x".into(),
        plan: "dev".into(),
        network: Network::Mirrors,
        hosts: Vec::new(),
    };
    let t = svc.create(&c, named("t")).unwrap();
    assert_eq!(
        t.expires_at,
        Some(UNIX_EPOCH + Duration::from_secs(T0 + 120))
    );
    assert_eq!(l.registry()[0]["plan"], "dev");

    l.advance(119);
    svc.run(&c, "t", cmd("true")).unwrap();
    lifetime::sweep(&svc);
    assert_eq!(svc.show(&c, "t").unwrap().name, "t");
    // Used a second ago, it still goes at the plan's age, not after its idle time.
    l.advance(2);
    lifetime::sweep(&svc);
    not_found(svc.show(&c, "t"));
    assert!(l.registry().is_empty());
}
