// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The service's sandbox operations on the real kernel: each test has its own `state_dir`.

use std::fs;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel_sandbox::{Cmd, Exit, Limits, Opened};
use wasmkernel_server::clock::{ManualClock, SystemClock};
use wasmkernel_server::config::{Account, Network, ServerConfig};
use wasmkernel_server::egress::Refusals;
use wasmkernel_server::profiles::{CpuEngine, ProfileKey, Profiles};
use wasmkernel_server::service::{RunRequest, RunResult, Service, ServiceError};
use wasmkernel_server::settings::Requested;

/// A fresh folder (mode 0700), removed on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new() -> TempDir {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wks-server-{}-{n}", std::process::id()));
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

struct Setup {
    svc: Service,
    cfg: ServerConfig,
    dir: TempDir,
}

impl Setup {
    fn account(&self, id: &str) -> Account {
        self.cfg
            .accounts
            .iter()
            .find(|a| a.id == id)
            .unwrap()
            .clone()
    }

    fn run(&self, account: &Account, name: &str, script: &str) -> RunResult {
        self.svc.run(account, name, cmd(script)).unwrap()
    }
}

/// The example config with the test's kernel set and `state_dir`, plus `test-open` on an `open`
/// plan; None after the skip line when `WASMKERNEL_TEST_SET` is not set.
fn setup() -> Option<Setup> {
    let Some(set) = std::env::var_os("WASMKERNEL_TEST_SET") else {
        eprintln!("skipped: set WASMKERNEL_TEST_SET");
        return None;
    };
    let dir = TempDir::new();
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("config.example.toml");
    let mut cfg = ServerConfig::load(&example).unwrap();
    cfg.state_dir = dir.0.clone();
    cfg.kernel_sets
        .insert(cfg.kernel_set.clone(), PathBuf::from(set));
    let mut wide = cfg.plans["dev"].clone();
    wide.network = Network::Open;
    cfg.plans.insert("wide".into(), wide);
    let mut open = cfg.accounts[1].clone();
    open.id = "test-open".into();
    open.plan = "wide".into();
    cfg.accounts.push(open);
    let svc = Service::new(cfg.clone(), Arc::new(SystemClock));
    Some(Setup { svc, cfg, dir })
}

fn cmd(script: &str) -> RunRequest {
    RunRequest {
        script: script.into(),
        ..Default::default()
    }
}

fn named(name: &str) -> Requested {
    Requested {
        name: Some(name.into()),
        ..Default::default()
    }
}

#[test]
fn create_run_read_write() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    let asked = Requested {
        template: Some("python".into()),
        cpus: Some(2),
        memory_mib: Some(1024),
        disk_mib: Some(2048),
        ..Default::default()
    };
    let sb = t.svc.create(&a, asked).unwrap();
    assert!(sb.name.starts_with("sb-") && sb.name.len() == 11, "{sb:?}");
    let settings = (sb.template.as_str(), sb.cpus, sb.memory_mib, sb.disk_mib);
    assert_eq!(settings, ("python", 2, 1024, 2048));
    assert_eq!((sb.idle_minutes, sb.keep), (30, false));
    assert!(sb.expires_at.is_some_and(|t| t > sb.created_at), "{sb:?}");

    let out = t.run(&a, &sb.name, "python3 -c 'print(6*7)'");
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "42\n");
    assert!(out.blocked.is_empty(), "{out:?}");

    let n = t
        .svc
        .write_file(&a, &sb.name, "/root/a.txt", b"six times seven\n".to_vec());
    assert_eq!(n.unwrap(), 16);
    let back = t.svc.read_file(&a, &sb.name, "/root/a.txt").unwrap();
    assert_eq!(back, b"six times seven\n");

    // Root unless asked: agents install packages.
    assert_eq!(t.run(&a, &sb.name, "id -un").stdout, b"root\n");
    let as_user = RunRequest {
        as_user: true,
        ..cmd("id -un")
    };
    let out = t.svc.run(&a, &sb.name, as_user).unwrap();
    assert_eq!(out.stdout, b"user\n", "{out:?}");

    // The run's time limit is checked against the plan before the sandbox sees it.
    let over = RunRequest {
        timeout: Some(1_900_000),
        ..cmd("true")
    };
    let e = t.svc.run(&a, &sb.name, over).unwrap_err();
    assert!(matches!(e, ServiceError::OutOfRange(_)), "{e:?}");
    let short = RunRequest {
        timeout: Some(1000),
        ..cmd("sleep 5")
    };
    let out = t.svc.run(&a, &sb.name, short).unwrap();
    assert_eq!(out.exit, Exit::TimedOut, "{out:?}");
}

#[test]
fn a_blocked_host_is_listed() {
    let Some(t) = setup() else { return };
    let b = t.account("test-b");
    let sb = t.svc.create(&b, Requested::default()).unwrap();
    let out = t.run(&b, &sb.name, "wget -q -T 5 -O- http://example.com || true");
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
    assert!(
        out.blocked.iter().any(|(host, _)| host == "example.com"),
        "{:?}",
        out.blocked
    );
    // The list holds what was refused during that run only.
    let out = t.run(&b, &sb.name, "true");
    assert!(out.blocked.is_empty(), "{:?}", out.blocked);
}

#[test]
fn private_addresses_are_refused() {
    let Some(t) = setup() else { return };
    // An open plan: the policy allows any host on 80, so only the address rules refuse.
    let o = t.account("test-open");
    let sb = t.svc.create(&o, Requested::default()).unwrap();
    for url in [
        "http://10.0.0.1",
        "http://127.0.0.1",
        "http://169.254.169.254",
    ] {
        let out = t.run(&o, &sb.name, &format!("wget -q -T 5 -O- {url}"));
        assert_ne!(out.exit, Exit::Status(0), "{url}: {out:?}");
    }
    // The network itself works: a mirror answers on port 80.
    let out = t.run(
        &o,
        &sb.name,
        "wget -q -T 20 -O /dev/null http://dl-cdn.alpinelinux.org/alpine/",
    );
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
}

#[test]
fn account_b_cannot_see_account_a() {
    let Some(t) = setup() else { return };
    let (a, b) = (t.account("test-a"), t.account("test-b"));
    t.svc.create(&a, named("mine")).unwrap();
    let not_found = |r: Result<(), ServiceError>| {
        assert!(matches!(r, Err(ServiceError::NotFound(_))), "{r:?}");
    };
    not_found(t.svc.show(&b, "mine").map(drop));
    not_found(t.svc.run(&b, "mine", cmd("true")).map(drop));
    not_found(t.svc.read_file(&b, "mine", "/etc/hostname").map(drop));
    not_found(t.svc.keep(&b, "mine").map(drop));
    not_found(t.svc.fork(&b, "mine", None).map(drop));
    not_found(t.svc.delete(&b, "mine"));
    assert!(t.svc.list(&b).unwrap().is_empty());

    // A's sandbox is untouched.
    assert_eq!(t.svc.show(&a, "mine").unwrap().name, "mine");
    assert_eq!(
        t.run(&a, "mine", "echo a > /root/who").exit,
        Exit::Status(0)
    );

    // Names belong to the account: B can have its own "mine", in the same profile, apart.
    t.svc.create(&b, named("mine")).unwrap();
    let e = t.svc.read_file(&b, "mine", "/root/who").unwrap_err();
    assert!(matches!(e, ServiceError::File(_)), "{e:?}");
    assert_eq!(t.svc.read_file(&a, "mine", "/root/who").unwrap(), b"a\n");
    t.svc.delete(&b, "mine").unwrap();
    assert_eq!(t.svc.show(&a, "mine").unwrap().name, "mine");
}

#[test]
fn same_name_at_once_gives_one_sandbox() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    let barrier = Barrier::new(2);
    let results: Vec<_> = thread::scope(|s| {
        let both: Vec<_> = (0..2)
            .map(|_| {
                s.spawn(|| {
                    barrier.wait();
                    t.svc.create(&a, named("build"))
                })
            })
            .collect();
        both.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let ok = results.iter().filter(|r| r.is_ok()).count();
    let taken = results
        .iter()
        .filter(|r| matches!(r, Err(ServiceError::NameTaken(_))))
        .count();
    assert_eq!((ok, taken), (1, 1), "{results:?}");
    let names: Vec<String> = t
        .svc
        .list(&a)
        .unwrap()
        .into_iter()
        .map(|v| v.name)
        .collect();
    assert_eq!(names, ["build"]);
    // Taken also once the first has started.
    let again = t.svc.create(&a, named("build"));
    assert!(
        matches!(again, Err(ServiceError::NameTaken(_))),
        "{again:?}"
    );
}

#[test]
fn fork_and_keep() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    let parent = t.svc.create(&a, named("a")).unwrap();
    assert_eq!(t.run(&a, "a", "echo one > /root/f").exit, Exit::Status(0));

    let child = t.svc.fork(&a, "a", Some("b".into())).unwrap();
    assert_eq!(child.name, "b");
    let profile = |v: &wasmkernel_server::service::SandboxView| {
        (v.template.clone(), v.cpus, v.memory_mib, v.disk_mib)
    };
    assert_eq!(profile(&child), profile(&parent));
    assert!(!child.keep);
    assert_eq!(t.svc.read_file(&a, "b", "/root/f").unwrap(), b"one\n");

    let saved = t.svc.keep(&a, "b").unwrap();
    assert!(saved > 0);
    let list = t.svc.list(&a).unwrap();
    let kept: Vec<(&str, bool)> = list.iter().map(|v| (v.name.as_str(), v.keep)).collect();
    assert_eq!(kept, [("a", false), ("b", true)]);
    assert!(list[0].expires_at.is_some() && list[1].expires_at.is_none());

    // The registry file holds the kept flag.
    let text = fs::read_to_string(t.dir.0.join("registry.json")).unwrap();
    let file: serde_json::Value = serde_json::from_str(&text).unwrap();
    let b = file["sandboxes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|e| e["name"] == "b")
        .unwrap();
    assert_eq!(
        (&b["account"], &b["kept"]),
        (&"test-a".into(), &true.into())
    );

    // A generated name, and a taken one.
    let generated = t.svc.fork(&a, "a", None).unwrap();
    assert!(generated.name.starts_with("sb-"), "{generated:?}");
    let e = t.svc.fork(&a, "a", Some("b".into())).unwrap_err();
    assert!(matches!(e, ServiceError::NameTaken(_)), "{e:?}");
    t.svc.delete(&a, "b").unwrap();
    let e = t.svc.show(&a, "b").unwrap_err();
    assert!(matches!(e, ServiceError::NotFound(_)), "{e:?}");
}

#[test]
fn an_idle_profile_closes_and_its_saved_sandbox_comes_back() {
    let Some(t) = setup() else { return };
    let clock = Arc::new(ManualClock::default());
    let profiles = Profiles::new(Arc::new(t.cfg.clone()), Refusals::new(), clock.clone());
    let key = ProfileKey {
        template: "minimal".into(),
        cpus: 2,
        memory_mib: 512,
        disk_mib: 1024,
        kernel_set: t.cfg.kernel_set.clone(),
        cpu_engine: CpuEngine::Default,
    };
    let sb = profiles.owner(&key, "test-a").unwrap().open("x").unwrap();
    let out = sb.run(Cmd::new("echo kept > /root/k").root(), Limits::default());
    assert_eq!(out.unwrap().exit, Exit::Status(0));
    sb.save().unwrap();
    let saves = t.dir.0.join("profiles").join(key.id()).join("saves");
    assert!(saves.is_dir(), "{}", saves.display());

    // A live sandbox keeps its profile open however long.
    clock.advance(Duration::from_secs(3600));
    profiles.close_idle(Duration::from_secs(600));
    assert!(profiles.peek(&key, "test-a").is_some());

    // With none live, it closes once 10 minutes pass; the live count can trail a close.
    sb.close().unwrap();
    drop(sb);
    profiles.close_idle(Duration::from_secs(600));
    assert!(profiles.peek(&key, "test-a").is_some());
    let end = Instant::now() + Duration::from_secs(10);
    while profiles.peek(&key, "test-a").is_some() && Instant::now() < end {
        clock.advance(Duration::from_secs(601));
        profiles.close_idle(Duration::from_secs(600));
        thread::sleep(Duration::from_millis(20));
    }
    assert!(profiles.peek(&key, "test-a").is_none());

    // The next call makes it again, on the same folder: the saved sandbox comes back.
    let sb = profiles.owner(&key, "test-a").unwrap().open("x").unwrap();
    assert_eq!(sb.opened(), Some(Opened::Restored));
    let out = sb.run(Cmd::new("cat /root/k").root(), Limits::default());
    assert_eq!(out.unwrap().stdout, b"kept\n");
    profiles.shutdown();
    assert!(profiles.peek(&key, "test-a").is_none());
}

#[test]
fn a_recreated_name_starts_empty() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    t.svc.create(&a, named("x")).unwrap();
    let n = t.svc.write_file(&a, "x", "/root/f", b"old\n".to_vec());
    assert_eq!(n.unwrap(), 4);
    t.svc.delete(&a, "x").unwrap();
    let again = t.svc.create(&a, named("x")).unwrap();
    assert!(!again.keep);
    let e = t.svc.read_file(&a, "x", "/root/f").unwrap_err();
    assert!(matches!(e, ServiceError::File(_)), "{e:?}");
}

#[test]
fn a_leftover_saved_state_is_kept_not_taken() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    // A saved state of `x` in the profile a default create uses, with no registry entry: what a
    // crash between a save and its entry, or a lost registry, leaves.
    let key = ProfileKey {
        template: "minimal".into(),
        cpus: 2,
        memory_mib: 512,
        disk_mib: 1024,
        kernel_set: t.cfg.kernel_set.clone(),
        cpu_engine: CpuEngine::Default,
    };
    let planter = Profiles::new(
        Arc::new(t.cfg.clone()),
        Refusals::new(),
        Arc::new(SystemClock),
    );
    let sb = planter.owner(&key, "test-a").unwrap().open("x").unwrap();
    let out = sb.run(Cmd::new("echo old > /root/f").root(), Limits::default());
    assert_eq!(out.unwrap().exit, Exit::Status(0));
    sb.save().unwrap();
    drop(sb);
    planter.shutdown();

    let e = t.svc.create(&a, named("x")).unwrap_err();
    assert!(
        matches!(&e, ServiceError::NameTaken(m) if m.contains("kept")),
        "{e:?}"
    );
    let list = t.svc.list(&a).unwrap();
    let shown: Vec<(&str, bool)> = list.iter().map(|v| (v.name.as_str(), v.keep)).collect();
    assert_eq!(shown, [("x", true)]);
    assert!(list[0].expires_at.is_none());
    // It is the old sandbox, and it can be used and deleted like any kept one.
    assert_eq!(t.run(&a, "x", "cat /root/f").stdout, b"old\n");
    t.svc.delete(&a, "x").unwrap();
    assert!(t.svc.list(&a).unwrap().is_empty());
}

#[test]
fn a_fork_onto_a_leftover_names_the_child() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    let key = ProfileKey {
        template: "minimal".into(),
        cpus: 2,
        memory_mib: 512,
        disk_mib: 1024,
        kernel_set: t.cfg.kernel_set.clone(),
        cpu_engine: CpuEngine::Default,
    };
    let planter = Profiles::new(
        Arc::new(t.cfg.clone()),
        Refusals::new(),
        Arc::new(SystemClock),
    );
    let sb = planter.owner(&key, "test-a").unwrap().open("kid").unwrap();
    sb.save().unwrap();
    drop(sb);
    planter.shutdown();

    t.svc.create(&a, named("parent")).unwrap();
    let e = t.svc.fork(&a, "parent", Some("kid".into())).unwrap_err();
    assert!(
        matches!(&e, ServiceError::NameTaken(m) if m.contains("kid")),
        "{e:?}"
    );
}

#[test]
fn a_fork_of_a_busy_parent_is_busy_even_onto_the_name_a() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    t.svc.create(&a, named("parent")).unwrap();
    let e = thread::scope(|s| {
        let running = s.spawn(|| t.run(&a, "parent", "sleep 3"));
        thread::sleep(Duration::from_millis(800));
        let e = t.svc.fork(&a, "parent", Some("a".into())).unwrap_err();
        running.join().unwrap();
        e
    });
    assert!(matches!(e, ServiceError::Busy(_)), "{e:?}");
}
