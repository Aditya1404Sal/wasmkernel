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
use wasmkernel_server::caller::Caller;
use wasmkernel_server::clock::{Clock, ManualClock, SystemClock};
use wasmkernel_server::config::{Network, ServerConfig};
use wasmkernel_server::egress::Refusals;
use wasmkernel_server::guest_http::{HttpAnswer, HttpCall};
use wasmkernel_server::hosts::HostLists;
use wasmkernel_server::profiles::{CpuEngine, ProfileKey, Profiles};
use wasmkernel_server::registry::CLOSED_FOR;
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
    /// The key-mode caller of the account: its `default` environment.
    fn account(&self, id: &str) -> Caller {
        let a = self.cfg.accounts.iter().find(|a| a.id == id).unwrap();
        Caller::from_account(a, &self.cfg)
    }

    /// The account's caller in `environment`.
    fn caller(&self, id: &str, environment: &str) -> Caller {
        Caller {
            environment: environment.into(),
            ..self.account(id)
        }
    }

    fn run(&self, caller: &Caller, name: &str, script: &str) -> RunResult {
        self.svc.run(caller, name, cmd(script)).unwrap()
    }
}

/// The example config with the test's kernel set and `state_dir`, plus `test-open` on an `open`
/// plan; None after the skip line when `WASMKERNEL_TEST_SET` is not set.
fn setup() -> Option<Setup> {
    setup_with(|_| {})
}

/// `setup`, with `change` made to the config before the service starts.
fn setup_with(change: impl FnOnce(&mut ServerConfig)) -> Option<Setup> {
    setup_on(Arc::new(SystemClock), change)
}

/// `setup_with`, the service on `clock`.
fn setup_on(clock: Arc<dyn Clock>, change: impl FnOnce(&mut ServerConfig)) -> Option<Setup> {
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
    change(&mut cfg);
    let svc = Service::new(cfg.clone(), clock);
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
    let profiles = Profiles::new(
        Arc::new(t.cfg.clone()),
        Refusals::new(),
        HostLists::load(&t.cfg.state_dir),
        clock.clone(),
    );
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
        HostLists::load(&t.cfg.state_dir),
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
        HostLists::load(&t.cfg.state_dir),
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

#[test]
fn the_same_name_in_two_environments_is_two_sandboxes() {
    let Some(t) = setup() else { return };
    let (x, y) = (t.caller("test-a", "x"), t.caller("test-a", "y"));
    for (c, mark) in [(&x, "x"), (&y, "y")] {
        assert_eq!(t.svc.create(c, named("same")).unwrap().name, "same");
        let n = t
            .svc
            .write_file(c, "same", "/root/env", mark.as_bytes().to_vec());
        assert_eq!(n.unwrap(), 1);
    }
    assert_eq!(t.svc.read_file(&x, "same", "/root/env").unwrap(), b"x");
    assert_eq!(t.svc.read_file(&y, "same", "/root/env").unwrap(), b"y");
    // A refusal is listed in the run of its own environment only: x's comes while a run of y's
    // sandbox of the same name is open, so only the owner key keeps it out of y's list.
    let waits = "touch /root/started; until [ -e /root/go ]; do sleep 0.1; done";
    let (in_x, in_y) = thread::scope(|s| {
        let open = s.spawn(|| t.run(&y, "same", waits));
        let end = Instant::now() + Duration::from_secs(30);
        while t.svc.read_file(&y, "same", "/root/started").is_err() {
            assert!(Instant::now() < end, "y's run did not start");
            thread::sleep(Duration::from_millis(100));
        }
        let in_x = t.run(&x, "same", "wget -q -T 5 -O- http://example.com || true");
        t.svc
            .write_file(&y, "same", "/root/go", Vec::new())
            .unwrap();
        (in_x, open.join().unwrap())
    });
    assert!(
        in_x.blocked.iter().any(|(host, _)| host == "example.com"),
        "{:?}",
        in_x.blocked
    );
    assert_eq!(in_y.exit, Exit::Status(0), "{in_y:?}");
    assert!(in_y.blocked.is_empty(), "{:?}", in_y.blocked);
    // A delete in x leaves y's.
    t.svc.delete(&x, "same").unwrap();
    assert!(matches!(
        t.svc.show(&x, "same"),
        Err(ServiceError::NotFound(_))
    ));
    assert_eq!(t.svc.read_file(&y, "same", "/root/env").unwrap(), b"y");
}

#[test]
fn another_environment_gets_404() {
    let Some(t) = setup() else { return };
    let (x, y) = (t.caller("test-a", "x"), t.caller("test-a", "y"));
    t.svc.create(&x, named("mine")).unwrap();
    let not_found = |r: Result<(), ServiceError>| {
        assert!(matches!(r, Err(ServiceError::NotFound(_))), "{r:?}");
    };
    not_found(t.svc.show(&y, "mine").map(drop));
    not_found(t.svc.run(&y, "mine", cmd("true")).map(drop));
    not_found(t.svc.delete(&y, "mine"));
    not_found(t.svc.http(&y, "mine", HttpCall::default()).map(drop));
    // Nor does key mode's `default` see it.
    let a = t.account("test-a");
    not_found(t.svc.show(&a, "mine").map(drop));
    assert!(t.svc.list(&y).unwrap().is_empty());
    // x's sandbox is untouched.
    assert_eq!(t.run(&x, "mine", "echo up").stdout, b"up\n");
}

#[test]
fn caps_count_across_environments() {
    let Some(t) = setup_with(|cfg| cfg.plans.get_mut("dev").unwrap().max_live = 2) else {
        return;
    };
    let (x, y) = (t.caller("test-a", "x"), t.caller("test-a", "y"));
    t.svc.create(&x, named("one")).unwrap();
    t.svc.create(&y, named("two")).unwrap();
    let live = "the account would have 3 live sandboxes, over the plan's cap of 2";
    for c in [&x, &y, &t.account("test-a")] {
        let e = t.svc.create(c, named("three")).unwrap_err();
        assert_eq!(e, ServiceError::Quota(live.into()), "{}", c.environment);
    }
    // Another account has caps of its own.
    t.svc
        .create(&t.caller("test-b", "x"), named("one"))
        .unwrap();
}

#[test]
fn list_shows_one_environment() {
    let Some(t) = setup() else { return };
    let (x, y) = (t.caller("test-a", "x"), t.caller("test-a", "y"));
    t.svc.create(&x, named("a")).unwrap();
    t.svc.create(&y, named("c")).unwrap();
    t.svc.create(&y, named("b")).unwrap();
    let names = |c: &Caller| -> Vec<String> {
        t.svc.list(c).unwrap().into_iter().map(|v| v.name).collect()
    };
    assert_eq!(names(&x), ["a"]);
    assert_eq!(names(&y), ["b", "c"]);
    assert!(names(&t.account("test-a")).is_empty());
    // The account's view counts every environment.
    let view = t.svc.account_view(&x).unwrap();
    assert_eq!((view.id.as_str(), view.usage.live), ("test-a", 3));
    assert_eq!(
        t.svc.account_view(&t.account("test-a")).unwrap().usage,
        view.usage
    );
}

#[test]
fn a_listed_host_is_allowed_only_in_its_environment() {
    let Some(t) = setup() else { return };
    // The callers a token of each environment makes: x lists example.com, y lists none.
    let x = Caller {
        hosts: vec!["example.com".into()],
        ..t.caller("test-a", "x")
    };
    let y = Caller {
        hosts: Vec::new(),
        ..t.caller("test-a", "y")
    };
    for c in [&x, &y] {
        t.svc.update_hosts(c).unwrap();
        t.svc.create(c, named("net")).unwrap();
    }
    // y's lookup is refused (port 0) before any connect; x's lookup and connect pass.
    let refused = |c: &Caller| -> Vec<(String, u16)> {
        let out = t.run(c, "net", "wget -q -T 5 -O- http://example.com || true");
        assert_eq!(out.exit, Exit::Status(0), "{out:?}");
        out.blocked
            .into_iter()
            .filter(|(host, _)| host == "example.com")
            .collect()
    };
    assert_eq!(refused(&x), []);
    assert!(!refused(&y).is_empty());
    // The account's key mode in `default` has its own list, from its TOML entry.
    let a = t.account("test-a");
    t.svc.update_hosts(&a).unwrap();
    t.svc.create(&a, named("net")).unwrap();
    assert!(!refused(&a).is_empty());
}

/// The files of the owner folder that are part of a saved state: all but the owner's labels
/// (`_workload.json`), since no sandbox name starts with `_`.
fn saved_files(owner_dir: &Path) -> Vec<String> {
    let Ok(entries) = fs::read_dir(owner_dir) else {
        return Vec::new();
    };
    let mut files: Vec<String> = entries
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .filter(|f| !f.starts_with('_'))
        .collect();
    files.sort();
    files
}

#[test]
fn deleting_an_environment_removes_kept_and_temporary_sandboxes_and_files() {
    let clock = Arc::new(ManualClock::default());
    let Some(t) = setup_on(clock.clone(), |_| {}) else {
        return;
    };
    let (x, z) = (t.caller("test-a", "x"), t.caller("test-a", "z"));
    t.svc.create(&x, named("t")).unwrap();
    t.svc.create(&x, named("k")).unwrap();
    let n = t.svc.write_file(&x, "k", "/root/f", b"kept\n".to_vec());
    assert_eq!(n.unwrap(), 5);
    assert!(t.svc.keep(&x, "k").unwrap() > 0);
    t.svc.create(&z, named("s")).unwrap();
    for c in [&x, &z] {
        t.svc.update_hosts(c).unwrap();
    }
    // Both of x's sandboxes are in the profile a default create uses.
    let key = ProfileKey {
        template: "minimal".into(),
        cpus: 2,
        memory_mib: 512,
        disk_mib: 1024,
        kernel_set: t.cfg.kernel_set.clone(),
        cpu_engine: CpuEngine::Default,
    };
    let save_dir = t.svc.profiles().save_dir(&key);
    let owner_dir = wasmkernel_sandbox::testing::owner_dir(&save_dir, &x.owner_key());
    let before = saved_files(&owner_dir);
    assert!(before.contains(&"k.kwsnap.zst".to_string()), "{before:?}");

    assert_eq!(t.svc.delete_environment("test-a", "x"), Ok(2));
    assert!(t.svc.list(&x).unwrap().is_empty());
    assert_eq!(saved_files(&owner_dir), Vec::<String>::new());
    let e = t.svc.show(&x, "k").unwrap_err();
    assert!(matches!(e, ServiceError::NotFound(_)), "{e:?}");
    assert_eq!(t.svc.hosts().get(&x.owner_key()), None);
    assert!(t.svc.hosts().get(&z.owner_key()).is_some());
    // Each went through the delete path: one usage line each.
    let mut deleted = Vec::new();
    for file in fs::read_dir(t.dir.0.join("usage")).unwrap() {
        for line in fs::read_to_string(file.unwrap().path()).unwrap().lines() {
            let v: serde_json::Value = serde_json::from_str(line).unwrap();
            if v["event"] == "delete" {
                deleted.push((v["environment"].to_string(), v["name"].to_string()));
            }
        }
    }
    deleted.sort();
    let x_of = |n: &str| ("\"x\"".to_string(), format!("\"{n}\""));
    assert_eq!(deleted, [x_of("k"), x_of("t")]);

    // z's sandbox runs on. For ten minutes x takes no sandbox and stores no host list, and a
    // second delete finds none.
    assert_eq!(t.run(&z, "s", "echo on").stdout, b"on\n");
    let closed = ServiceError::Busy("the environment was deleted".into());
    assert_eq!(t.svc.create(&x, named("k")).unwrap_err(), closed);
    t.svc.update_hosts(&x).unwrap();
    assert_eq!(t.svc.hosts().get(&x.owner_key()), None);
    assert_eq!(t.svc.delete_environment("test-a", "x"), Ok(0));
    clock.advance(CLOSED_FOR - Duration::from_secs(1));
    assert_eq!(t.svc.create(&x, named("k")).unwrap_err(), closed);
    // Then the id works again, and its new sandbox starts empty.
    clock.advance(Duration::from_secs(1));
    assert_eq!(t.svc.create(&x, named("k")).unwrap().name, "k");
    let e = t.svc.read_file(&x, "k", "/root/f").unwrap_err();
    assert!(matches!(e, ServiceError::File(_)), "{e:?}");
    t.svc.update_hosts(&x).unwrap();
    assert!(t.svc.hosts().get(&x.owner_key()).is_some());
}

#[test]
fn deleting_an_environment_ends_a_run_in_flight() {
    let Some(t) = setup() else { return };
    let x = t.caller("test-a", "x");
    t.svc.create(&x, named("busy")).unwrap();
    let (deleted, ran, took) = thread::scope(|s| {
        let running = s.spawn(|| {
            let started = Instant::now();
            let out = t.svc.run(&x, "busy", cmd("touch /root/started; sleep 60"));
            (out, started.elapsed())
        });
        let end = Instant::now() + Duration::from_secs(30);
        while t.svc.read_file(&x, "busy", "/root/started").is_err() {
            assert!(Instant::now() < end, "the run did not start");
            thread::sleep(Duration::from_millis(100));
        }
        let deleted = t.svc.delete_environment("test-a", "x");
        let (ran, took) = running.join().unwrap();
        (deleted, ran, took)
    });
    // As a delete of the sandbox: its machine stops, and the run ends with it.
    assert_eq!(deleted, Ok(1));
    assert!(took < Duration::from_secs(30), "{took:?}");
    assert!(matches!(ran, Err(ServiceError::NotFound(_))), "{ran:?}");
    assert!(t.svc.list(&x).unwrap().is_empty());
}

#[test]
fn an_environment_id_that_is_not_an_id_is_refused() {
    let Some(t) = setup() else { return };
    for (account, environment) in [("test-a", "a:b"), ("a:b", "x"), ("test-a", "")] {
        let e = t.svc.delete_environment(account, environment).unwrap_err();
        assert!(matches!(e, ServiceError::BadName(_)), "{e:?}");
    }
}

/// S2's offline HTTP server, from BusyBox alone, detached so it outlives the run that starts it.
const WEB: &str = r#"setsid nc -lk -p 8080 -e sh -c 'while read -r l && [ -n "${l%?}" ]; do :; done; printf "HTTP/1.0 200 OK\r\nContent-Length: 3\r\n\r\nok\n"' >/dev/null 2>&1 < /dev/null &"#;

/// `http`, again every 200 ms while nothing listens on the port yet, for up to 10 s.
fn http_once_listening(
    svc: &Service,
    caller: &Caller,
    name: &str,
    call: &HttpCall,
) -> Result<HttpAnswer, ServiceError> {
    let until = Instant::now() + Duration::from_secs(10);
    loop {
        match svc.http(caller, name, call.clone()) {
            Err(ServiceError::NothingListens(_)) if Instant::now() < until => {
                thread::sleep(Duration::from_millis(200));
            }
            other => return other,
        }
    }
}

#[test]
fn a_detached_server_answers_and_survives_keep_and_restart() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    t.svc.create(&a, named("web")).unwrap();
    let out = t.run(&a, "web", WEB);
    assert_eq!(out.exit, Exit::Status(0), "{out:?}");
    let get = HttpCall::default();
    let ok = http_once_listening(&t.svc, &a, "web", &get).unwrap();
    let want = HttpAnswer {
        status: 200,
        headers: vec![("Content-Length".into(), "3".into())],
        body: b"ok\n".to_vec(),
        truncated: false,
    };
    assert_eq!(ok, want);
    t.svc.keep(&a, "web").unwrap();

    let Setup {
        svc,
        cfg,
        dir: _dir,
    } = t;
    drop(svc);
    let svc = Service::start(cfg, Arc::new(SystemClock));
    assert_eq!(http_once_listening(&svc, &a, "web", &get).unwrap(), want);
    let other_port = HttpCall { port: 8081, ..get };
    let e = svc.http(&a, "web", other_port).unwrap_err();
    let refused = "nothing listens on port 8081 in sandbox web";
    assert_eq!(e, ServiceError::NothingListens(refused.into()));
    assert_eq!(e.to_string(), refused);
}

#[test]
fn a_program_that_never_answers_or_never_reads_ends_by_the_timeout() {
    let Some(t) = setup() else { return };
    let a = t.account("test-a");
    t.svc.create(&a, named("mute")).unwrap();
    // Each connection gets a `sleep`, which reads nothing and writes nothing.
    let mute = "setsid nc -lk -p 8082 -e sleep 3600 >/dev/null 2>&1 < /dev/null &";
    assert_eq!(t.run(&a, "mute", mute).exit, Exit::Status(0));
    let timeout = Duration::from_secs(2);
    let get = HttpCall {
        port: 8082,
        timeout,
        ..HttpCall::default()
    };
    // A body far past what the pipes and the guest's socket buffers hold.
    let put = HttpCall {
        method: "PUT".into(),
        body: vec![b'b'; 8 << 20],
        ..get.clone()
    };
    for (case, call) in [("no answer", get), ("never reads", put)] {
        let started = Instant::now();
        let e = http_once_listening(&t.svc, &a, "mute", &call).unwrap_err();
        let took = started.elapsed();
        let timed_out = "the program on port 8082 in sandbox mute did not answer within 2000 ms";
        assert_eq!(e, ServiceError::TimedOut(timed_out.into()), "{case}");
        assert!(took < timeout + Duration::from_secs(8), "{case}: {took:?}");
    }
    // The sandbox still answers.
    assert_eq!(t.run(&a, "mute", "echo up").stdout, b"up\n");
}
