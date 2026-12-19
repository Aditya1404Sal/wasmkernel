// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Fork, snapshot and open_from (L3, §6.8): a child branched from a running or a suspended
//! sandbox, and both run on.

mod common;

use std::fs;
use std::path::Path;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use common::{TempDir, TestSet, config, eventually, live_drops_to, slack, stdout, test_set};
use serde_json::Value;
use sha2::{Digest, Sha256};
use wasmkernel_sandbox::{
    Cmd, Config, Error, Exit, Idle, IdleAction, Limit, Limits, Opened, OwnerSpec, Sandbox,
    Sandboxes, State, StateView,
};

fn sandboxes(set: &TestSet, dir: Option<&Path>, edit: impl FnOnce(&mut Config)) -> Sandboxes {
    let mut c = config(set);
    c.save_dir = dir.map(Path::to_path_buf);
    edit(&mut c);
    Sandboxes::new(c).unwrap()
}

fn owner(sbs: &Sandboxes, key: &str) -> wasmkernel_sandbox::Owner {
    sbs.owner(OwnerSpec {
        save_key: key.into(),
        labels: Vec::new(),
    })
    .unwrap()
}

/// `yes` or `no`: whether `path` is there in `sb`.
fn has(sb: &Sandbox, path: &str) -> String {
    stdout(sb, format!("test -e {path} && echo yes || echo no"))
}

fn sidecar(root: &Path, save_key: &str, name: &str) -> Value {
    let okey: String = Sha256::digest(save_key.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let path = root
        .join("v1")
        .join("w")
        .join(&okey[..32])
        .join(format!("{name}.json"));
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

#[test]
fn a_file_before_the_fork_is_in_both_and_after_only_in_one() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    stdout(&a, "echo both > before");
    let b = a.fork("b").unwrap();
    stdout(&a, "echo a > only-a");
    stdout(&b, "echo b > only-b");
    assert_eq!(stdout(&a, "cat before"), "both\n");
    assert_eq!(stdout(&b, "cat before"), "both\n");
    assert_eq!(has(&a, "only-a"), "yes\n");
    assert_eq!(has(&a, "only-b"), "no\n");
    assert_eq!(has(&b, "only-b"), "yes\n");
    assert_eq!(has(&b, "only-a"), "no\n");
    assert_eq!(sbs.stats().live, 2);
    sbs.shutdown();
}

#[test]
fn the_shell_state_carries_to_the_child() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    stdout(&a, "cd /tmp && export A=1");
    let b = a.fork("b").unwrap();
    assert_eq!(stdout(&b, "pwd; echo $A"), "/tmp\n1\n");
    sbs.shutdown();
}

#[test]
fn parent_and_child_run_at_once() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    let b = a.fork("b").unwrap();
    // The child's JIT starts cold; one command in each first, so the time is the overlap's.
    stdout(&a, "true");
    stdout(&b, "true");
    let began = Instant::now();
    let outs = thread::scope(|s| {
        let runs = [&a, &b].map(|sb| s.spawn(move || sb.run("sleep 1; echo x", Limits::default())));
        runs.map(|h| h.join().unwrap().unwrap())
    });
    let took = began.elapsed();
    for out in outs {
        assert_eq!(
            (out.exit, out.stdout.as_slice()),
            (Exit::Status(0), &b"x\n"[..])
        );
    }
    eprintln!("FORK both commands took {took:?}");
    assert!(took < slack(Duration::from_millis(1800)), "{took:?}");
    sbs.shutdown();
}

#[test]
fn fork_during_a_command_is_busy() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    let running = a.spawn("sleep 30", Limits::default()).unwrap();
    assert_eq!(
        a.fork("b").unwrap_err(),
        Error::Busy("a command is running".into())
    );
    assert_eq!(sbs.stats().live, 1);
    assert!(sbs.list().unwrap().iter().all(|i| i.name != "b"));
    assert_eq!(a.interrupt(), Ok(1));
    drop(running);
    // The command's end is seen at once; the child's slots were given back.
    assert!(eventually(Duration::from_secs(5), || a.fork("b").is_ok()));
    assert_eq!(sbs.stats().live, 2);
    sbs.shutdown();
}

#[test]
fn fork_to_an_open_name_is_busy() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    sbs.open("b").unwrap();
    assert_eq!(a.fork("b").unwrap_err(), Error::Busy("b is open".into()));
    assert_eq!(a.fork("a").unwrap_err(), Error::Busy("a is open".into()));
    assert!(matches!(a.fork("no/slash"), Err(Error::InvalidName(_))));
    assert_eq!(sbs.stats().live, 2);
    sbs.shutdown();
}

#[test]
fn fork_to_a_saved_name_is_busy() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let b = sbs.open("b").unwrap();
    b.save().unwrap();
    b.close().unwrap();
    let a = sbs.open("a").unwrap();
    assert_eq!(
        a.fork("b").unwrap_err(),
        Error::Busy("b has a saved state".into())
    );
    assert_eq!(sbs.stats().live, 1);
    assert_eq!(sbs.open("b").unwrap().opened(), Some(Opened::Restored));
    sbs.shutdown();
}

#[test]
fn fork_past_max_sandboxes_per_owner_is_limit_reached() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |c| c.limits.max_sandboxes_per_owner = 2);
    let a = sbs.open("a").unwrap();
    let b = sbs.open("b").unwrap();
    assert_eq!(
        a.fork("c").unwrap_err(),
        Error::LimitReached(Limit::SandboxesPerOwner)
    );
    assert_eq!(sbs.stats().live, 2);
    b.close().unwrap();
    let c = a.fork("c").unwrap();
    assert_eq!(c.opened(), Some(Opened::Forked));
    assert_eq!(sbs.stats().live, 2);
    sbs.shutdown();
}

#[test]
fn a_suspended_parents_fork_starts_from_the_saved_state() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |c| {
        c.idle = Idle {
            timeout: Some(Duration::from_secs(2)),
            action: IdleAction::Suspend,
        };
    });
    let a = sbs.open("a").unwrap();
    stdout(&a, "echo saved > f");
    let limit = slack(Duration::from_secs(5));
    let suspended = || {
        sbs.list()
            .unwrap()
            .iter()
            .any(|i| i.name == "a" && i.state == StateView::Suspended)
    };
    assert!(eventually(limit, suspended), "a not suspended in {limit:?}");
    live_drops_to(&sbs, 0);

    let b = a.fork("b").unwrap();
    assert_eq!(b.opened(), Some(Opened::Forked));
    assert_eq!(a.state().unwrap(), State::Suspended);
    assert_eq!(stdout(&b, "cat f"), "saved\n");
    assert_eq!(a.state().unwrap(), State::Suspended);
    assert_eq!(sbs.stats().live, 1);
    sbs.shutdown();
}

#[test]
fn the_child_logs_the_crng_reseed() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    let reseeds = |sb: &Sandbox| {
        stdout(sb, Cmd::new("dmesg").root())
            .matches("crng reseeded due to virtual machine fork")
            .count()
    };
    let before = reseeds(&a);
    let b = a.fork("b").unwrap();
    let child = reseeds(&b);
    eprintln!("FORK reseed lines: parent before {before}, child {child}");
    assert!(child > before, "parent before {before}, child {child}");
    sbs.shutdown();
}

#[test]
fn the_childs_opened_is_forked() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let a = sbs.open("a").unwrap();
    let b = a.fork("b").unwrap();
    assert_eq!(b.opened(), Some(Opened::Forked));
    assert_eq!(b.name(), "b");
    assert_eq!(b.state().unwrap(), State::Running);
    assert_eq!(sbs.open("b").unwrap().opened(), Some(Opened::Running));
    sbs.shutdown();
}

#[test]
fn snapshot_and_open_from_make_a_branch() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    let o = owner(&sbs, "branches");
    let a = o.open("a").unwrap();
    stdout(&a, "echo before > f");
    let snap = a.snapshot().unwrap();
    stdout(&a, "echo after > g");
    assert_eq!(snap.cpus(), set.cpus);

    let b = o.open_from("b", snap.clone()).unwrap();
    assert_eq!(b.opened(), Some(Opened::Forked));
    assert_eq!(stdout(&b, "cat f"), "before\n");
    assert_eq!(has(&b, "g"), "no\n");
    // The same snapshot makes another branch; a name in use is refused.
    let c = o.open_from("c", snap.clone()).unwrap();
    assert_eq!(stdout(&c, "cat f"), "before\n");
    assert_eq!(
        o.open_from("a", snap).unwrap_err(),
        Error::Busy("a is open".into())
    );
    assert_eq!(stdout(&a, "cat g"), "after\n");
    assert_eq!(sbs.stats().live, 3);
    sbs.shutdown();
}

#[test]
fn a_forked_child_comes_back_with_forked_from() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let first = sandboxes(&set, Some(&dir.0), |_| {});
    let a = first.open("a").unwrap();
    stdout(&a, "echo branched > f");
    let b = a.fork("b").unwrap();
    b.save().unwrap();
    assert_eq!(sidecar(&dir.0, "default", "b")["forked_from"], "a");
    first.shutdown();
    drop((a, b));
    drop(first);

    let second = sandboxes(&set, Some(&dir.0), |_| {});
    let b = second.open("b").unwrap();
    assert_eq!(b.opened(), Some(Opened::Restored));
    assert_eq!(stdout(&b, "cat f"), "branched\n");
    assert_eq!(sidecar(&dir.0, "default", "b")["forked_from"], "a");
    // A later save of the restored child keeps the key.
    b.save().unwrap();
    assert_eq!(sidecar(&dir.0, "default", "b")["forked_from"], "a");
    second.shutdown();
}

#[test]
fn fork_and_save_at_once_both_finish() {
    let Some(set) = test_set() else { return };
    let dir = TempDir::new();
    let sbs = sandboxes(&set, Some(&dir.0), |_| {});
    let a = sbs.open("a").unwrap();
    stdout(&a, "echo kept > f");
    let (forked, saved) = thread::scope(|s| {
        let forking = s.spawn(|| a.fork("b"));
        let saving = s.spawn(|| a.save());
        (forking.join().unwrap(), saving.join().unwrap())
    });
    let b = forked.unwrap();
    assert!(saved.unwrap() > 0);
    assert_eq!(stdout(&b, "cat f"), "kept\n");
    assert_eq!(stdout(&a, "cat f"), "kept\n");
    a.close().unwrap();
    let a = sbs.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Restored));
    assert_eq!(stdout(&a, "cat f"), "kept\n");
    sbs.shutdown();
}

#[test]
fn close_during_a_fork_waits_for_it() {
    let Some(set) = test_set() else { return };
    let sbs = sandboxes(&set, None, |_| {});
    // The close must land while the fork runs; a thread's start makes that a race, so a try
    // where the close came first or after the fork is made again.
    for attempt in 1..=5 {
        let a = sbs.open("a").unwrap();
        stdout(&a, "echo kept > f");
        let child = format!("b{attempt}");
        let (a, child) = (&a, child.as_str());
        let (forked, closed, began, called, returned) = thread::scope(|s| {
            let (ready, go) = mpsc::channel();
            let forking = s.spawn(move || {
                ready.send(Instant::now()).unwrap();
                let forked = a.fork(child);
                (forked, Instant::now())
            });
            let began = go.recv().unwrap();
            thread::sleep(Duration::from_millis(3));
            let called = Instant::now();
            let closed = a.close();
            let (forked, returned) = forking.join().unwrap();
            (forked, closed, began, called, returned)
        });
        assert_eq!(closed, Ok(()));
        eprintln!(
            "CLOSE try {attempt}: called {:?} after the fork began, which returned after {:?}: {:?}",
            called - began,
            returned - began,
            forked.as_ref().map(Sandbox::name)
        );
        let b = match forked {
            // The close came first: the parent was gone.
            Err(Error::NoSuchSandbox) => continue,
            Ok(b) if called >= returned => {
                b.close().unwrap();
                continue;
            }
            Ok(b) => b,
            Err(e) => panic!("the fork failed: {e}"),
        };
        assert_eq!(b.opened(), Some(Opened::Forked));
        assert_eq!(stdout(&b, "cat f"), "kept\n");
        assert_eq!(a.run("true", Limits::default()), Err(Error::NoSuchSandbox));
        assert_eq!(sbs.stats().live, 1);
        sbs.shutdown();
        return;
    }
    panic!("the close never landed inside the fork in 5 tries");
}

#[test]
fn open_from_a_snapshot_of_another_cpu_count_is_restore_failed() {
    let Some(set) = test_set() else { return };
    let one = sandboxes(&set, None, |c| c.cpus = 1);
    let snap = one.open("a").unwrap().snapshot().unwrap();
    one.shutdown();
    assert_eq!(snap.cpus(), 1);

    let two = sandboxes(&set, None, |c| c.cpus = 2);
    let o = owner(&two, "other-cpus");
    let live = two.stats().live;
    let refused = o.open_from("b", snap);
    assert!(
        matches!(refused, Err(Error::RestoreFailed(_))),
        "{refused:?}"
    );
    assert_eq!(two.stats().live, live);
    assert!(o.list().unwrap().is_empty());
    // Both slots came back: the owner's 4 still fit.
    for n in 0..4 {
        o.open(&format!("s{n}")).unwrap();
    }
    assert_eq!(two.stats().live, live + 4);
    two.shutdown();
}

/// The kernel's last word on the native lane in `sb`: `on` or `off`.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn lane_word(sb: &Sandbox) -> String {
    let cmd = Cmd::new("dmesg | grep -o 'wkcpu: native lane o[nf]*' | tail -n 1").root();
    let line = stdout(sb, cmd);
    line.trim()
        .rsplit(' ')
        .next()
        .unwrap_or_default()
        .to_string()
}

/// On macOS a process has one VM. A fork is a restore into a new machine: it runs on kwemu while
/// its parent holds the VM, both run on, and a sandbox opened once the parent closed takes it.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn a_sandbox_fork_falls_back_while_the_vm_is_held() {
    let Some(set) = test_set() else { return };
    let kernel = set.dir.join("smp.wasm");
    let probe = b"wasm_driver_wkcpu_init";
    let lane = fs::read(&kernel).is_ok_and(|k| k.windows(probe.len()).any(|w| w == probe));
    if !lane {
        eprintln!(
            "skipped: set WASMKERNEL_TEST_SET to a set R folder: {} has no lane support",
            kernel.display()
        );
        return;
    }
    let sbs = sandboxes(&set, None, |c| {
        c.cpu_engine = wasmkernel_sandbox::CpuEngine::Auto;
    });
    let a = sbs.open("a").unwrap();
    assert_eq!(lane_word(&a), "on", "the first sandbox takes the VM");
    stdout(&a, "echo both > before");
    let b = a.fork("b").unwrap();
    assert_eq!(lane_word(&b), "off", "the fork while a holds the VM");
    assert_eq!(lane_word(&a), "on");
    assert_eq!(stdout(&b, "cat before"), "both\n");
    stdout(&a, "echo a > only-a");
    assert_eq!(has(&b, "only-a"), "no\n");
    a.close().unwrap();
    let c = sbs.open("c").unwrap();
    assert_eq!(lane_word(&c), "on", "once a let the VM go");
    assert_eq!(lane_word(&b), "off");
    sbs.shutdown();
}
