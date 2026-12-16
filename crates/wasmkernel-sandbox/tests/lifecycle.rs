// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Open, close, owners and limits on the real kernel (L1).

mod common;

use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

use common::{config, slack, stdout, test_set};
use wasmkernel_sandbox::{
    Cmd, Config, Error, Info, Limit, Limits, Opened, OwnerSpec, Sandboxes, StateView, Who,
};

fn spec(key: &str) -> OwnerSpec {
    OwnerSpec {
        save_key: key.into(),
        labels: Vec::new(),
    }
}

fn sandboxes(edit: impl FnOnce(&mut Config)) -> Option<Sandboxes> {
    let set = test_set()?;
    let mut c = config(&set);
    edit(&mut c);
    Some(Sandboxes::new(c).unwrap())
}

#[test]
fn open_starts_fresh_then_answers_running() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let a = sbs.open("a").unwrap();
    assert_eq!((a.name(), a.opened()), ("a", Some(Opened::Fresh)));
    assert_eq!(sbs.open("a").unwrap().opened(), Some(Opened::Running));
    assert_eq!(
        sbs.list().unwrap(),
        [Info {
            name: "a".into(),
            state: StateView::Running,
            saved_bytes: None
        }]
    );
    assert_eq!(stdout(&a, "echo hi"), "hi\n");
    sbs.shutdown();
}

#[test]
fn concurrent_opens_start_one_machine() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let barrier = Arc::new(Barrier::new(8));
    let threads: Vec<_> = (0..8)
        .map(|_| {
            let (sbs, barrier) = (sbs.clone(), barrier.clone());
            std::thread::spawn(move || {
                barrier.wait();
                sbs.open("a").unwrap().opened()
            })
        })
        .collect();
    let opened: Vec<Option<Opened>> = threads.into_iter().map(|t| t.join().unwrap()).collect();
    let fresh = opened.iter().filter(|o| **o == Some(Opened::Fresh)).count();
    let running = opened
        .iter()
        .filter(|o| **o == Some(Opened::Running))
        .count();
    assert_eq!((fresh, running), (1, 7), "{opened:?}");
    assert_eq!(sbs.stats().live, 1);
    sbs.shutdown();
}

#[test]
fn past_max_sandboxes_per_owner_is_limit_reached() {
    let Some(sbs) = sandboxes(|c| c.limits.max_sandboxes_per_owner = 2) else {
        return;
    };
    let a = sbs.open("a").unwrap();
    assert_eq!(sbs.open("b").unwrap().opened(), Some(Opened::Fresh));
    assert_eq!(
        sbs.open("c").unwrap_err(),
        Error::LimitReached(Limit::SandboxesPerOwner)
    );
    a.close().unwrap();
    assert_eq!(sbs.open("c").unwrap().opened(), Some(Opened::Fresh));
    assert_eq!(sbs.stats().live, 2);
    sbs.shutdown();
}

#[test]
fn past_max_sandboxes_is_limit_reached_across_owners() {
    let Some(sbs) = sandboxes(|c| c.limits.max_sandboxes = 2) else {
        return;
    };
    let (one, two) = (sbs.owner(spec("A")).unwrap(), sbs.owner(spec("B")).unwrap());
    one.open("a").unwrap();
    one.open("b").unwrap();
    assert_eq!(
        two.open("a").unwrap_err(),
        Error::LimitReached(Limit::Sandboxes)
    );
    assert_eq!(sbs.stats().live, 2);
    sbs.shutdown();
}

#[test]
fn another_owner_cannot_reach_a_sandbox() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let (one, two) = (sbs.owner(spec("A")).unwrap(), sbs.owner(spec("B")).unwrap());
    assert_eq!((one.key(), two.key()), ("A", "B"));
    let a = one.open("a").unwrap();
    a.write_file("/tmp/f", b"A", Who::User).unwrap();
    assert_eq!(two.list().unwrap(), []);
    let b = two.open("a").unwrap();
    assert_eq!(b.opened(), Some(Opened::Fresh));
    let Err(Error::FileError(text)) = b.read_file("/tmp/f", Who::User) else {
        panic!("the other owner's sandbox has the file");
    };
    assert!(text.contains("No such file"), "{text}");
    assert_eq!(a.read_file("/tmp/f", Who::User).unwrap(), b"A");
    sbs.shutdown();
}

#[test]
fn a_named_handle_finds_a_sandbox_and_opens_none() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let owner = sbs.owner(spec("named")).unwrap();
    let b = owner.named("b");
    assert_eq!((b.name(), b.opened()), ("b", None));
    assert_eq!(b.run("true", Limits::default()), Err(Error::NoSuchSandbox));
    assert_eq!(b.state(), Err(Error::NoSuchSandbox));
    assert_eq!(b.close(), Err(Error::NoSuchSandbox));
    assert_eq!(owner.list().unwrap(), []);
    assert_eq!(sbs.stats().live, 0);

    let a = owner.open("a").unwrap();
    assert_eq!(a.opened(), Some(Opened::Fresh));
    assert_eq!(stdout(&owner.named("a"), "echo hi"), "hi\n");
    owner.named("a").close().unwrap();
    assert_eq!(a.run("true", Limits::default()), Err(Error::NoSuchSandbox));
    assert_eq!(sbs.stats().live, 0);
    sbs.shutdown();
}

#[test]
fn close_frees_the_slot_and_the_name() {
    let Some(sbs) = sandboxes(|c| c.limits.max_sandboxes_per_owner = 1) else {
        return;
    };
    let a = sbs.open("a").unwrap();
    let old = a.clone();
    a.close().unwrap();
    assert_eq!(sbs.stats().live, 0);
    assert_eq!(sbs.list().unwrap(), []);
    assert_eq!(
        old.run("true", Limits::default()).unwrap_err(),
        Error::NoSuchSandbox
    );
    assert_eq!(old.close().unwrap_err(), Error::NoSuchSandbox);
    assert_eq!(sbs.open("a").unwrap().opened(), Some(Opened::Fresh));
    assert_eq!(
        sbs.open("b").unwrap_err(),
        Error::LimitReached(Limit::SandboxesPerOwner)
    );
    assert_eq!(sbs.stats().live, 1);
    sbs.shutdown();
}

#[test]
fn a_powered_off_sandbox_answers_sandbox_ended_then_reopens() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let a = sbs.open("a").unwrap();
    let off = a.run(Cmd::new("poweroff -f").root(), Limits::default());
    println!("poweroff -f answered {off:?}");
    let Err(Error::SandboxEnded(text)) = a.run("true", Limits::default()) else {
        panic!("not ended");
    };
    assert!(text.contains("exit"), "{text}");
    assert_eq!(sbs.stats().live, 0);
    assert_eq!(
        sbs.list().unwrap(),
        [Info {
            name: "a".into(),
            state: StateView::Ended,
            saved_bytes: None
        }]
    );
    assert_eq!(sbs.open("a").unwrap().opened(), Some(Opened::Fresh));
    assert_eq!(stdout(&a, "echo back"), "back\n");
    sbs.shutdown();
}

#[test]
fn the_open_that_finds_the_end_starts_the_sandbox_again() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let a = sbs.open("a").unwrap();
    let off = a
        .spawn(Cmd::new("poweroff -f").root(), Limits::default())
        .unwrap();
    println!("poweroff -f answered {:?}", off.wait());
    // Within the keeper's 1 s sweep: this open is the call that finds the end.
    let again = sbs.open("a").unwrap();
    assert_eq!(again.opened(), Some(Opened::Fresh));
    assert_eq!(stdout(&again, "echo back"), "back\n");
    sbs.shutdown();
}

#[test]
fn owner_close_ends_its_sandboxes_and_later_calls_are_owner_closed() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let x = sbs.owner(spec("x")).unwrap();
    let a = x.open("a").unwrap();
    x.open("b").unwrap();
    let kept = sbs.open("a").unwrap();
    assert_eq!(sbs.stats().live, 3);
    x.close();
    assert_eq!(sbs.stats().live, 1);
    assert_eq!(x.open("c").unwrap_err(), Error::OwnerClosed);
    assert_eq!(
        a.run("true", Limits::default()).unwrap_err(),
        Error::OwnerClosed
    );
    assert_eq!(x.list().unwrap_err(), Error::OwnerClosed);
    x.close();
    assert_eq!(stdout(&kept, "echo kept"), "kept\n");
    sbs.shutdown();
}

#[test]
fn shutdown_ends_everything() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    sbs.open("a").unwrap();
    sbs.owner(spec("y")).unwrap().open("b").unwrap();
    assert_eq!(sbs.stats().live, 2);
    sbs.shutdown();
    assert_eq!(sbs.stats().live, 0);
}

#[test]
fn prepare_after_shutdown_is_owner_closed() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    sbs.shutdown();
    assert_eq!(sbs.prepare(), Err(Error::OwnerClosed));
    assert_eq!(sbs.stats().bases_built, 0);
}

/// A base whose `prepare` runs for 40 s, its first open started on a thread of its own.
fn building(
    open: impl FnOnce() -> Result<(), Error> + Send + 'static,
) -> thread::JoinHandle<Result<(), Error>> {
    let opening = thread::spawn(open);
    // The build is under way (its boot or its `prepare`).
    thread::sleep(Duration::from_secs(2));
    opening
}

fn slow_base(c: &mut Config) {
    c.prepare = "sleep 600".into();
    c.prepare_time_limit = Duration::from_secs(40);
}

#[test]
fn shutdown_during_a_base_build_stops_it() {
    let Some(sbs) = sandboxes(slow_base) else {
        return;
    };
    let opening = building({
        let sbs = sbs.clone();
        move || sbs.open("a").map(drop)
    });
    let began = Instant::now();
    sbs.shutdown();
    let took = began.elapsed();
    assert!(
        took < slack(Duration::from_secs(5)),
        "shutdown took {took:?}"
    );
    assert!(opening.join().unwrap().is_err());
    assert_eq!(sbs.stats().live, 0);
}

#[test]
fn owner_close_does_not_wait_for_a_base_build() {
    let Some(sbs) = sandboxes(slow_base) else {
        return;
    };
    let x = sbs.owner(spec("x")).unwrap();
    let opening = building({
        let x = x.clone();
        move || x.open("a").map(drop)
    });
    let began = Instant::now();
    x.close();
    let took = began.elapsed();
    assert!(took < slack(Duration::from_secs(2)), "close took {took:?}");
    assert_eq!(x.open("b").unwrap_err(), Error::OwnerClosed);
    sbs.shutdown();
    assert!(opening.join().unwrap().is_err());
    assert_eq!(sbs.stats().live, 0);
}

#[test]
fn shutdown_waits_for_a_dropped_owners_close() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let y = sbs.owner(spec("y")).unwrap();
    y.open("a").unwrap();
    assert_eq!(sbs.stats().live, 1);
    // The keeper closes `y` on a job thread of its own; shutdown waits for that close too.
    drop(y);
    thread::sleep(Duration::from_millis(20));
    sbs.shutdown();
    assert_eq!(sbs.stats().live, 0);
}

#[test]
fn the_shell_state_lives_in_guest_state_dir() {
    for dir in ["/run/wks-test", "/run/wasmkernel-sandbox"] {
        let Some(sbs) = sandboxes(|c| c.guest_state_dir = dir.into()) else {
            return;
        };
        let a = sbs.open("a").unwrap();
        stdout(&a, "cd /tmp");
        let listed = stdout(&a, Cmd::new(format!("ls {dir}")).root());
        assert!(listed.lines().any(|l| l == "state.user"), "{dir}: {listed}");
        assert_eq!(stdout(&a, "pwd"), "/tmp\n");
        sbs.shutdown();
    }
}

#[test]
fn the_guests_threads_max_is_the_configured_value() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let a = sbs.open("a").unwrap();
    let max = stdout(&a, Cmd::new("cat /proc/sys/kernel/threads-max").root());
    assert_eq!(max, "480\n");
    sbs.shutdown();
}

#[test]
fn the_base_lets_rcus_first_scan_wait_no_jiffy() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let a = sbs.open("a").unwrap();
    let file = "/sys/module/rcutree/parameters/jiffies_till_first_fqs";
    assert_eq!(stdout(&a, Cmd::new(format!("cat {file}")).root()), "0\n");
    sbs.shutdown();
}
