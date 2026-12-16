// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The cap on a guest's live tasks (`Options::max_tasks`) and the count behind it, on the real
//! kernel at `WASMKERNEL_TEST_CPUS` (default 2). Its tests run one at a time, so the process's
//! thread count is the cap test's.

#[allow(dead_code)] // `panic_round` is the guest panic tests'
mod common;

use std::sync::{Mutex, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

use wasmkernel::{Command, Exit, User, process_thread_count};

/// One test at a time: the other test's machine would move the thread count.
static ONE: Mutex<()> = Mutex::new(());

/// A root fork bomb past `threads-max`'s default, so only the host's cap stops it.
const BOMB: &str = "echo 100000 > /proc/sys/kernel/threads-max; i=0; \
    while [ $i -lt 400 ]; do sleep 60 & i=$((i+1)); done; wait";

fn cpus() -> u32 {
    std::env::var("WASMKERNEL_TEST_CPUS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2)
}

/// An upper time bound, tripled in a debug build: its races are tested there, not its speed.
fn slack(d: Duration) -> Duration {
    if cfg!(debug_assertions) { d * 3 } else { d }
}

fn root() -> User {
    User::Name("root".into())
}

#[test]
fn a_guest_past_max_tasks_ends_the_machine() {
    let _one = ONE.lock().unwrap_or_else(PoisonError::into_inner);
    let Some(set) = common::Set::from_env() else {
        return;
    };
    let cpus = cpus();
    set.warm_up(cpus);
    let baseline = common::settled_threads();
    let (m, log) = set.start(cpus, |o| o.max_tasks = Some(128));
    let bomb = Command::new("/bin/sh").args(["-c", BOMB]).user(root());
    let began = Instant::now();
    // The session ends only with the machine, which its guest ends: waited for on a thread that
    // holds no `Machine`, so the drop below stops a machine the cap never ended.
    let exec = match m.spawn(&bomb) {
        Ok(mut p) => thread::spawn(move || drop(p.wait())),
        Err(_) => thread::spawn(|| {}),
    };
    let exit = m.wait_timeout(slack(Duration::from_secs(30)));
    let took = began.elapsed();
    drop(m);
    let deadline = Instant::now() + slack(Duration::from_secs(3));
    while !exec.is_finished() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    let text = log.text();
    assert!(exec.is_finished(), "the exec did not end: {text}");
    exec.join().unwrap();
    let threads = || process_thread_count().expect("this process's thread count");
    while threads() != baseline && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    let exit = exit.unwrap_or_else(|| panic!("the machine still runs: {text}"));
    assert_eq!(exit.code, 255, "{exit:?}: {text}");
    let why = "the guest has more than 128 tasks (max_tasks)";
    assert!(exit.reason.contains(why), "{exit:?}: {text}");
    assert!(text.contains(&format!("[host] fatal: {why}\n")), "{text}");
    assert_eq!(
        threads(),
        baseline,
        "threads after the end; the log:\n{text}"
    );
    println!(
        "task cap: the machine ended {} ms after the exec at {cpus} CPUs",
        took.as_millis()
    );
}

#[test]
fn live_tasks_counts_guest_tasks() {
    let _one = ONE.lock().unwrap_or_else(PoisonError::into_inner);
    let Some(set) = common::Set::from_env() else {
        return;
    };
    let cpus = cpus();
    let (m, log) = set.start(cpus, |o| o.max_tasks = None);
    let started = m.live_tasks();
    assert!(started > 0, "{}", log.text());
    // kwtty answers once init runs: the count after it is the booted guest's.
    let up = m.exec(&Command::new("/bin/sh").args(["-c", "true"]).user(root()));
    assert!(up.is_ok(), "{up:?} {}", log.text());
    let booted = m.live_tasks();
    let sleeps = Command::new("/bin/sh")
        .args(["-c", "sleep 30 & sleep 30 & sleep 30 & wait"])
        .user(root());
    let p = m.spawn(&sleeps);
    assert!(p.is_ok(), "{:?} {}", p.as_ref().err(), log.text());
    let deadline = Instant::now() + slack(Duration::from_secs(2));
    let mut now = m.live_tasks();
    while now < booted + 3 && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
        now = m.live_tasks();
    }
    println!(
        "live tasks at {cpus} CPUs: {started} at the start, {booted} booted, {now} with three sleeps"
    );
    assert!(now >= booted + 3, "{now} live, {booted} before the spawn");
    let end = Exit {
        code: 0,
        reason: "counted".into(),
    };
    assert_eq!(m.stop(end).code, 0, "{}", log.text());
    drop(p);
}
