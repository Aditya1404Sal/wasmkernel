// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The guest's task cap (L11): the guest's `threads-max` stops a fork bomb below the host's
//! `max_tasks`, and past it the host ends that sandbox alone. The only test of its binary, so the
//! process's thread count is this test's.

mod common;

use std::thread;
use std::time::{Duration, Instant};

use common::{config, eventually, slack, stdout, test_set};
use wasmkernel_sandbox::{Cmd, Error, Exit, Limits, Sandbox, Sandboxes, Stream};

/// A thousand background sleeps.
const BOMB: &str = "i=0; while [ $i -lt 1000 ]; do sleep 60 & i=$((i+1)); done";
/// A refused fork, as busybox ash says it.
const EAGAIN: &str = "Resource temporarily unavailable";
const CAPPED: &str = "the guest has more than 512 tasks (max_tasks)";
/// glibc's malloc heaps split and merge as threads come and go: up to 4 lines in 16 runs in the
/// VM, with no mapping of the ended machine left. A leak would be hundreds.
#[cfg(target_os = "linux")]
const MALLOC_DRIFT: usize = 8;

fn threads() -> u32 {
    wasmkernel::process_thread_count().expect("this process's thread count")
}

/// The thread count once it has held for 500 ms (5 s at most).
fn settled_threads() -> u32 {
    let end = Instant::now() + Duration::from_secs(5);
    let (mut n, mut since) = (threads(), Instant::now());
    while since.elapsed() < Duration::from_millis(500) && Instant::now() < end {
        thread::sleep(Duration::from_millis(10));
        let now = threads();
        if now != n {
            (n, since) = (now, Instant::now());
        }
    }
    n
}

/// Runs the bomb `cmd` (ash exits at the first refused fork), then kills the sleeps it leaves in
/// its process group and waits until the guest is below `threads-max` again. Its stderr and exit.
fn bomb(sb: &Sandbox, cmd: Cmd) -> (String, Result<Exit, Error>) {
    let mut running = sb
        .spawn(cmd, Limits::time(slack(Duration::from_secs(60))))
        .unwrap();
    // kwtty's setsid makes the command's pid its group id.
    let group = running.pid();
    let mut err = Vec::new();
    let exit = running.drive(|stream, bytes| {
        if stream == Stream::Stderr {
            err.extend_from_slice(bytes);
        }
    });
    // kwtty can fork the kill once the guest has released the bomb's shell: until then, again.
    let kill = || {
        let cmd = Cmd::new(format!("kill -KILL -- -{group}")).root();
        sb.run(cmd, Limits::default())
    };
    let killed = eventually(slack(Duration::from_secs(10)), || kill().is_ok());
    assert!(killed, "the bomb's group stays: {:?}", kill());
    // The killed sleeps hold threads-max until init reaps them: a fork works again after.
    let echo = || sb.run(Cmd::new("echo ok").root(), Limits::default());
    let forks = eventually(slack(Duration::from_secs(10)), || {
        echo().is_ok_and(|out| out.exit == Exit::Status(0))
    });
    assert!(forks, "no fork after the bomb's kill: {:?}", echo());
    (String::from_utf8_lossy(&err).into_owned(), exit)
}

#[cfg(target_os = "linux")]
fn map_lines() -> usize {
    std::fs::read_to_string("/proc/self/maps")
        .unwrap()
        .lines()
        .count()
}

#[test]
fn a_fork_bomb_meets_threads_max_then_the_host_cap() {
    let Some(set) = test_set() else { return };
    let sbs = Sandboxes::new(config(&set)).unwrap();
    let b = sbs.open("b").unwrap();
    assert_eq!(stdout(&b, "echo ok"), "ok\n");

    // As the user: the guest refuses the fork, and the sandbox runs on.
    let u = sbs.open("u").unwrap();
    let (err, exit) = bomb(&u, Cmd::new(BOMB));
    assert!(err.contains(EAGAIN), "{exit:?}: {err}");
    assert_eq!(stdout(&u, "echo ok"), "ok\n");
    u.close().unwrap();

    // As root, threads-max as the base set it: the headroom keeps the host's cap out of reach.
    let r = sbs.open("r").unwrap();
    let (err, exit) = bomb(&r, Cmd::new(BOMB).root());
    assert!(err.contains(EAGAIN), "{exit:?}: {err}");
    assert_eq!(stdout(&r, Cmd::new("echo ok").root()), "ok\n");
    r.close().unwrap();

    // As root past threads-max: the host's cap ends this sandbox, and only this one.
    let baseline = settled_threads();
    #[cfg(target_os = "linux")]
    let maps_baseline = map_lines();
    let x = sbs.open("x").unwrap();
    let raised = format!("echo 100000 > /proc/sys/kernel/threads-max; {BOMB}");
    let ran = x.run(
        Cmd::new(raised).root(),
        Limits::time(slack(Duration::from_secs(60))),
    );
    match x.run("echo ok", Limits::default()) {
        Err(Error::SandboxEnded(why)) => assert!(why.contains(CAPPED), "{why}"),
        other => panic!("the bomb: {ran:?}; then: {other:?}"),
    }
    let back = eventually(slack(Duration::from_secs(5)), || threads() == baseline);
    assert!(back, "{} threads, baseline {baseline}", threads());
    // Read before `b` runs again: its new tasks and JIT code map too.
    #[cfg(target_os = "linux")]
    {
        let now = map_lines();
        let bound = (maps_baseline / 100).max(MALLOC_DRIFT);
        assert!(
            now.abs_diff(maps_baseline) <= bound,
            "{now} mappings, baseline {maps_baseline}"
        );
    }
    assert_eq!(stdout(&b, "echo ok"), "ok\n");
    sbs.shutdown();
}
