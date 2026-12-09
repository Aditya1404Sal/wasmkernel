// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Time limits, interrupt and kill, the running cap, and machines that end by themselves (L7).

mod common;

use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

use common::{config, eventually, ps, slack, stdout, test_set};
use wasmkernel_sandbox::{
    Cmd, Config, Error, Exit, Info, Limit, Limits, Owner, OwnerSpec, Sandbox, Sandboxes, StateView,
    Who,
};

fn secs(n: u64) -> Duration {
    Duration::from_secs(n)
}

fn ms(n: u64) -> Duration {
    Duration::from_millis(n)
}

fn spec(key: &str) -> OwnerSpec {
    OwnerSpec {
        save_key: key.into(),
        labels: Vec::new(),
    }
}

/// One `Sandboxes` (one base) for the tests that keep the default limits; an owner per test.
fn sandbox(test: &str) -> Option<(Owner, Sandbox)> {
    static SHARED: OnceLock<Option<Sandboxes>> = OnceLock::new();
    let sbs = SHARED
        .get_or_init(|| {
            let mut c = config(&test_set()?);
            c.limits.max_sandboxes = 32;
            Some(Sandboxes::new(c).unwrap())
        })
        .as_ref()?;
    let owner = sbs.owner(spec(test)).unwrap();
    let sb = owner.open("a").unwrap();
    Some((owner, sb))
}

/// A `Sandboxes` of its own, for a test that changes a limit or counts live sandboxes.
fn sandboxes(edit: impl FnOnce(&mut Config)) -> Option<Sandboxes> {
    let mut c = config(&test_set()?);
    edit(&mut c);
    Some(Sandboxes::new(c).unwrap())
}

/// Runs `cmd` on a thread of its own; its output and when it returned.
fn run_in_background(
    sb: &Sandbox,
    cmd: &'static str,
    limits: Limits,
) -> thread::JoinHandle<(Result<wasmkernel_sandbox::Output, Error>, Instant)> {
    let sb = sb.clone();
    thread::spawn(move || {
        let out = sb.run(cmd, limits);
        (out, Instant::now())
    })
}

#[test]
fn a_time_limit_ends_a_command_with_timed_out() {
    let Some((owner, sb)) = sandbox("time-limit") else {
        return;
    };
    let began = Instant::now();
    let out = sb.run("sleep 30", Limits::time(secs(2))).unwrap();
    let took = began.elapsed();
    assert_eq!(out.exit, Exit::TimedOut, "{out:?}");
    assert!(took >= secs(2) && took < slack(secs(3)), "took {took:?}");
    owner.close();
}

#[test]
fn interrupt_from_another_thread_ends_it_within_1_s() {
    let Some((owner, sb)) = sandbox("interrupt") else {
        return;
    };
    assert_eq!(sb.interrupt(), Ok(0));
    let running = run_in_background(&sb, "sleep 30", Limits::time(secs(60)));
    thread::sleep(ms(500));
    assert_eq!(sb.interrupt(), Ok(1));
    let at = Instant::now();
    let (out, returned) = running.join().unwrap();
    assert_eq!(out.unwrap().exit, Exit::Interrupted);
    let took = returned.saturating_duration_since(at);
    assert!(took < slack(secs(1)), "took {took:?}");
    owner.close();
}

#[test]
fn a_compound_script_and_its_background_child_leave_no_process() {
    let Some((owner, sb)) = sandbox("compound") else {
        return;
    };
    let script = "cd /tmp && sleep 31 & cd /tmp && sleep 30; echo after";

    let out = sb.run(script, Limits::time(secs(2))).unwrap();
    assert_eq!(out.exit, Exit::TimedOut, "{out:?}");
    assert!(!String::from_utf8_lossy(&out.stdout).contains("after"));
    let ps_now = ps(&sb);
    assert!(
        !ps_now.contains("sleep 3"),
        "after the time limit:\n{ps_now}"
    );

    let running = run_in_background(&sb, script, Limits::time(secs(60)));
    thread::sleep(ms(500));
    assert_eq!(sb.interrupt(), Ok(1));
    let out = running.join().unwrap().0.unwrap();
    assert_eq!(out.exit, Exit::Interrupted, "{out:?}");
    assert!(!String::from_utf8_lossy(&out.stdout).contains("after"));
    let ps_now = ps(&sb);
    assert!(
        !ps_now.contains("sleep 3"),
        "after the interrupt:\n{ps_now}"
    );
    owner.close();
}

#[test]
fn an_undriven_running_still_stops_at_its_limit() {
    let Some((owner, sb)) = sandbox("undriven") else {
        return;
    };
    let began = Instant::now();
    let running = sb.spawn("sleep 30", Limits::time(secs(2))).unwrap();
    thread::sleep((began + secs(2) + slack(secs(1))).saturating_duration_since(Instant::now()));
    let ps_now = ps(&sb);
    assert!(!ps_now.contains("sleep 30"), "at 3 s:\n{ps_now}");
    let at = Instant::now();
    assert_eq!(running.wait(), Ok(Exit::TimedOut));
    let took = at.elapsed();
    assert!(took < slack(ms(500)), "wait took {took:?}");
    owner.close();
}

#[test]
fn kill_ends_one_command_as_interrupted() {
    let Some((owner, sb)) = sandbox("kill") else {
        return;
    };
    let one = sb.spawn("sleep 30", Limits::time(secs(60))).unwrap();
    let two = sb.spawn("sleep 29", Limits::time(secs(60))).unwrap();
    assert!(one.pid() != two.pid() && one.pid() > 0);
    one.kill();
    let at = Instant::now();
    assert_eq!(one.wait(), Ok(Exit::Interrupted));
    assert!(at.elapsed() < slack(secs(1)), "{:?}", at.elapsed());
    let ps_now = ps(&sb);
    assert!(
        !ps_now.contains("sleep 30") && ps_now.contains("sleep 29"),
        "{ps_now}"
    );
    two.kill();
    assert_eq!(two.wait(), Ok(Exit::Interrupted));
    owner.close();
}

#[test]
fn max_running_per_sandbox_is_limit_reached() {
    let Some(sbs) = sandboxes(|c| c.limits.max_running_per_sandbox = 1) else {
        return;
    };
    let sb = sbs.open("a").unwrap();
    let running = sb.spawn("sleep 30", Limits::time(secs(60))).unwrap();
    let refused = Error::LimitReached(Limit::RunningPerSandbox);
    assert_eq!(sb.run("true", Limits::default()).unwrap_err(), refused);
    assert_eq!(sb.spawn("true", Limits::default()).unwrap_err(), refused);
    assert_eq!(
        sb.read_file("/etc/hostname", Who::User).unwrap_err(),
        refused
    );
    assert_eq!(sb.interrupt(), Ok(1));
    assert_eq!(running.wait(), Ok(Exit::Interrupted));
    assert_eq!(stdout(&sb, "echo next"), "next\n");
    sbs.shutdown();
}

#[test]
fn a_timed_out_command_keeps_the_state_from_before_it() {
    let Some((owner, sb)) = sandbox("state-kept") else {
        return;
    };
    stdout(&sb, "cd /tmp");
    let out = sb.run("cd / && sleep 30", Limits::time(secs(2))).unwrap();
    assert_eq!(out.exit, Exit::TimedOut, "{out:?}");
    assert_eq!(stdout(&sb, "pwd"), "/tmp\n");
    owner.close();
}

#[test]
fn a_file_call_past_the_default_limit_is_file_error() {
    let Some(sbs) = sandboxes(|c| c.limits.default_time_limit = secs(2)) else {
        return;
    };
    let sb = sbs.open("a").unwrap();
    stdout(&sb, "mkfifo /tmp/fifo");
    let began = Instant::now();
    assert_eq!(
        sb.read_file("/tmp/fifo", Who::User).unwrap_err(),
        Error::FileError("timed out".into())
    );
    let took = began.elapsed();
    assert!(took >= secs(2) && took < slack(secs(3)), "took {took:?}");

    // Ruling 20's other half: an interrupt.
    let reading = {
        let sb = sb.clone();
        thread::spawn(move || sb.read_file("/tmp/fifo", Who::User))
    };
    thread::sleep(ms(500));
    assert_eq!(sb.interrupt(), Ok(1));
    assert_eq!(
        reading.join().unwrap().unwrap_err(),
        Error::FileError("interrupted".into())
    );
    sbs.shutdown();
}

#[test]
fn a_slow_callback_does_not_delay_another_sandboxes_limit() {
    let Some((owner, a)) = sandbox("slow-callback") else {
        return;
    };
    let b = owner.open("b").unwrap();
    let slow = {
        let a = a.clone();
        thread::spawn(move || {
            let mut chunks = 0u32;
            let exit = a.run_with("yes | head -c 10000000", Limits::time(secs(5)), |_, _| {
                chunks += 1;
                thread::sleep(ms(100));
            });
            (exit, chunks)
        })
    };
    thread::sleep(ms(300));
    let began = Instant::now();
    let out = b.run("sleep 30", Limits::time(secs(2))).unwrap();
    let took = began.elapsed();
    assert_eq!(out.exit, Exit::TimedOut, "{out:?}");
    assert!(took >= secs(2) && took < slack(secs(3)), "took {took:?}");
    let (exit, chunks) = slow.join().unwrap();
    // The slow command's own limit holds too: 10 MB at one chunk per 100 ms takes far longer.
    assert_eq!(exit, Ok(Exit::TimedOut), "after {chunks} chunks");
    assert!(chunks > 1, "{chunks}");
    owner.close();
}

#[test]
fn an_ended_sandbox_frees_its_slot_without_a_call() {
    let Some(sbs) = sandboxes(|_| {}) else { return };
    let sb = sbs.open("a").unwrap();
    assert_eq!(sbs.stats().live, 1);
    let began = Instant::now();
    let running = sb
        .spawn(Cmd::new("poweroff -f").root(), Limits::default())
        .unwrap();
    let freed = eventually(slack(secs(2)), || sbs.stats().live == 0);
    assert!(
        freed,
        "live {} after {:?}",
        sbs.stats().live,
        began.elapsed()
    );
    assert_eq!(
        sbs.list().unwrap(),
        [Info {
            name: "a".into(),
            state: StateView::Ended,
            saved_bytes: None
        }]
    );
    drop(running);
    sbs.shutdown();
}
