// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Output as it comes, the poll fronts, and what dropping handles ends (L8).

mod common;

use std::future::poll_fn;
use std::io::Read;
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

use common::{block_on, config, eventually, ps, slack, stdout, test_set};
use wasmkernel_sandbox::{
    Cmd, Error, Exit, Limits, Output, Owner, OwnerSpec, Running, Sandbox, Sandboxes, Stream,
};

fn secs(n: u64) -> Duration {
    Duration::from_secs(n)
}

fn spec(key: &str) -> OwnerSpec {
    OwnerSpec {
        save_key: key.into(),
        labels: Vec::new(),
    }
}

/// One `Sandboxes` (one base) for the file; each test has an owner of its own.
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

/// Whether `sleep 30` is gone from the guest within `limit`.
fn sleep_gone(sb: &Sandbox, limit: Duration) -> bool {
    eventually(limit, || !ps(sb).contains("sleep 30"))
}

/// `sleep 30`, seen running.
fn sleeping(sb: &Sandbox) -> Running {
    let running = sb.spawn("sleep 30", Limits::time(secs(60))).unwrap();
    assert!(
        eventually(slack(secs(2)), || ps(sb).contains("sleep 30")),
        "sleep 30 never showed"
    );
    running
}

#[test]
fn run_with_gets_the_first_chunk_before_the_exit() {
    let Some((owner, sb)) = sandbox("first-chunk") else {
        return;
    };
    let script = "for i in 1 2 3 4 5 6 7 8 9 10; do echo $i; sleep 0.1; done";
    let mut chunks: Vec<(Instant, Stream, Vec<u8>)> = Vec::new();
    let exit = sb
        .run_with(script, Limits::default(), |stream, bytes| {
            chunks.push((Instant::now(), stream, bytes.to_vec()))
        })
        .unwrap();
    let returned = Instant::now();
    assert_eq!(exit, Exit::Status(0));
    let out: Vec<u8> = chunks
        .iter()
        .filter(|(_, stream, _)| *stream == Stream::Stdout)
        .flat_map(|(_, _, bytes)| bytes.clone())
        .collect();
    assert_eq!(
        String::from_utf8_lossy(&out),
        "1\n2\n3\n4\n5\n6\n7\n8\n9\n10\n"
    );
    let early = returned - chunks[0].0;
    assert!(
        early >= Duration::from_millis(500),
        "the first of {} chunks came {early:?} before the return",
        chunks.len()
    );
    owner.close();
}

#[test]
fn dropping_a_running_and_its_streams_kills_the_group() {
    let Some((owner, sb)) = sandbox("drop-all") else {
        return;
    };
    let mut running = sleeping(&sb);
    let out = running.take_stdout().unwrap();
    drop(running);
    // The stream still holds the command.
    thread::sleep(Duration::from_millis(300));
    let ps_now = ps(&sb);
    assert!(ps_now.contains("sleep 30"), "{ps_now}");
    drop(out);
    assert!(sleep_gone(&sb, slack(secs(1))), "{}", ps(&sb));
    owner.close();
}

#[test]
fn a_streaming_time_limit_gives_timed_out() {
    let Some((owner, sb)) = sandbox("stream-limit") else {
        return;
    };
    let script = "while true; do echo x; sleep 0.1; done";
    let mut running = sb.spawn(script, Limits::time(secs(2))).unwrap();
    let mut out = running.take_stdout().unwrap();
    let mut got = Vec::new();
    out.read_to_end(&mut got).unwrap();
    assert!(
        got.starts_with(b"x\nx\n") && got.iter().all(|b| matches!(b, b'x' | b'\n')),
        "{}",
        String::from_utf8_lossy(&got)
    );
    assert_eq!(running.wait(), Ok(Exit::TimedOut));
    owner.close();
}

#[test]
fn poll_output_runs_without_a_thread() {
    let Some((owner, sb)) = sandbox("poll-output") else {
        return;
    };
    let mut running = sb
        .spawn("echo a; echo b >&2; exit 7", Limits::default())
        .unwrap();
    let out = block_on(poll_fn(|cx| running.poll_output(cx))).unwrap();
    assert_eq!(
        out,
        Output {
            exit: Exit::Status(7),
            stdout: b"a\n".to_vec(),
            stderr: b"b\n".to_vec(),
            truncated: false,
        }
    );
    // `poll_wait` too: no output, the end.
    let mut running = sb.spawn("echo c; exit 3", Limits::default()).unwrap();
    assert_eq!(
        block_on(poll_fn(|cx| running.poll_wait(cx))),
        Ok(Exit::Status(3))
    );
    owner.close();
}

#[test]
fn a_polled_command_whose_sandbox_powers_off_ends_sandbox_ended() {
    let Some((owner, sb)) = sandbox("poll-poweroff") else {
        return;
    };
    let mut running = sb
        .spawn(Cmd::new("poweroff -f").root(), Limits::default())
        .unwrap();
    let t = Instant::now();
    let exit = block_on(poll_fn(|cx| running.poll_wait(cx)));
    // The exit is told before the session ends: no wait for a timer.
    assert!(
        matches!(&exit, Err(Error::SandboxEnded(why)) if why.starts_with("exit ")),
        "{exit:?}"
    );
    assert!(t.elapsed() < slack(secs(2)), "{:?}", t.elapsed());
    owner.close();
}

#[test]
fn the_taken_guard_keeps_the_command_until_dropped() {
    let Some((owner, sb)) = sandbox("guard") else {
        return;
    };
    let mut running = sleeping(&sb);
    let guard = running.take_guard();
    drop(running);
    thread::sleep(Duration::from_millis(500));
    let ps_now = ps(&sb);
    assert!(ps_now.contains("sleep 30"), "{ps_now}");
    drop(guard);
    assert!(sleep_gone(&sb, slack(secs(1))), "{}", ps(&sb));
    owner.close();
}

#[test]
fn dropping_every_owner_handle_closes_its_sandboxes() {
    let Some(set) = test_set() else { return };
    let sbs = Sandboxes::new(config(&set)).unwrap();
    let x = sbs.owner(spec("x")).unwrap();
    let a = x.open("a").unwrap();
    let b = x.clone().open("b").unwrap();
    assert_eq!(stdout(&a, "echo a"), "a\n");
    assert_eq!(sbs.stats().live, 2);
    drop((x, a, b));
    let closed = eventually(slack(secs(5)), || sbs.stats().live == 0);
    assert!(closed, "live {}", sbs.stats().live);
    // The `Sandboxes` and its default owner run on.
    let c = sbs.open("c").unwrap();
    assert_eq!(stdout(&c, "echo c"), "c\n");
    sbs.shutdown();
}
