// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Commands, their exits, caps, env and cwd, and the shell state (L2).

mod common;

use std::sync::OnceLock;
use std::time::Duration;

use common::{config, stdout, test_set};
use wasmkernel_sandbox::{
    Cmd, Error, Exit, Limit, Limits, Output, Owner, OwnerSpec, Sandbox, Sandboxes,
};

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
    let owner = sbs
        .owner(OwnerSpec {
            save_key: test.into(),
            labels: Vec::new(),
        })
        .unwrap();
    let sb = owner.open("a").unwrap();
    Some((owner, sb))
}

fn run(sb: &Sandbox, cmd: impl Into<Cmd>) -> Output {
    sb.run(cmd, Limits::default()).unwrap()
}

fn exit(sb: &Sandbox, cmd: impl Into<Cmd>) -> Exit {
    run(sb, cmd).exit
}

#[test]
fn exits_are_status_and_signal() {
    let Some((owner, sb)) = sandbox("exits") else {
        return;
    };
    assert_eq!(exit(&sb, "true"), Exit::Status(0));
    assert_eq!(stdout(&sb, "echo hi"), "hi\n");
    assert_eq!(exit(&sb, "exit 3"), Exit::Status(3));
    assert_eq!(exit(&sb, "kill -KILL $$"), Exit::Signal(9));
    owner.close();
}

#[test]
fn output_past_a_call_cap_is_truncated() {
    let Some((owner, sb)) = sandbox("call-cap") else {
        return;
    };
    let limits = Limits {
        output_bytes: Some(524_288),
        ..Limits::default()
    };
    let out = sb.run("head -c 1048576 /dev/zero", limits).unwrap();
    assert_eq!(
        (out.exit, out.stdout.len(), out.truncated),
        (Exit::Status(0), 524_288, true)
    );
    let out = sb.run("echo small", limits).unwrap();
    assert_eq!((out.stdout, out.truncated), (b"small\n".to_vec(), false));
    owner.close();
}

#[test]
fn a_call_cannot_raise_the_output_cap() {
    let Some((owner, sb)) = sandbox("raise-cap") else {
        return;
    };
    let limits = Limits {
        output_bytes: Some(2 << 20),
        ..Limits::default()
    };
    let out = sb.run("head -c 3145728 /dev/zero", limits).unwrap();
    assert_eq!(
        (out.exit, out.stdout.len(), out.truncated),
        (Exit::Status(0), 1_048_576, true)
    );
    owner.close();
}

#[test]
fn env_and_cwd_apply() {
    let Some((owner, sb)) = sandbox("env-cwd") else {
        return;
    };
    let cmd = Cmd::new("pwd; echo $A").cwd("/etc").env("A", "1");
    assert_eq!(stdout(&sb, cmd), "/etc\n1\n");
    owner.close();
}

#[test]
fn a_bad_env_name_is_refused_with_part_1s_text() {
    let Some((owner, sb)) = sandbox("bad-env") else {
        return;
    };
    let cmd = Cmd::new("true").env("A-B", "1");
    assert_eq!(
        sb.run(cmd, Limits::default()).unwrap_err(),
        Error::Other("env: A-B is not a shell variable name".into())
    );
    owner.close();
}

#[test]
fn a_time_over_the_max_is_limit_reached() {
    let Some((owner, sb)) = sandbox("time-max") else {
        return;
    };
    let limits = Limits::time(Duration::from_secs(601));
    assert_eq!(
        sb.run("true", limits).unwrap_err(),
        Error::LimitReached(Limit::TimeLimit)
    );
    let at_max = Limits::time(Duration::from_secs(600));
    assert_eq!(sb.run("true", at_max).unwrap().exit, Exit::Status(0));
    owner.close();
}

#[test]
fn stdin_reaches_the_command() {
    let Some((owner, sb)) = sandbox("stdin") else {
        return;
    };
    let cmd = Cmd::new("cat; echo end").stdin(b"from stdin\n".to_vec());
    assert_eq!(stdout(&sb, cmd), "from stdin\nend\n");
    owner.close();
}

#[test]
fn a_command_runs_as_user_unless_root() {
    let Some((owner, sb)) = sandbox("who") else {
        return;
    };
    assert_eq!(stdout(&sb, "id -un"), "user\n");
    assert_eq!(stdout(&sb, Cmd::new("id -un").root()), "root\n");
    owner.close();
}

#[test]
fn the_shell_state_stays_between_commands() {
    let Some((owner, sb)) = sandbox("shell-stays") else {
        return;
    };
    stdout(&sb, "cd /tmp && export A=1 && B=2");
    assert_eq!(stdout(&sb, "pwd; echo $A $B"), "/tmp\n1 2\n");
    // A child sees the exported one only.
    assert_eq!(stdout(&sb, "sh -c 'echo \"[$A] [$B]\"'"), "[1] []\n");
    owner.close();
}

#[test]
fn fresh_ignores_and_replaces_the_state() {
    let Some((owner, sb)) = sandbox("shell-fresh") else {
        return;
    };
    stdout(&sb, "cd /tmp && export A=1");
    let fresh = Cmd::new("pwd; echo \"[$A]\"").fresh();
    assert_eq!(stdout(&sb, fresh), "/home/user\n[]\n");
    assert_eq!(stdout(&sb, "pwd; echo \"[$A]\""), "/home/user\n[]\n");
    owner.close();
}

#[test]
fn the_exit_status_survives_the_wrapper() {
    let Some((owner, sb)) = sandbox("shell-status") else {
        return;
    };
    for (text, want) in [
        ("exit 3", Exit::Status(3)),
        ("false", Exit::Status(1)),
        ("(exit 7)", Exit::Status(7)),
        ("true", Exit::Status(0)),
    ] {
        assert_eq!(exit(&sb, text), want, "{text}");
    }
    owner.close();
}

#[test]
fn root_and_user_have_their_own_state() {
    let Some((owner, sb)) = sandbox("shell-users") else {
        return;
    };
    stdout(&sb, "cd /tmp && export A=u");
    assert_eq!(stdout(&sb, Cmd::new("cd /etc && export A=r").root()), "");
    assert_eq!(stdout(&sb, "pwd; echo $A"), "/tmp\nu\n");
    assert_eq!(stdout(&sb, Cmd::new("pwd; echo $A").root()), "/etc\nr\n");
    owner.close();
}

#[test]
fn hostile_values_survive_the_state_file() {
    let Some((owner, sb)) = sandbox("shell-hostile") else {
        return;
    };
    // Quotes, `$`, `\`, newlines, a line that looks like a special name, and code.
    let value = "a'b\"c$x\\d\nPPID=1 $(echo no) `echo no`\n";
    // `Q` plain, `E` exported, both read from stdin byte for byte.
    let set_them = "Q=$(cat; echo .); Q=${Q%.}; E=$Q; export E";
    assert_eq!(stdout(&sb, Cmd::new(set_them).stdin(value.as_bytes())), "");
    assert_eq!(stdout(&sb, "printf %s \"$Q\""), value);
    assert_eq!(stdout(&sb, "sh -c 'printf %s \"$E\"'"), value);
    stdout(&sb, "mkdir \"/tmp/a'b c\" && cd \"/tmp/a'b c\"");
    assert_eq!(stdout(&sb, "pwd"), "/tmp/a'b c\n");
    assert_eq!(stdout(&sb, "printf %s \"$Q\""), value);
    owner.close();
}
