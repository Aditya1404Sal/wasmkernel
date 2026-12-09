// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Between the library's types and the WIT's.

use std::time::Duration;

use wasmkernel_sandbox::{Cmd, Error, Info, Limit, Limits, Opened, Output, StateView, Who};

use crate::bindings::wasmkernel::sandbox::types as wit;

/// `Binding::new`'s names of the host limits.
pub(crate) fn limit_name(limit: Limit) -> &'static str {
    match limit {
        Limit::Sandboxes => "max-sandboxes",
        Limit::SandboxesPerOwner => "max-sandboxes-per-owner",
        Limit::SavedPerOwner => "max-saved-per-owner",
        Limit::RunningPerSandbox => "max-running-per-sandbox",
        Limit::TimeLimit => "max-time-limit-s",
        Limit::MapCount => "vm.max_map_count",
        _ => "a host limit",
    }
}

/// The WIT case of `e`; an owner that is closed or gone is `other(gone)`.
pub(crate) fn error(e: Error, limit_name: fn(Limit) -> &'static str, gone: &str) -> wit::Error {
    match e {
        Error::InvalidName(s) => wit::Error::InvalidName(s),
        Error::NoSuchSandbox => wit::Error::NoSuchSandbox,
        Error::LimitReached(l) => wit::Error::LimitReached(limit_name(l).into()),
        Error::Busy(s) => wit::Error::Busy(s),
        Error::SandboxEnded(s) => wit::Error::SandboxEnded(s),
        Error::NoSavedState => wit::Error::NoSavedState,
        Error::RestoreFailed(s) => wit::Error::RestoreFailed(s),
        Error::NotSupported(s) => wit::Error::NotSupported(s),
        Error::FileError(s) => wit::Error::FileError(s),
        Error::FileTooLarge => wit::Error::FileTooLarge,
        Error::OwnerClosed => wit::Error::Other(gone.into()),
        Error::Config(s) | Error::Other(s) => wit::Error::Other(s),
        Error::Kernel(e) => wit::Error::Other(e.to_string()),
        e => wit::Error::Other(e.to_string()),
    }
}

/// The command and its limits; `timeout-ms` 0 is refused as part 1 refused it.
pub(crate) fn command(c: wit::Command) -> Result<(Cmd, Limits), Error> {
    let limits = match c.timeout_ms {
        None => Limits::default(),
        Some(0) => return Err(Error::Other("timeout-ms must be at least 1".into())),
        Some(ms) => Limits::time(Duration::from_millis(u64::from(ms))),
    };
    let mut cmd = Cmd::new(c.script);
    if c.fresh {
        cmd = cmd.fresh();
    }
    if let Some(cwd) = c.cwd {
        cmd = cmd.cwd(cwd);
    }
    for (key, value) in c.env {
        cmd = cmd.env(key, value);
    }
    if c.root {
        cmd = cmd.root();
    }
    if let Some(stdin) = c.stdin {
        cmd = cmd.stdin(stdin);
    }
    Ok((cmd, limits))
}

pub(crate) fn who(root: bool) -> Who {
    if root { Who::Root } else { Who::User }
}

/// A fork's child runs, so `Forked` is `running`.
pub(crate) fn opened(o: Option<Opened>) -> wit::Opened {
    match o {
        Some(Opened::Fresh) => wit::Opened::Fresh,
        Some(Opened::Restored) => wit::Opened::Restored,
        _ => wit::Opened::Running,
    }
}

pub(crate) fn exit(e: wasmkernel_sandbox::Exit) -> wit::Exit {
    use wasmkernel_sandbox::Exit;
    match e {
        Exit::Status(n) => wit::Exit::Status(n),
        Exit::Signal(n) => wit::Exit::Signal(n),
        Exit::TimedOut => wit::Exit::TimedOut,
        Exit::Interrupted => wit::Exit::Interrupted,
    }
}

pub(crate) fn output(o: Output) -> wit::Output {
    wit::Output {
        exit: exit(o.exit),
        stdout: o.stdout,
        stderr: o.stderr,
        truncated: o.truncated,
    }
}

pub(crate) fn info(i: Info) -> wit::SandboxInfo {
    wit::SandboxInfo {
        name: i.name,
        state: match i.state {
            StateView::Running => wit::State::Running,
            StateView::Suspended => wit::State::Suspended,
            StateView::Ended => wit::State::Ended,
            StateView::SavedOnly => wit::State::SavedOnly,
        },
        saved_bytes: i.saved_bytes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wit_error(e: Error) -> wit::Error {
        error(e, limit_name, "gone")
    }

    fn spec(timeout_ms: Option<u32>) -> wit::Command {
        wit::Command {
            script: "echo hi".into(),
            fresh: false,
            cwd: None,
            env: Vec::new(),
            root: false,
            stdin: None,
            timeout_ms,
        }
    }

    #[test]
    fn errors_keep_their_cases_and_limits_their_names() {
        let same = [
            (
                Error::InvalidName("n".into()),
                wit::Error::InvalidName("n".into()),
            ),
            (Error::NoSuchSandbox, wit::Error::NoSuchSandbox),
            (Error::Busy("b".into()), wit::Error::Busy("b".into())),
            (
                Error::SandboxEnded("s".into()),
                wit::Error::SandboxEnded("s".into()),
            ),
            (Error::NoSavedState, wit::Error::NoSavedState),
            (
                Error::RestoreFailed("r".into()),
                wit::Error::RestoreFailed("r".into()),
            ),
            (
                Error::NotSupported("u".into()),
                wit::Error::NotSupported("u".into()),
            ),
            (
                Error::FileError("f".into()),
                wit::Error::FileError("f".into()),
            ),
            (Error::FileTooLarge, wit::Error::FileTooLarge),
            (Error::OwnerClosed, wit::Error::Other("gone".into())),
            (Error::Config("c".into()), wit::Error::Other("c".into())),
            (Error::Other("o".into()), wit::Error::Other("o".into())),
        ];
        for (e, want) in same {
            assert_eq!(wit_error(e), want);
        }
        let limits = [
            (Limit::Sandboxes, "max-sandboxes"),
            (Limit::SandboxesPerOwner, "max-sandboxes-per-owner"),
            (Limit::SavedPerOwner, "max-saved-per-owner"),
            (Limit::RunningPerSandbox, "max-running-per-sandbox"),
            (Limit::TimeLimit, "max-time-limit-s"),
            (Limit::MapCount, "vm.max_map_count"),
        ];
        for (l, name) in limits {
            let want = wit::Error::LimitReached(name.into());
            assert_eq!(wit_error(Error::LimitReached(l)), want);
        }
    }

    #[test]
    fn a_command_keeps_its_fields_and_timeout_0_is_refused() {
        let full = wit::Command {
            fresh: true,
            cwd: Some("/tmp".into()),
            env: vec![("K".into(), "V".into())],
            root: true,
            stdin: Some(vec![1, 2]),
            ..spec(Some(5))
        };
        let want = Cmd::new("echo hi")
            .fresh()
            .cwd("/tmp")
            .env("K", "V")
            .root()
            .stdin(vec![1, 2]);
        assert_eq!(
            command(full),
            Ok((want, Limits::time(Duration::from_millis(5))))
        );
        assert_eq!(
            command(spec(None)),
            Ok((Cmd::new("echo hi"), Limits::default()))
        );
        assert_eq!(
            command(spec(Some(0))),
            Err(Error::Other("timeout-ms must be at least 1".into()))
        );
    }

    #[test]
    fn forked_and_a_named_handle_are_running() {
        assert_eq!(opened(Some(Opened::Forked)), wit::Opened::Running);
        assert_eq!(opened(Some(Opened::Running)), wit::Opened::Running);
        assert_eq!(opened(None), wit::Opened::Running);
        assert_eq!(opened(Some(Opened::Fresh)), wit::Opened::Fresh);
        assert_eq!(opened(Some(Opened::Restored)), wit::Opened::Restored);
    }
}
