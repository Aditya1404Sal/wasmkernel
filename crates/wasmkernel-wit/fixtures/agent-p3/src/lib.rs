// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A test agent that drives every function of the sandbox WIT through `wasmkernel-guest`.
//!
//! Ops, with `args` and `data` (the answer is bytes; an error is `<case>` or `<case>: <text>`):
//!   - `open N` -> `fresh|running|restored`.
//!   - `run N SCRIPT [TIMEOUT_MS] [root]` -> `<exit>\n`, then `u32 BE len, stdout, u32 BE len, stderr`.
//!   - `stream N SCRIPT [TIMEOUT_MS]` -> stdout, then `\n[exit: <exit>]\n`.
//!   - `stream-drop N SCRIPT` -> `dropped`; `cancel-run N SCRIPT AFTER_MS` -> `cancelled`.
//!   - `interrupt N` -> the count; `write N PATH [root]` (data = file) -> empty; `read N PATH [root]` -> bytes.
//!   - `save N` -> the size; `fork N NEW`, `close N`, `delete-saved N` -> empty.
//!   - `list` -> lines `name state saved-bytes|-`, sorted.

mod bindings {
    wit_bindgen::generate!({
        world: "agent-p3",
        path: "wit",
        generate_all,
        async: [
            "export:wasmkernel:agent-p3/ops@0.1.0#call",
            "import:wasi:clocks/monotonic-clock@0.3.0#wait-for",
        ],
    });
}

use std::time::Duration;

use bindings::exports::wasmkernel::agent_p3::ops::Guest;
use bindings::wasi::clocks::monotonic_clock;
use futures::future::{Either, select};
use wasmkernel_guest::{Cmd, Error, Exit, Limits, Opened, Sandbox, State, Who};

struct Component;

fn error_text(e: &Error) -> String {
    match e {
        Error::InvalidName(s) => format!("invalid-name: {s}"),
        Error::NoSuchSandbox => "no-such-sandbox".into(),
        Error::LimitReached(s) => format!("limit-reached: {s}"),
        Error::Busy(s) => format!("busy: {s}"),
        Error::SandboxEnded(s) => format!("sandbox-ended: {s}"),
        Error::NoSavedState => "no-saved-state".into(),
        Error::RestoreFailed(s) => format!("restore-failed: {s}"),
        Error::NotSupported(s) => format!("not-supported: {s}"),
        Error::FileError(s) => format!("file-error: {s}"),
        Error::FileTooLarge => "file-too-large".into(),
        Error::Other(s) => format!("other: {s}"),
    }
}

fn exit_text(e: &Exit) -> String {
    match e {
        Exit::Status(n) => format!("status {n}"),
        Exit::Signal(n) => format!("signal {n}"),
        Exit::TimedOut => "timed-out".into(),
        Exit::Interrupted => "interrupted".into(),
    }
}

fn state_text(s: &State) -> &'static str {
    match s {
        State::Running => "running",
        State::Suspended => "suspended",
        State::Ended => "ended",
        State::SavedOnly => "saved-only",
    }
}

/// The argument at `i`, or an `other` error that names it.
fn arg(args: &[String], i: usize, what: &str) -> Result<String, String> {
    args.get(i)
        .cloned()
        .ok_or_else(|| format!("other: missing {what}"))
}

fn number(args: &[String], i: usize, what: &str) -> Result<Option<u64>, String> {
    match args.get(i) {
        None => Ok(None),
        Some(text) => text
            .parse()
            .map(Some)
            .map_err(|_| format!("other: bad {what}")),
    }
}

fn who(args: &[String], i: usize) -> Who {
    if args.get(i).is_some_and(|a| a == "root") {
        Who::Root
    } else {
        Who::User
    }
}

fn cmd_of(args: &[String]) -> Result<(Cmd, Limits), String> {
    let mut cmd = Cmd::new(arg(args, 1, "script")?);
    if who(args, 3) == Who::Root {
        cmd = cmd.root();
    }
    let limits = match number(args, 2, "timeout")? {
        Some(ms) => Limits::time(Duration::from_millis(ms)),
        None => Limits::default(),
    };
    Ok((cmd, limits))
}

fn unit(r: Result<(), Error>) -> Result<Vec<u8>, String> {
    r.map(|()| Vec::new()).map_err(|e| error_text(&e))
}

async fn op(name: &str, args: &[String], data: Vec<u8>) -> Result<Vec<u8>, String> {
    let fail = |e: Error| error_text(&e);
    if name == "list" {
        let mut infos = wasmkernel_guest::list().await.map_err(fail)?;
        infos.sort_by(|a, b| a.name.cmp(&b.name));
        let lines: Vec<String> = infos
            .iter()
            .map(|i| {
                let saved = i
                    .saved_bytes
                    .map_or_else(|| "-".to_string(), |n| n.to_string());
                format!("{} {} {saved}", i.name, state_text(&i.state))
            })
            .collect();
        return Ok(lines.join("\n").into_bytes());
    }
    let sandbox_name = arg(args, 0, "name")?;
    if name == "delete-saved" {
        return unit(wasmkernel_guest::delete_saved(&sandbox_name).await);
    }
    if name == "open" {
        let sb = Sandbox::open(&sandbox_name).await.map_err(fail)?;
        let text = match sb.opened() {
            Some(Opened::Running) => "running",
            Some(Opened::Restored) => "restored",
            Some(Opened::Fresh) => "fresh",
            None => "other: no opened",
        };
        return Ok(text.into());
    }
    let sb = Sandbox::named(&sandbox_name);
    match name {
        "run" => {
            let (cmd, limits) = cmd_of(args)?;
            let out = sb.run(cmd, limits).await.map_err(fail)?;
            let mut body = format!("{}\n", exit_text(&out.exit)).into_bytes();
            for part in [&out.stdout, &out.stderr] {
                body.extend((part.len() as u32).to_be_bytes());
                body.extend(part);
            }
            Ok(body)
        }
        "stream" => {
            let (cmd, limits) = cmd_of(args)?;
            let mut running = sb.spawn(cmd, limits).await.map_err(fail)?;
            let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
            futures::join!(
                read_to_end(&mut running.stdout, &mut stdout),
                read_to_end(&mut running.stderr, &mut stderr),
            );
            let exit = running.wait().await.map_err(fail)?;
            stdout.extend(format!("\n[exit: {}]\n", exit_text(&exit)).into_bytes());
            Ok(stdout)
        }
        "stream-drop" => {
            let (cmd, limits) = cmd_of(args)?;
            drop(sb.spawn(cmd, limits).await.map_err(fail)?);
            Ok(b"dropped".to_vec())
        }
        "cancel-run" => {
            // The host's default time limit: only the cancel may end it.
            let cmd = Cmd::new(arg(args, 1, "script")?);
            let after = number(args, 2, "after")?.unwrap_or(0);
            let run = std::pin::pin!(sb.run(cmd, Limits::default()));
            let wait = std::pin::pin!(monotonic_clock::wait_for(after.saturating_mul(1_000_000)));
            match select(run, wait).await {
                Either::Left((Ok(_), _)) => Ok(b"finished".to_vec()),
                Either::Left((Err(e), _)) => Err(error_text(&e)),
                // Dropping the pinned run future cancels its subtask.
                Either::Right(_) => Ok(b"cancelled".to_vec()),
            }
        }
        "interrupt" => sb
            .interrupt()
            .await
            .map(|n| n.to_string().into_bytes())
            .map_err(fail),
        "write" => unit(
            sb.write_file(&arg(args, 1, "path")?, &data, who(args, 2))
                .await,
        ),
        "read" => sb
            .read_file(&arg(args, 1, "path")?, who(args, 2))
            .await
            .map_err(fail),
        "save" => sb
            .save()
            .await
            .map(|n| n.to_string().into_bytes())
            .map_err(fail),
        "fork" => sb
            .fork(&arg(args, 1, "new name")?)
            .await
            .map(|_| Vec::new())
            .map_err(fail),
        "close" => unit(sb.close().await),
        other => Err(format!("other: unknown op {other}")),
    }
}

async fn read_to_end(reader: &mut wit_bindgen::StreamReader<u8>, into: &mut Vec<u8>) {
    loop {
        let (result, chunk) = reader.read(Vec::with_capacity(16 * 1024)).await;
        into.extend(chunk);
        if !matches!(result, wit_bindgen::StreamResult::Complete(_)) {
            break;
        }
    }
}

impl Guest for Component {
    async fn call(name: String, args: Vec<String>, data: Vec<u8>) -> Result<Vec<u8>, String> {
        op(&name, &args, data).await
    }
}

bindings::export!(Component with_types_in bindings);
