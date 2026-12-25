// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel guest crate: the sandbox WIT as a Rust API for agents built for `wasm32-wasip2` with p3 async.
//!
//! The shapes mirror the native `wasmkernel-sandbox` crate where the WIT allows.

use std::time::Duration;

use wit_bindgen::{FutureReader, StreamReader, StreamResult};

#[cfg(not(feature = "wasmcloud-names"))]
mod bindings {
    wit_bindgen::generate!({
        world: "sandbox",
        // a link to wasmkernel-wit's WIT, so that the published crate carries the file
        path: "wit/sandbox.wit",
        async: true,
    });
}
#[cfg(feature = "wasmcloud-names")]
mod bindings {
    wit_bindgen::generate!({
        world: "sandbox",
        path: "wit-wasmcloud/sandbox.wit",
        async: true,
    });
}

#[cfg(feature = "wasmcloud-names")]
use bindings::wasmcloud::sandbox::{sandboxes, types};
#[cfg(not(feature = "wasmcloud-names"))]
use bindings::wasmkernel::sandbox::{sandboxes, types};

// wit-bindgen gives `Error` its `Display` and `std::error::Error`.
pub use types::{Error, Exit, Opened, Output, SandboxInfo as Info, State};

/// Which user a command or a file call acts as.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Who {
    /// The image's user `user`.
    #[default]
    User,
    Root,
}

/// One command: a script for `/bin/sh` in the sandbox's shell state.
#[derive(Clone, Debug)]
pub struct Cmd {
    script: String,
    fresh: bool,
    cwd: Option<String>,
    env: Vec<(String, String)>,
    who: Who,
    stdin: Option<Vec<u8>>,
}

impl Cmd {
    pub fn new(script: impl Into<String>) -> Cmd {
        Cmd {
            script: script.into(),
            fresh: false,
            cwd: None,
            env: Vec::new(),
            who: Who::User,
            stdin: None,
        }
    }

    /// Ignores the kept shell state.
    pub fn fresh(mut self) -> Cmd {
        self.fresh = true;
        self
    }

    pub fn cwd(mut self, dir: impl Into<String>) -> Cmd {
        self.cwd = Some(dir.into());
        self
    }

    pub fn env(mut self, key: impl Into<String>, value: impl Into<String>) -> Cmd {
        self.env.push((key.into(), value.into()));
        self
    }

    pub fn root(mut self) -> Cmd {
        self.who = Who::Root;
        self
    }

    pub fn stdin(mut self, bytes: impl Into<Vec<u8>>) -> Cmd {
        self.stdin = Some(bytes.into());
        self
    }

    fn into_wit(self, limits: Limits) -> types::Command {
        types::Command {
            script: self.script,
            fresh: self.fresh,
            cwd: self.cwd,
            env: self.env,
            root: self.who == Who::Root,
            stdin: self.stdin,
            timeout_ms: limits.time.map(millis),
        }
    }
}

impl From<&str> for Cmd {
    fn from(script: &str) -> Cmd {
        Cmd::new(script)
    }
}

impl From<String> for Cmd {
    fn from(script: String) -> Cmd {
        Cmd::new(script)
    }
}

/// Milliseconds, rounded up so a nonzero limit never reaches the host as zero.
fn millis(d: Duration) -> u32 {
    u32::try_from(d.as_nanos().div_ceil(1_000_000)).unwrap_or(u32::MAX)
}

/// What a call asks for below the host's limits; None is the host's default.
#[derive(Clone, Copy, Debug, Default)]
pub struct Limits {
    pub time: Option<Duration>,
}

impl Limits {
    pub fn time(d: Duration) -> Limits {
        Limits { time: Some(d) }
    }
}

/// A handle on one named sandbox.
#[derive(Clone, Debug)]
pub struct Sandbox {
    name: String,
    opened: Option<Opened>,
}

impl Sandbox {
    /// A live sandbox as it is, else its saved state, else a fresh one.
    pub async fn open(name: &str) -> Result<Sandbox, Error> {
        let opened = sandboxes::open(name.to_string()).await?;
        Ok(Sandbox {
            name: name.to_string(),
            opened: Some(opened),
        })
    }

    /// A handle without a call: names are handles.
    pub fn named(name: &str) -> Sandbox {
        Sandbox {
            name: name.to_string(),
            opened: None,
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// How `open` found the sandbox; None for a handle made by `named` or `fork`.
    pub fn opened(&self) -> Option<Opened> {
        self.opened
    }

    /// Runs to the end, the time limit or an interrupt.
    pub async fn run(&self, cmd: impl Into<Cmd>, limits: Limits) -> Result<Output, Error> {
        sandboxes::run(self.name.clone(), cmd.into().into_wit(limits)).await
    }

    /// Starts a command and returns its output streams and end.
    pub async fn spawn(&self, cmd: impl Into<Cmd>, limits: Limits) -> Result<Running, Error> {
        let (stdout, stderr, end) =
            sandboxes::run_streaming(self.name.clone(), cmd.into().into_wit(limits)).await?;
        Ok(Running {
            stdout,
            stderr,
            end,
        })
    }

    /// Ends every command running in the sandbox; returns how many.
    pub async fn interrupt(&self) -> Result<u32, Error> {
        sandboxes::interrupt(self.name.clone()).await
    }

    pub async fn write_file(&self, path: &str, data: &[u8], who: Who) -> Result<(), Error> {
        sandboxes::write_file(
            self.name.clone(),
            path.to_string(),
            data.to_vec(),
            who == Who::Root,
        )
        .await
    }

    pub async fn read_file(&self, path: &str, who: Who) -> Result<Vec<u8>, Error> {
        sandboxes::read_file(self.name.clone(), path.to_string(), who == Who::Root).await
    }

    /// Saves the running sandbox; it runs on. Returns the size on disk.
    pub async fn save(&self) -> Result<u64, Error> {
        sandboxes::save(self.name.clone()).await
    }

    /// A new sandbox `new_name`, branched from this one's state now; both run on.
    pub async fn fork(&self, new_name: &str) -> Result<Sandbox, Error> {
        sandboxes::fork(self.name.clone(), new_name.to_string()).await?;
        Ok(Sandbox::named(new_name))
    }

    /// Stops and frees it; its saved state stays.
    pub async fn close(&self) -> Result<(), Error> {
        sandboxes::close(self.name.clone()).await
    }
}

/// This workload's sandboxes, live and saved.
pub async fn list() -> Result<Vec<Info>, Error> {
    sandboxes::list().await
}

pub async fn delete_saved(name: &str) -> Result<(), Error> {
    sandboxes::delete_saved(name.to_string()).await
}

/// One command: `stdout` and `stderr` are the WIT streams; read both or drop one.
/// Dropping all three handles (both streams and the end) kills the command.
pub struct Running {
    pub stdout: StreamReader<u8>,
    pub stderr: StreamReader<u8>,
    end: FutureReader<Result<Exit, Error>>,
}

impl Running {
    /// Discards what is left on both streams and waits for the end.
    pub async fn wait(self) -> Result<Exit, Error> {
        let Running {
            stdout,
            stderr,
            end,
        } = self;
        drop(stdout);
        drop(stderr);
        end.await
    }

    /// Reads both streams to their end, keeping up to `max` bytes of each.
    pub async fn output(self, max: usize) -> Result<Output, Error> {
        let Running {
            mut stdout,
            mut stderr,
            end,
        } = self;
        let ((stdout, cut_out), (stderr, cut_err)) =
            futures::join!(read_capped(&mut stdout, max), read_capped(&mut stderr, max));
        let exit = end.await?;
        Ok(Output {
            exit,
            stdout,
            stderr,
            truncated: cut_out || cut_err,
        })
    }
}

/// Reads a stream to its end and keeps up to `max` bytes; the flag tells that more came.
async fn read_capped(stream: &mut StreamReader<u8>, max: usize) -> (Vec<u8>, bool) {
    let (mut kept, mut cut) = (Vec::new(), false);
    loop {
        let (result, chunk) = stream.read(Vec::with_capacity(16 * 1024)).await;
        let room = max - kept.len();
        cut |= chunk.len() > room;
        kept.extend(chunk.into_iter().take(room));
        if !matches!(result, StreamResult::Complete(_)) {
            return (kept, cut);
        }
    }
}
