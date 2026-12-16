// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The `wasmkernel:sandbox@0.1.0` WIT and its host binding: a wasmtime component calls the
//! sandbox library through `<namespace>:sandbox/sandboxes@0.1.0`. Calls that block run on threads
//! of the binding's own, never on tokio's blocking pool, and a running command holds no thread.

#![forbid(unsafe_code)]

mod bytes;
mod convert;
mod gate;

use std::future::poll_fn;

use tokio::runtime::Handle;
use tokio::sync::oneshot;
use wasmkernel_sandbox::{Error, Limit, Owner, Running};
use wasmtime::component::{Accessor, FutureReader, Linker, StreamReader};

use bindings::wasmkernel::sandbox::types::{Command, Error as WitError, Exit};
use bytes::ByteProducer;
use gate::Gate;

/// The WIT of `wasmkernel:sandbox@0.1.0`.
pub const WIT: &str = include_str!("../wit/sandbox.wit");

mod bindings {
    // Only the types: the functions are registered by hand under any namespace.
    wasmtime::component::bindgen!({
        path: "wit/sandbox.wit",
        world: "sandbox",
        additional_derives: [PartialEq, Eq],
    });
}

/// How an embedder serves the interface. Clones share the bounds on call threads, so every
/// linker of one host takes a clone of one `Binding`.
#[non_exhaustive]
pub struct Binding<T> {
    /// The package namespace: `wasmkernel` by default.
    pub namespace: &'static str,
    /// The calling component's owner, from the store's data; None answers `other(gone)`.
    pub owner: fn(&mut T) -> Option<Owner>,
    /// The text of `limit-reached` for each host limit.
    pub limit_name: fn(Limit) -> &'static str,
    /// The text of `other` once the owner is closed or gone.
    pub gone: &'static str,
    /// Serve `fork`: true by default; false leaves it out of the linker (C6).
    pub fork: bool,
    gate: Gate,
}

impl<T> Clone for Binding<T> {
    fn clone(&self) -> Self {
        Binding {
            namespace: self.namespace,
            owner: self.owner,
            limit_name: self.limit_name,
            gone: self.gone,
            fork: self.fork,
            gate: self.gate.clone(),
        }
    }
}

impl<T> Binding<T> {
    /// `wasmkernel` names: `max-sandboxes`, `max-sandboxes-per-owner`, ..., `max-time-limit-s`;
    /// `vm.max_map_count` for `MapCount`; `fork` served; 64 call threads, 8 for one owner.
    pub fn new(owner: fn(&mut T) -> Option<Owner>) -> Binding<T> {
        Binding {
            namespace: "wasmkernel",
            owner,
            limit_name: convert::limit_name,
            gone: "the owner is closed",
            fork: true,
            gate: Gate::new(gate::TOTAL, gate::PER_OWNER),
        }
    }

    pub fn with_namespace(mut self, namespace: &'static str) -> Binding<T> {
        self.namespace = namespace;
        self
    }

    pub fn with_limit_name(mut self, limit_name: fn(Limit) -> &'static str) -> Binding<T> {
        self.limit_name = limit_name;
        self
    }

    pub fn with_gone(mut self, gone: &'static str) -> Binding<T> {
        self.gone = gone;
        self
    }

    pub fn with_fork(mut self, fork: bool) -> Binding<T> {
        self.fork = fork;
        self
    }

    /// At most `total` library calls hold a thread at once, `per_owner` of them for one owner;
    /// the others wait as tasks. A bound of 0 counts as 1.
    pub fn with_call_threads(mut self, total: usize, per_owner: usize) -> Binding<T> {
        self.gate = Gate::new(total, per_owner);
        self
    }
}

impl<T: 'static> Binding<T> {
    fn owner_in(&self, store: &Accessor<T>) -> Result<Owner, Error> {
        store
            .with(|mut access| (self.owner)(access.get()))
            .ok_or(Error::OwnerClosed)
    }

    fn answer<R>(&self, result: Result<R, Error>) -> Result<R, WitError> {
        result.map_err(|e| convert::error(e, self.limit_name, self.gone))
    }

    /// `call` with the owner on a call thread, through the gate; no owner answers at once.
    async fn blocking<R: Send + 'static>(
        &self,
        owner: Result<Owner, Error>,
        call: impl FnOnce(Owner) -> Result<R, Error> + Send + 'static,
    ) -> Result<R, Error> {
        let owner = owner?;
        self.gate.run(owner.id(), move || call(owner)).await?
    }

    /// Starts `cmd` in sandbox `name` of `owner`; the spawn is a blocking call.
    async fn spawn(
        &self,
        owner: Result<Owner, Error>,
        name: String,
        cmd: Command,
    ) -> Result<Running, Error> {
        let (cmd, limits) = convert::command(cmd)?;
        self.blocking(owner, move |o| o.named(&name).spawn(cmd, limits))
            .await
    }
}

/// Adds `<namespace>:sandbox/sandboxes@0.1.0` to `linker`. Needs
/// `Config::wasm_component_model_async(true)` and a tokio runtime.
pub fn add_to_linker<T: Send + 'static>(
    linker: &mut Linker<T>,
    binding: Binding<T>,
) -> wasmtime::Result<()> {
    let mut inst = linker.instance(&format!("{}:sandbox/sandboxes@0.1.0", binding.namespace))?;
    // Each function keeps a clone, and each call takes one into its future.
    let b = binding.clone();
    inst.func_wrap_concurrent("open", move |store, (name,): (String,)| {
        let b = b.clone();
        Box::pin(async move {
            let owner = b.owner_in(store);
            let opened = b.blocking(owner, move |o| o.open(&name).map(|sb| sb.opened()));
            Ok((b.answer(opened.await.map(convert::opened)),))
        })
    })?;

    let b = binding.clone();
    inst.func_wrap_concurrent("run", move |store, (name, cmd): (String, Command)| {
        let b = b.clone();
        Box::pin(async move {
            let ran = async {
                let mut running = b.spawn(b.owner_in(store), name, cmd).await?;
                poll_fn(|cx| running.poll_output(cx)).await
            };
            Ok((b.answer(ran.await.map(convert::output)),))
        })
    })?;

    let b = binding.clone();
    inst.func_wrap_concurrent(
        "run-streaming",
        move |store, (name, cmd): (String, Command)| {
            let b = b.clone();
            Box::pin(async move {
                let started = async {
                    let runtime = runtime()?;
                    let running = b.spawn(b.owner_in(store), name, cmd).await?;
                    streaming(running, &runtime)
                };
                match started.await {
                    Ok(started) => streams(store, started, &b),
                    Err(e) => Ok((b.answer(Err(e)),)),
                }
            })
        },
    )?;

    let b = binding.clone();
    inst.func_wrap_concurrent("interrupt", move |store, (name,): (String,)| {
        let b = b.clone();
        Box::pin(async move {
            let owner = b.owner_in(store);
            let interrupted = b.blocking(owner, move |o| o.named(&name).interrupt());
            Ok((b.answer(interrupted.await),))
        })
    })?;

    let b = binding.clone();
    inst.func_wrap_concurrent(
        "write-file",
        move |store, (name, path, data, root): (String, String, Vec<u8>, bool)| {
            let b = b.clone();
            Box::pin(async move {
                let owner = b.owner_in(store);
                let who = convert::who(root);
                let wrote =
                    b.blocking(owner, move |o| o.named(&name).write_file(&path, &data, who));
                Ok((b.answer(wrote.await),))
            })
        },
    )?;

    let b = binding.clone();
    inst.func_wrap_concurrent(
        "read-file",
        move |store, (name, path, root): (String, String, bool)| {
            let b = b.clone();
            Box::pin(async move {
                let owner = b.owner_in(store);
                let who = convert::who(root);
                let read = b.blocking(owner, move |o| o.named(&name).read_file(&path, who));
                Ok((b.answer(read.await),))
            })
        },
    )?;

    let b = binding.clone();
    inst.func_wrap_concurrent("save", move |store, (name,): (String,)| {
        let b = b.clone();
        Box::pin(async move {
            let owner = b.owner_in(store);
            let saved = b.blocking(owner, move |o| o.named(&name).save());
            Ok((b.answer(saved.await),))
        })
    })?;

    if binding.fork {
        let b = binding.clone();
        inst.func_wrap_concurrent("fork", move |store, (name, new_name): (String, String)| {
            let b = b.clone();
            Box::pin(async move {
                let owner = b.owner_in(store);
                let forked = b.blocking(owner, move |o| o.named(&name).fork(&new_name).map(drop));
                Ok((b.answer(forked.await),))
            })
        })?;
    }

    let b = binding.clone();
    inst.func_wrap_concurrent("close", move |store, (name,): (String,)| {
        let b = b.clone();
        Box::pin(async move {
            let owner = b.owner_in(store);
            let closed = b.blocking(owner, move |o| o.named(&name).close());
            Ok((b.answer(closed.await),))
        })
    })?;

    let b = binding.clone();
    inst.func_wrap_concurrent("delete-saved", move |store, (name,): (String,)| {
        let b = b.clone();
        Box::pin(async move {
            let owner = b.owner_in(store);
            let deleted = b.blocking(owner, move |o| o.delete_saved(&name));
            Ok((b.answer(deleted.await),))
        })
    })?;

    let b = binding;
    inst.func_wrap_concurrent("list", move |store, (): ()| {
        let b = b.clone();
        Box::pin(async move {
            let owner = b.owner_in(store);
            let infos = b.blocking(owner, move |o| o.list()).await;
            Ok((b.answer(infos.map(|i| i.into_iter().map(convert::info).collect::<Vec<_>>())),))
        })
    })?;
    Ok(())
}

fn runtime() -> Result<Handle, Error> {
    Handle::try_current().map_err(|e| Error::Other(format!("no tokio runtime: {e}")))
}

type Streams = (
    StreamReader<u8>,
    StreamReader<u8>,
    FutureReader<Result<Exit, WitError>>,
);

/// A started command's two streams, its guard and its end.
struct Streaming {
    stdout: ByteProducer,
    stderr: ByteProducer,
    guard: wasmkernel_sandbox::Guard,
    end: oneshot::Receiver<Result<wasmkernel_sandbox::Exit, Error>>,
}

/// Takes the streams and the guard; a task drives stdin and the end, holding no guard.
fn streaming(mut running: Running, runtime: &Handle) -> Result<Streaming, Error> {
    let guard = running.take_guard();
    let (Some(stdout), Some(stderr)) = (running.take_stdout(), running.take_stderr()) else {
        return Err(Error::Other("the command has no output streams".into()));
    };
    let (tx, end) = oneshot::channel();
    runtime.spawn(async move {
        let exit = poll_fn(|cx| running.poll_wait(cx)).await;
        let _ = tx.send(exit);
    });
    Ok(Streaming {
        stdout: ByteProducer::new(stdout),
        stderr: ByteProducer::new(stderr),
        guard,
        end,
    })
}

/// The guest's two streams and end future; the guard goes with the end, so dropping all three
/// kills the command.
fn streams<T: Send + 'static>(
    store: &Accessor<T>,
    started: Streaming,
    b: &Binding<T>,
) -> wasmtime::Result<(Result<Streams, WitError>,)> {
    let Streaming {
        stdout,
        stderr,
        guard,
        end,
    } = started;
    let (limit_name, gone) = (b.limit_name, b.gone);
    let ended = async move {
        let _guard = guard;
        let exit = end.await.unwrap_or_else(|_| {
            Err(Error::Other(
                "the command's task ended without an exit".into(),
            ))
        });
        let exit = exit
            .map(convert::exit)
            .map_err(|e| convert::error(e, limit_name, gone));
        Ok::<_, wasmtime::Error>(exit)
    };
    store.with(|mut access| {
        let stdout = StreamReader::new(&mut access, stdout)?;
        let stderr = StreamReader::new(&mut access, stderr)?;
        let end = FutureReader::new(&mut access, ended)?;
        Ok((Ok((stdout, stderr, end)),))
    })
}

#[cfg(test)]
mod tests {
    use super::WIT;

    #[test]
    fn the_wit_is_part_1s_with_three_changes() {
        assert!(WIT.starts_with("package wasmkernel:sandbox@0.1.0;"));
        assert!(WIT.contains(
            "fork: async func(name: sandbox-name, new-name: sandbox-name) -> result<_, error>;"
        ));
        assert!(!WIT.contains("the plugin"));
        let (_, sandboxes) = WIT.split_once("interface sandboxes").expect("interface");
        let (sandboxes, _) = sandboxes.split_once("world sandbox").expect("world");
        let funcs = sandboxes
            .lines()
            .filter(|l| l.contains(": async func("))
            .count();
        assert_eq!(funcs, 11);
    }

    #[test]
    fn the_wasmcloud_copy_differs_only_in_the_package_line() {
        let copy = include_str!("../../wasmkernel-guest/wit-wasmcloud/sandbox.wit");
        let (first, rest) = copy.split_once('\n').expect("a line");
        assert_eq!(first, "package wasmcloud:sandbox@0.1.0;");
        let (_, wit_rest) = WIT.split_once('\n').expect("a line");
        assert_eq!(rest, wit_rest);
    }
}
