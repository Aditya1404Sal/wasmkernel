// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A plain wasmtime host: serves a wasm agent the wasmkernel sandbox through
//! `wasmkernel_wit::add_to_linker` and runs the agent's `wasi:cli/run`.

use std::path::PathBuf;
use std::process::ExitCode;

use wasmkernel_sandbox::{Config, Egress, KernelSet, Kernels, Owner, OwnerSpec, Sandboxes};
use wasmkernel_wit::{Binding, add_to_linker};
use wasmtime::component::{Component, Linker, ResourceTable};
use wasmtime::{Engine, Store};
use wasmtime_wasi::p3::bindings::Command;
use wasmtime_wasi::{WasiCtx, WasiCtxBuilder, WasiCtxView, WasiView};

const USAGE: &str = "usage: wasm-host AGENT.wasm --set DIR [--cpus N] [--offline] \
                     --save-dir DIR --cache-dir DIR";

struct Args {
    agent: PathBuf,
    set: PathBuf,
    cpus: u32,
    offline: bool,
    save_dir: PathBuf,
    cache_dir: PathBuf,
}

fn parse() -> Result<Args, String> {
    let (mut agent, mut set) = (None, None);
    let (mut cpus, mut offline) = (2, false);
    let (mut save_dir, mut cache_dir) = (None, None);
    let mut it = std::env::args().skip(1);
    while let Some(arg) = it.next() {
        let mut value = || it.next().ok_or(format!("{arg} needs a value"));
        match arg.as_str() {
            "--set" => set = Some(PathBuf::from(value()?)),
            "--cpus" => cpus = value()?.parse().map_err(|_| "--cpus is not a number")?,
            "--offline" => offline = true,
            "--save-dir" => save_dir = Some(PathBuf::from(value()?)),
            "--cache-dir" => cache_dir = Some(PathBuf::from(value()?)),
            flag if flag.starts_with("--") => return Err(format!("unknown flag {flag}")),
            path if agent.is_none() => agent = Some(PathBuf::from(path)),
            _ => return Err("give one agent file".into()),
        }
    }
    Ok(Args {
        agent: agent.ok_or("the agent file is required")?,
        set: set.ok_or("--set is required")?,
        cpus,
        offline,
        save_dir: save_dir.ok_or("--save-dir is required")?,
        cache_dir: cache_dir.ok_or("--cache-dir is required")?,
    })
}

struct Ctx {
    owner: Option<Owner>,
    wasi: WasiCtx,
    table: ResourceTable,
}

impl WasiView for Ctx {
    fn ctx(&mut self) -> WasiCtxView<'_> {
        WasiCtxView {
            ctx: &mut self.wasi,
            table: &mut self.table,
        }
    }
}

async fn go(args: Args) -> Result<(), String> {
    let (prepare, egress) = if args.offline {
        (String::new(), Egress::None)
    } else {
        (
            "/etc/kw-apk-enable && apk add python3".to_string(),
            Egress::allow_hosts(["dl-cdn.alpinelinux.org"]),
        )
    };
    let kernels = KernelSet::from_dir(&args.set).map_err(|e| e.to_string())?;
    let sandboxes = Sandboxes::new(Config {
        kernels: Kernels::Set(kernels),
        cpus: args.cpus,
        prepare,
        save_dir: Some(args.save_dir),
        cache_dir: Some(args.cache_dir),
        egress,
        ..Config::default()
    })
    .map_err(|e| e.to_string())?;
    let owner = sandboxes
        .owner(OwnerSpec {
            save_key: "wasm-agent".into(),
            labels: Vec::new(),
        })
        .map_err(|e| e.to_string())?;

    // The same flags as the machine's engine: no GC collector is built in.
    let mut config = wasmtime::Config::new();
    config
        .wasm_component_model_async(true)
        .gc_support(false)
        .wasm_exceptions(false);
    let engine = Engine::new(&config).map_err(|e| e.to_string())?;
    let component = Component::from_file(&engine, &args.agent).map_err(|e| format!("{e:?}"))?;
    let mut linker = Linker::new(&engine);
    // A wasm32-wasip2 agent's std imports WASI p2; its run export is p3.
    wasmtime_wasi::p2::add_to_linker_async(&mut linker).map_err(|e| e.to_string())?;
    wasmtime_wasi::p3::add_to_linker(&mut linker).map_err(|e| e.to_string())?;
    add_to_linker(&mut linker, Binding::new(|ctx: &mut Ctx| ctx.owner.clone()))
        .map_err(|e| e.to_string())?;

    let mut wasi = WasiCtxBuilder::new();
    wasi.inherit_stdout().inherit_stderr().arg("wasm-agent");
    if args.offline {
        wasi.arg("--offline");
    }
    let ctx = Ctx {
        owner: Some(owner),
        wasi: wasi.build(),
        table: ResourceTable::new(),
    };
    let mut store = Store::new(&engine, ctx);
    let command = Command::instantiate_async(&mut store, &component, &linker)
        .await
        .map_err(|e| format!("instantiate: {e:?}"))?;
    let result = store
        .run_concurrent(async move |a| command.wasi_cli_run().call_run(a).await)
        .await
        .and_then(|r| r)
        .map_err(|e| format!("run: {e:?}"))?;
    drop(store);
    sandboxes.shutdown();
    result.map_err(|()| "the agent failed".to_string())
}

#[tokio::main]
async fn main() -> ExitCode {
    let args = match parse() {
        Ok(a) => a,
        Err(e) => {
            eprintln!("wasm-host: {e}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    match go(args).await {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("wasm-host: {e}");
            ExitCode::FAILURE
        }
    }
}
