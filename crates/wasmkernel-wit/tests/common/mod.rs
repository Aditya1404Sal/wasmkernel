// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The test host: the fixture component on wasmtime, with WASI p2 (its std) and p3, and the
//! binding over a `Sandboxes` of its own.
#![allow(dead_code, unused_imports)]

#[path = "../../../wasmkernel-sandbox/tests/common/mod.rs"]
mod shared;

use std::path::Path;
use std::sync::OnceLock;

pub use shared::{TempDir, TestSet, eventually, ps, slack, test_set};
use wasmkernel_sandbox::{Config, Owner, OwnerSpec, Sandboxes};
use wasmkernel_wit::{Binding, add_to_linker};
use wasmtime::component::{Component, Linker, ResourceTable};
use wasmtime::{Engine, Store};
use wasmtime_wasi::{WasiCtx, WasiCtxBuilder, WasiCtxView, WasiView};

/// The fixture's two builds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flavour {
    /// Imports `wasmkernel:sandbox`.
    Wasmkernel,
    /// Imports `wasmcloud:sandbox`; its host links with namespace `wasmcloud`.
    Wasmcloud,
}

pub struct Ctx {
    pub owner: Option<Owner>,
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

pub struct Host {
    engine: Engine,
    linker: Linker<Ctx>,
    component: Component,
    pub sandboxes: Sandboxes,
}

const FIXTURE: &str = "crates/wasmkernel-wit/fixtures/agent-p3";

/// The fixture's `.wasm` and the command that builds it, from the workspace root.
fn fixture_file(flavour: Flavour) -> (String, String) {
    let build = format!(
        "cargo +stable build --manifest-path {FIXTURE}/Cargo.toml --target wasm32-wasip2 --release"
    );
    match flavour {
        Flavour::Wasmkernel => (
            format!("{FIXTURE}/target/wasm32-wasip2/release/agent_p3.wasm"),
            build,
        ),
        Flavour::Wasmcloud => (
            format!("{FIXTURE}/target/wasmcloud/wasm32-wasip2/release/agent_p3.wasm"),
            format!("{build} --features wasmcloud-names --target-dir {FIXTURE}/target/wasmcloud"),
        ),
    }
}

/// One engine and one compiled fixture per flavour, for the whole test binary.
fn fixture(flavour: Flavour) -> (Engine, Component) {
    static ENGINE: OnceLock<Engine> = OnceLock::new();
    static KERNEL: OnceLock<Component> = OnceLock::new();
    static CLOUD: OnceLock<Component> = OnceLock::new();
    let engine = ENGINE.get_or_init(|| {
        let mut c = wasmtime::Config::new();
        // As the machine's engine: the workspace's wasmtime has `gc` but, without
        // `--all-features`, no collector.
        c.wasm_component_model_async(true)
            .gc_support(false)
            .wasm_exceptions(false);
        Engine::new(&c).unwrap()
    });
    let cell = match flavour {
        Flavour::Wasmkernel => &KERNEL,
        Flavour::Wasmcloud => &CLOUD,
    };
    let component = cell.get_or_init(|| {
        let (file, build) = fixture_file(flavour);
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let path = root.join(&file);
        assert!(path.is_file(), "build the fixture first: {build}");
        Component::from_file(engine, &path).unwrap()
    });
    (engine.clone(), component.clone())
}

/// A host for `flavour` over a `Sandboxes` of `set`'s config after `edit`; `binding` edits the
/// binding after the flavour's namespace is set.
pub fn host(
    set: &TestSet,
    flavour: Flavour,
    edit: impl FnOnce(&mut Config),
    binding: impl FnOnce(&mut Binding<Ctx>),
) -> Host {
    let mut config = shared::config(set);
    edit(&mut config);
    let sandboxes = Sandboxes::new(config).unwrap();
    let (engine, component) = fixture(flavour);
    let mut linker = Linker::new(&engine);
    wasmtime_wasi::p2::add_to_linker_async(&mut linker).unwrap();
    wasmtime_wasi::p3::add_to_linker(&mut linker).unwrap();
    let mut b = Binding::new(|ctx: &mut Ctx| ctx.owner.clone());
    if flavour == Flavour::Wasmcloud {
        b.namespace = "wasmcloud";
    }
    binding(&mut b);
    add_to_linker(&mut linker, b).unwrap();
    Host {
        engine,
        linker,
        component,
        sandboxes,
    }
}

impl Host {
    pub fn owner(&self, key: &str) -> Owner {
        let spec = OwnerSpec {
            save_key: key.into(),
            labels: Vec::new(),
        };
        self.sandboxes.owner(spec).unwrap()
    }

    /// One op of the fixture in a store of its own; `Err` is the op's error, or the
    /// instantiation's or the call's error with its causes.
    pub async fn call(
        &self,
        owner: &Owner,
        op: &str,
        args: &[&str],
        data: &[u8],
    ) -> Result<Vec<u8>, String> {
        let ctx = Ctx {
            owner: Some(owner.clone()),
            wasi: WasiCtxBuilder::new().inherit_stderr().build(),
            table: ResourceTable::new(),
        };
        let mut store = Store::new(&self.engine, ctx);
        let instance = self
            .linker
            .instantiate_async(&mut store, &self.component)
            .await
            .map_err(|e| format!("instantiate: {e:?}"))?;
        let ops = instance
            .get_export_index(&mut store, None, "wasmkernel:agent-p3/ops@0.1.0")
            .ok_or("the fixture has no ops")?;
        let call = instance
            .get_export_index(&mut store, Some(&ops), "call")
            .ok_or("the fixture has no ops.call")?;
        let func = instance
            .get_typed_func::<(String, Vec<String>, Vec<u8>), (Result<Vec<u8>, String>,)>(
                &mut store, &call,
            )
            .map_err(|e| format!("ops.call: {e:?}"))?;
        let params = (
            op.to_string(),
            args.iter().map(|a| a.to_string()).collect(),
            data.to_vec(),
        );
        let (answer,) = store
            .run_concurrent(async move |a| func.call_concurrent(a, params).await)
            .await
            .and_then(|r| r)
            .map_err(|e| format!("call: {e:?}"))?;
        answer
    }
}

/// A runtime of its own for each test or call.
pub fn runtime() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()
        .unwrap()
}
