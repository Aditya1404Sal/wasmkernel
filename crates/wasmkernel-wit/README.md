# wasmkernel-wit

The `wasmkernel:sandbox@0.1.0` WIT and a host binding that serves it to any wasmtime component embedder, on top of [`wasmkernel-sandbox`](../wasmkernel-sandbox/README.md). A component that imports `wasmkernel:sandbox/sandboxes@0.1.0` can open, run, read and write files, fork, save, close and list sandboxes.

The WIT is in `wit/sandbox.wit` and as the constant `wasmkernel_wit::WIT`. The interface has 11 async functions: `open`, `run`, `run-streaming`, `interrupt`, `write-file`, `read-file`, `save`, `fork`, `close`, `delete-saved` and `list`.

## Serving it

```rust
use wasmkernel_wit::{Binding, add_to_linker};

// `Ctx` is your store's data; `owner` is the calling component's `wasmkernel_sandbox::Owner`.
add_to_linker(&mut linker, Binding::new(|ctx: &mut Ctx| ctx.owner.clone()))?;
```

`Binding` also has:

- `namespace`: the package namespace. The default is `wasmkernel`. The wasmCloud plugin uses `wasmcloud`.
- `limit_name`: the text of `limit-reached` for each host limit.
- `gone`: the text of `other` once the owner is closed or gone.
- `fork`: true by default. False leaves `fork` out of the linker.

The engine needs `Config::wasm_component_model_async(true)`, and a tokio runtime must be running. Calls that block run on tokio's blocking pool, and a running command holds no thread. [`examples/wasm-host`](../../examples/wasm-host) is a complete host.

## Dependencies

`wasmkernel-sandbox`, wasmtime (`component-model`, `component-model-async`) and tokio (`rt`, `sync`). No wash or wasmcloud crate.

## The fixture

`fixtures/agent-p3` is a guest component for the tests. Build it with `cargo +stable build --manifest-path crates/wasmkernel-wit/fixtures/agent-p3/Cargo.toml --target wasm32-wasip2 --release`, plus `--features wasmcloud-names --target-dir crates/wasmkernel-wit/fixtures/agent-p3/target/wasmcloud` for the wasmcloud names. The workspace check builds both.
