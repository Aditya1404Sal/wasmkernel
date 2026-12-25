# wasmkernel-wit

The `wasmkernel:sandbox@0.1.0` WIT and a host binding that serves it to any wasmtime component embedder, on top of [`wasmkernel-sandbox`](../wasmkernel-sandbox/README.md). A component that imports `wasmkernel:sandbox/sandboxes@0.1.0` can open, run, read and write files, fork, save, close and list sandboxes.

The WIT is in `wit/sandbox.wit` and as the constant `wasmkernel_wit::WIT`. The interface has 11 async functions: `open`, `run`, `run-streaming`, `interrupt`, `write-file`, `read-file`, `save`, `fork`, `close`, `delete-saved` and `list`.

## Serving it

```rust
use wasmkernel_wit::{Binding, add_to_linker};

// `Ctx` is your store's data; `owner` is the calling component's `wasmkernel_sandbox::Owner`.
add_to_linker(&mut linker, Binding::new(|ctx: &mut Ctx| ctx.owner.clone()))?;
```

`Binding` is built with `Binding::new` and these methods:

- `with_namespace`: the package namespace. The default is `wasmkernel`. `wasmcloud` serves the copy that the guest crate's `wasmcloud-names` feature binds.
- `with_limit_name`: the text of `limit-reached` for each host limit.
- `with_gone`: the text of `other` once the owner is closed or gone.
- `with_fork`: true by default. False leaves `fork` out of the linker.
- `with_call_threads(total, per_owner)`: see below; the defaults are 64 and 8.

The engine needs `Config::wasm_component_model_async(true)`, and a tokio runtime must be running. [`examples/wasm-host`](../../examples/wasm-host) is a complete host.

## Threads

A library call can wait: for a start permit, for another call on the same sandbox, or for the base build (up to `prepare_time_limit`). The binding runs each call on a thread of its own, never on tokio's blocking pool, so a component's waits never take the threads that file and stdio calls need. At most `total` calls hold a thread at once, and `per_owner` of them for one owner; a call past either bound waits as a task and holds no thread. A call the guest cancels runs on to its end and keeps its place until then. Opens of one name that wait for its start are bounded only by `per_owner`, so `total / per_owner` owners that each send that many during the first base build hold every thread for up to `prepare_time_limit`. Clones of a `Binding` share the bounds, so an embedder that adds the interface to many linkers passes clones of one `Binding`. A running command holds no thread.

## Dependencies

`wasmkernel-sandbox`, wasmtime (`component-model`, `component-model-async`) and tokio (`rt`, `sync`). No wash or wasmcloud crate.

## The fixture

`fixtures/agent-p3` is a guest component for the tests. Build it with `cargo +stable build --manifest-path crates/wasmkernel-wit/fixtures/agent-p3/Cargo.toml --target wasm32-wasip2 --release`, plus `--features wasmcloud-names --target-dir crates/wasmkernel-wit/fixtures/agent-p3/target/wasmcloud` for the wasmcloud names. The workspace check builds both.
