# wasmkernel-guest

The sandbox WIT as a Rust API for agents that are built as wasm components for `wasm32-wasip2` with p3 async. The shapes mirror [`wasmkernel-sandbox`](../wasmkernel-sandbox/README.md) where the WIT allows: `Sandbox`, `Cmd`, `Limits`, `Who`, `Running`, and the free functions `list` and `delete_saved`. The calls are `async`.

```rust
use std::time::Duration;
use wasmkernel_guest::{Cmd, Limits, Sandbox};

let sb = Sandbox::open("task-42").await?;
let out = sb.run(Cmd::new("echo hello"), Limits::time(Duration::from_secs(5))).await?;
let branch = sb.fork("task-42-b").await?;
sb.save().await?;
```

[`examples/wasm-agent`](../../examples/wasm-agent) is a full agent. A host serves the interface with [`wasmkernel-wit`](../wasmkernel-wit/README.md); [`examples/wasm-host`](../../examples/wasm-host) is a plain wasmtime host.

## Features

`wasmcloud-names` binds the same WIT under the package name `wasmcloud:sandbox@0.1.0` (from `wit-wasmcloud/sandbox.wit`), so the agent runs under the wasmCloud sandbox plugin. Without it the package is `wasmkernel:sandbox@0.1.0`.

The feature is not additive. Cargo unifies features across a build, so if any crate in a component's dependency graph turns it on, every use of `wasmkernel-guest` in that component imports `wasmcloud:sandbox`, and the component no longer links on a host that serves only `wasmkernel:sandbox`. Turn it on in the component's own crate only.

## Building

```sh
cargo +stable build -p wasmkernel-guest --target wasm32-wasip2
cargo +stable build -p wasmkernel-guest --target wasm32-wasip2 --features wasmcloud-names
```

The crate's imports exist only in wasm, so the workspace's default members leave it out and the workspace check builds it for `wasm32-wasip2`.

## Dependencies

`wit-bindgen` 0.60 (with `async-spawn` and `inter-task-wakeup`) and `futures`.
