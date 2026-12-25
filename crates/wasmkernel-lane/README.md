# wasmkernel-lane

The native lane of [`wasmkernel`](../wasmkernel/README.md): the guest's user code runs on the real CPU in a hardware VM, and the wasm kernel keeps authority over memory, system calls and devices.

- It is an option. The default engine, `CpuEngine::Kwemu`, runs everything as wasm and needs no hypervisor.
- `CpuEngine::Native` runs user code in the lane and stops with the reason when the lane cannot run; `CpuEngine::Auto` falls back to wasm instead.
- The backend is Apple's Hypervisor.framework on macOS arm64. The binary needs the hypervisor entitlement (`scripts/macos-sign-run.sh` signs it). On other hosts the crate builds, and the lane reports why it is off.
- The rules the lane keeps, and the Lean proof of them, are in [docs/wall.md](../../docs/wall.md).

Most programs do not use this crate directly: `wasmkernel` depends on it, and `wasmkernel-sandbox` passes the engine through its `Config`.

License: MIT.
