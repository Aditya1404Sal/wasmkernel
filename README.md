# wasmkernel

Named Linux sandboxes for Rust programs and AI agents, on wasmtime. A sandbox starts in tens of milliseconds, forks while it runs, saves its whole state and comes back after a restart. It runs [unkernel](https://github.com/pithings/unkernel)'s Linux kernel, compiled to wasm, on wasmtime 48. Each sandbox is one machine with 1 to 16 CPUs.

```rust
use std::time::Duration;
use wasmkernel_sandbox::{Config, Egress, KernelSet, Kernels, Limits, Sandboxes};

let sandboxes = Sandboxes::new(Config {
    kernels: Kernels::Set(KernelSet::from_dir("kernels/17d2448-d7.1")?),
    cpus: 4,
    prepare: "/etc/kw-apk-enable && apk add python3 git".into(),
    egress: Egress::allow_hosts(["dl-cdn.alpinelinux.org"]),
    save_dir: Some("saves".into()),
    ..Default::default()
})?;
let sb = sandboxes.open("task-42")?;            // about 35 ms from the base in memory (N3)
let out = sb.run("python3 -c 'print(1)'", Limits::time(Duration::from_secs(5)))?;
let try_b = sb.fork("task-42-b")?;              // the parent pauses 16 to 79 ms (M1)
sb.save()?;                                     // survives a restart
```

`prepare` runs once as root in the base, exactly as given. A `prepare` that uses `apk` starts with `/etc/kw-apk-enable &&`, and it needs `egress` to reach the package mirror: the default, `Egress::None`, allows no connection and no DNS.

## What it costs

Measured on an Apple M5 Pro Mac and on an arm64 Linux VM, with the pinned kernel set, at 1, 2 and 4 CPUs. A prepared sandbox is 118 to 137 MB when its memory is saved raw.

| What | Time | Source |
|---|---|---|
| The parent's pause during `fork` (the live snapshot) | 16 to 79 ms | M1, the release CLI's live save, at that size |
| A start from the base in memory (`open`) | 31 to 38 ms, median | N3, later starts in the wasmCloud sandbox plugin |
| `save` | 0.25 to 0.41 s | N8, a save in the wasmCloud sandbox plugin; 33 to 35 MB on disk (zstd) |
| A restore after a restart | about 0.11 s (0.104 to 0.127 s) | N9, a restore in the wasmCloud sandbox plugin |

## CPUs

`Config::cpus` is 1 to 16 (the default is 2). Each CPU is a thread of the host. An idle sandbox adds 3, 5 and 7 threads at 1, 2 and 4 CPUs.

## How it differs from unkernel-rs

unkernel-rs is another Rust host for the same kernel on wasmtime. Its README describes its own snapshot files (`.ukram`, `.uksnap`). Here a snapshot is the whole running machine, taken at the kernel's consistent point, in Node's KWSNAP1 format in both directions (plus zstd). `fork` branches a running sandbox. At 1 to 16 CPUs the results were measured equal to Node's host.

## The crates

| Crate | What it is |
|---|---|
| [`wasmkernel`](crates/wasmkernel/README.md) | The machine: one kernel on wasmtime, and the `wasmkernel` command. |
| [`wasmkernel-sandbox`](crates/wasmkernel-sandbox/README.md) | Named sandboxes: open, run, files, save, fork, limits, egress. No async runtime. |
| [`wasmkernel-wit`](crates/wasmkernel-wit/README.md) | The `wasmkernel:sandbox@0.1.0` WIT and a host binding that serves it to wasmtime components. |
| [`wasmkernel-guest`](crates/wasmkernel-guest/README.md) | The same interface as a Rust API for agents built for `wasm32-wasip2`. |

## Examples

Each example is its own workspace, so it builds the way your project would.

- `examples/native-agent`: a Rust program that opens `task-42`, forks it into `task-42-b`, runs both and saves both. A second run restores both.
- `examples/wasm-agent`: the same agent as a wasm component, built with `wasmkernel-guest`.
- `examples/wasm-host`: a plain wasmtime host that serves the sandbox to the wasm agent through `wasmkernel-wit`.

The native agent and the wasm host take `--set DIR` (a kernel set folder), `--save-dir DIR`, `--cache-dir DIR` and `--cpus N`, and `--offline` to skip `prepare` and the network. The native agent also takes `--download URL`. The wasm host takes the agent's `.wasm` file first (`wasm-host AGENT.wasm --set DIR ...`). Build the wasm agent with `cargo +stable build --target wasm32-wasip2 --release` in `examples/wasm-agent`, and the host with `cargo +stable build --release` in `examples/wasm-host`. For example:

```sh
cd examples/native-agent
cargo +stable run --release -- --set ../../kernels/17d2448-d7.1 --offline --save-dir saves --cache-dir cache
```

Offline, at 2 CPUs, a save is about 3.7 MB. Online, the base has `python3` (installed by the `prepare` text `/etc/kw-apk-enable && apk add python3`), and a save is about 24 MB.

## The kernel set

A sandbox needs a kernel and an Alpine image. `KernelSet::from_dir` reads a folder with `smp.wasm`, `alpine.erofs` and a `SHA256SUMS` that lists both. `Download::pinned()` fetches the pinned set into a cache and checks it. See [kernel/README.md](kernel/README.md).

The tests and the CLI need the full set: a bundle, an SMP kernel, initramfs files and an Alpine image. The tests that read an unkernel checkout (`js/cli.ts`) take its folder from `UNKERNEL_DIR` and fail without it.

## Building and checking

See [AGENTS.md](AGENTS.md) for the layout, the rules, the checks and the environment of the real-kernel tests.

## Credit

Based on [unkernel](https://github.com/pithings/unkernel). Its Node host was ported to Rust. The kernel and the emulator are unkernel's, under GPL-2.0, and the kernel set is a file the embedder supplies.

## Status

Private and unreleased. A wasmCloud sandbox plugin runs on these crates.

## License

MIT for the crates ([LICENSE](LICENSE)). GPL-2.0-only for what is under `kernel/patches` ([kernel/LICENSE-GPL-2.0](kernel/LICENSE-GPL-2.0)).
