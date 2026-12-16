# wasmkernel

Named Linux sandboxes for Rust programs and AI agents, on wasmtime. A sandbox starts in tens of milliseconds, forks while it runs, saves its whole state and comes back after a restart. It runs [unkernel](https://github.com/pithings/unkernel)'s Linux kernel, compiled to wasm, on wasmtime 48. Each sandbox is one machine with 1 to 16 CPUs.

```rust
use std::time::Duration;
use wasmkernel_sandbox::{Config, Egress, KernelSet, Kernels, Limits, Sandboxes};

let sandboxes = Sandboxes::new(Config {
    kernels: Kernels::Set(KernelSet::from_dir("kernels/d972500-d7.1")?),
    cpus: 4,
    prepare: "/etc/kw-apk-enable && apk add python3 git".into(),
    egress: Egress::allow_hosts(["dl-cdn.alpinelinux.org"]),
    save_dir: Some("saves".into()),
    ..Default::default()
})?;
let sb = sandboxes.open("task-42")?;            // about 25 ms from the base in memory
let out = sb.run("python3 -c 'print(1)'", Limits::time(Duration::from_secs(5)))?;
let try_b = sb.fork("task-42-b")?;              // about 35 ms; the parent pauses about 10 ms
sb.save()?;                                     // survives a restart
```

`prepare` runs once as root in the base, exactly as given. A `prepare` that uses `apk` starts with `/etc/kw-apk-enable &&`, and it needs `egress` to reach the package mirror: the default, `Egress::None`, allows no connection and no DNS.

## What it costs

Measured on an Apple M5 Pro Mac and on an arm64 Linux VM, with the pinned kernel set, at 1, 2 and 4 CPUs. Each figure is a median, and the range covers both machines and the three CPU counts. To measure your own machine, run `cargo test --release -p wasmkernel-sandbox --test probes numbers -- --exact --ignored --nocapture` with `WASMKERNEL_TEST_CPUS` set to the CPU count.

| What | Median |
|---|---|
| `Sandboxes::new` with a kernel set you have | 27 to 29 ms |
| `open` from the base in memory | about 25 ms |
| `fork`, call to return | 34 to 38 ms |
| The parent's pause during `fork` (the live snapshot) | 9 to 11 ms |
| The first command in a new fork | 23 ms at 1 CPU, 6 to 7 ms at 2 and 4 CPUs |
| A command in a warm sandbox (`true`) | 3.5 to 4.3 ms |
| `save`, empty `prepare` | 37 to 64 ms; 3.3 to 4.7 MB on disk (zstd), 28 to 50 MB raw |
| `save`, with Python, git, curl and jq | 0.22 to 0.34 s (all runs); 33 to 35 MB on disk, 118 to 139 MB raw |
| A restore in a new `Sandboxes`, empty `prepare` | 35 to 49 ms |
| A restore in a new `Sandboxes`, with Python, git, curl and jq | 0.12 to 0.13 s |
| One idle sandbox adds | 3, 5 and 7 threads at 1, 2 and 4 CPUs; 48 to 100 MiB of RSS |

At 2 CPUs and more, the first `fork` right after a command takes 80 to 170 ms: the kernel is still finishing the grace periods that the command started. Later forks take the time above.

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
cargo +stable run --release -- --set ../../kernels/d972500-d7.1 --offline --save-dir saves --cache-dir cache
```

Offline, at 2 CPUs, a save is about 3.7 MB. Online, the base has `python3` (installed by the `prepare` text `/etc/kw-apk-enable && apk add python3`), and a save is about 24 MB.

## The kernel set

A sandbox needs a kernel and an Alpine image. `KernelSet::from_dir` reads a folder with `smp.wasm`, `alpine.erofs` and a `SHA256SUMS` that lists both. `Download::pinned()` fetches the pinned set into a cache and checks it; its URL is a release of this repository. While the repository is private that URL answers 404 to a download without a token, and `Download` sends none: fetch the two files by hand (for example `gh release download kernels-d972500-d7.1 --repo Aditya1404Sal/wasmkernel`) and load them with `KernelSet::from_dir`, or point `Download::url` at a copy. See [kernel/README.md](kernel/README.md).

The tests and the CLI need the full set: a bundle, an SMP kernel, initramfs files and an Alpine image. The tests that read an unkernel checkout (`js/cli.ts`) take its folder from `UNKERNEL_DIR` and fail without it.

## Building and checking

See [AGENTS.md](AGENTS.md) for the layout, the rules, the checks and the environment of the real-kernel tests.

## Credit

Based on [unkernel](https://github.com/pithings/unkernel). Its Node host was ported to Rust. The kernel and the emulator are unkernel's, under GPL-2.0, and the kernel set is a file the embedder supplies.

## Status

Private and unreleased. A wasmCloud sandbox plugin runs on these crates.

## License

MIT for the crates ([LICENSE](LICENSE)). GPL-2.0-only for what is under `kernel/patches` ([kernel/LICENSE-GPL-2.0](kernel/LICENSE-GPL-2.0)).
