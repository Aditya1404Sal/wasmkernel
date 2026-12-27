<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/wasmkernel-logo-dark.svg">
    <img src="assets/wasmkernel-logo-light.svg" alt="wasmkernel" width="360">
  </picture>
</p>

<p align="center">
  <b>Linux sandboxes for Rust programs and AI agents, on wasmtime.</b><br>
  Open one in 25 ms. Fork it while it runs. Save it, and get it back after a restart.
</p>

<p align="center">
  Rust 1.95+ · wasmtime 48 · macOS and Linux · 1 to 16 CPUs · MIT
</p>

Each sandbox is a Linux machine with Alpine and `apk`. It runs [unkernel](https://github.com/pithings/unkernel)'s Linux kernel, compiled to WebAssembly, inside your process: no VM, no container and no root.

With it you can:

- run code that an agent wrote, with a time limit, a CPU count, a memory size and a list of the hosts it can reach;
- try two ideas from the same point: `fork` copies a running sandbox in about 35 ms;
- keep a sandbox across restarts: `save` it, and the next `open` of its name restores it.

## Quick start

**1. Get the kernel set** (16 MB): the kernel and the Alpine image, from a release of this repository.

```sh
mkdir -p kernels
for f in smp.wasm alpine.erofs SHA256SUMS; do
    curl -fL -o kernels/$f https://github.com/Aditya1404Sal/wasmkernel/releases/download/kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1/$f
done
```

**2. Add the crate** from crates.io (or run `cargo add wasmkernel-sandbox`).

```toml
[dependencies]
wasmkernel-sandbox = "0.1"
```

**3. Write `src/main.rs`.**

```rust,no_run
use std::time::Duration;
use wasmkernel_sandbox::{Config, Egress, KernelSet, Kernels, Limits, Sandboxes};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let sandboxes = Sandboxes::new(Config {
        kernels: Kernels::Set(KernelSet::from_dir("kernels")?),
        cpus: 4,
        prepare: "/etc/kw-apk-enable && apk add python3".into(),
        egress: Egress::allow_hosts(["dl-cdn.alpinelinux.org"]),
        save_dir: Some("saves".into()),
        ..Default::default()
    })?;

    let sb = sandboxes.open("task-42")?;
    let out = sb.run("python3 -c 'print(6 * 7)'", Limits::time(Duration::from_secs(5)))?;
    print!("{}", String::from_utf8_lossy(&out.stdout));

    let copy = sb.fork("task-42-b")?;
    copy.run("echo only in the copy > /root/note", Limits::default())?;

    sb.save()?;
    Ok(())
}
```

**4. Run it** with `cargo run --release`. It prints `42`.

- The first run builds the base that every sandbox starts from: it compiles the kernel (about 0.5 s, then cached), boots it and runs `prepare`, which installs Python from the Alpine mirror (about 4 s).
- Later runs load the base from `saves/`, and `open("task-42")` restores the saved sandbox. The whole program then takes about 0.8 s.

`prepare` runs once as root in the base, exactly as given. `/etc/kw-apk-enable` adds Alpine's `community` packages to the `main` ones. An `apk add` needs `egress` to reach the package mirror: the default, `Egress::None`, allows no connection and no DNS.

**Next: [Using wasmkernel](docs/usage.md)**, a guide with a short recipe for each task: read a result, stream output, copy files, open the network, fork, save, serve several users, and use it over HTTP from another language.

## Requirements

- Rust 1.95 or later (wasmtime 48's floor). The first build of your project compiles wasmtime and Cranelift: about 1 min 15 s on an Apple M5 Pro.
- macOS or Linux, on arm64 or x86_64. Tested on an Apple M5 Pro Mac and an arm64 Linux VM, and in CI on arm64 and x86_64 Linux. x86_64 macOS is not tested.
- Disk:
  - the compiled kernel, 24 MB, in the cache folder (`Config::cache_dir`; by default `~/Library/Caches/wasmkernel` on macOS and `~/.cache/wasmkernel` on Linux). Each kernel build adds one file, and old files stay. You can delete the folder at any time: the next start compiles again.
  - the base, in `save_dir`: 3.4 to 3.8 MB with an empty `prepare`, about 30 MB with Python, git, curl and jq. A base is built once for each kernel set, CPU count, memory size, task limit, state folder and `prepare`.
  - each saved sandbox, in `save_dir`: 3.6 to 4.7 MB with an empty `prepare`, 30 to 32 MB with Python, git, curl and jq.
- Memory: each sandbox has `Config::memory_mib` of guest memory (default 512 MiB). An idle sandbox uses 48 to 100 MiB of RSS.
- On Linux, `vm.max_map_count` limits how many sandboxes one process can hold. `Sandboxes::new` lowers `limits.max_sandboxes` to fit.

## What it costs

Measured on an Apple M5 Pro Mac with kernel set Q (`d972500+d7.1`), at 1, 2 and 4 CPUs, on 2026-12-17. Each figure is a median, and a range covers the three CPU counts. To measure your own machine, run `cargo test --release -p wasmkernel-sandbox --test probes numbers -- --exact --ignored --nocapture` with `WASMKERNEL_TEST_SET` set to a kernel set folder and `WASMKERNEL_TEST_CPUS` to the CPU count.

| Once | Median |
|---|---|
| Compile the kernel (the first start on a machine) | about 0.5 s; 24 MB in the cache folder |
| Build the base, empty `prepare` | 0.23 to 0.37 s; 3.4 to 3.8 MB on disk |
| Build the base with `apk add python3 git curl jq` | 4.2 to 4.5 s, mostly the download; about 30 MB on disk |
| Load the base in a later process | about 45 ms |

| Every time | Median |
|---|---|
| `Sandboxes::new` with a kernel set you have | 27 to 28 ms |
| `open` from the base in memory | 24 to 25 ms |
| `fork`, call to return | 34 to 36 ms |
| The parent's pause during `fork` (the live snapshot) | 9 to 10 ms |
| The first command in a new fork | 15 ms at 1 CPU, 6 ms at 2 and 4 CPUs |
| A command in a warm sandbox (`true`) | 3.0 to 4.6 ms |
| `save`, empty `prepare` | 46 to 63 ms; 3.6 to 4.7 MB on disk |
| `save`, with Python, git, curl and jq | 0.22 to 0.26 s; 30 to 32 MB on disk |
| A restore in a new `Sandboxes`, empty `prepare` | 36 to 51 ms |
| A restore in a new `Sandboxes`, with Python, git, curl and jq | about 0.1 s |
| One idle sandbox adds | 3, 5 and 7 threads at 1, 2 and 4 CPUs; 48 to 100 MiB of RSS |

The first `fork` right after a command takes a little longer: 38 to 58 ms.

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
| [`wasmkernel-server`](crates/wasmkernel-server/README.md) | An HTTP service on a loopback address that runs sandboxes for one owner's accounts: keys, plan caps, lifetimes, idempotent calls and usage files. Not hardened yet for other people's accounts ([SECURITY.md](SECURITY.md)). It also takes signed tokens that name an account and an environment, and has calls for HTTP to a program in a sandbox and for tar archives. |

[`deploy/`](deploy/README.md) runs `wasmkernel-server` on Kubernetes as a router pod and a pod of confined per-account workers: an image, example manifests and an acceptance run on a kind cluster.

[`integrations/golem-compute`](integrations/golem-compute/README.md) is the Golem tool `compute`: Golem agents create sandboxes on a `wasmkernel-server` and run commands in them. It is its own workspace, and `acceptance/run.sh` in it runs the end-to-end acceptance on a local Golem.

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

Offline, at 2 CPUs, a save is about 3.7 MB. Online, the base has `python3` (installed by the `prepare` text `/etc/kw-apk-enable && apk add python3`), and a save is about 25 MB.

## The kernel set

A sandbox needs a kernel and an Alpine image. `KernelSet::from_dir` reads a folder with `smp.wasm`, `alpine.erofs` and a `SHA256SUMS` that lists both (the release's own `SHA256SUMS` does). `Download::pinned()` fetches the pinned set into a cache and checks it; its URL is a release of this repository. To use a copy, fetch the files as in step 1 of the quick start and load them with `KernelSet::from_dir`, or point `Download::url` at the copy. See [kernel/README.md](kernel/README.md).

The tests and the CLI need the full set: a bundle, an SMP kernel, initramfs files and an Alpine image. The tests that read an unkernel checkout (`js/cli.ts`) take its folder from `UNKERNEL_DIR` and fail without it.

## Building and checking

See [AGENTS.md](AGENTS.md) for the layout, the rules, the checks and the environment of the real-kernel tests.

On arm64 macOS the native lane, which is experimental and off by default, runs guest user code on the real CPU; what its memory wall guarantees, and which parts are proven, tested or assumed, is in [docs/wall.md](docs/wall.md).

## Credit

Based on [unkernel](https://github.com/pithings/unkernel). Its Node host was ported to Rust. The kernel and the emulator are unkernel's, under GPL-2.0, and the kernel set is a file the embedder supplies.

## Status

Early: version 0.1, on crates.io. The API can still change.

[SECURITY.md](SECURITY.md) says what the sandbox's walls rest on, what is not hardened yet, and how to report a way around them.

## License

MIT for the crates ([LICENSE](LICENSE)). GPL-2.0-only for what is under `kernel/patches` ([kernel/LICENSE-GPL-2.0](kernel/LICENSE-GPL-2.0)).
