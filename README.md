# wasmkernel

A Rust library that runs [unkernel](https://github.com/pithings/unkernel)'s Linux kernel, compiled to wasm, on wasmtime 48. Each sandbox is one machine with 1 to 16 CPUs. Snapshots use Node's KWSNAP1 format in both directions (plus zstd), and the behavior is tested row by row against unkernel's Node host.

## Credit

Based on unkernel by Pooya Parsa (https://github.com/pithings/unkernel). Its Node host was ported to Rust. The kernel and the emulator are unkernel's, under GPL-2.0, and the kernel set is a file the embedder supplies.

## Status

Private and unreleased. A wasmCloud plugin prototype uses it, and a Golem integration is planned.

## The kernel set

The tests and the CLI need a kernel set: a bundle, an SMP kernel, initramfs files and an Alpine image. See [kernel/README.md](kernel/README.md) for the set the host is tested against, the fix it needs and how to build it. The tests that read an unkernel checkout (`js/cli.ts`) take its folder from `UNKERNEL_DIR` and fail without it.

## Building and checking

See [AGENTS.md](AGENTS.md) for the layout, the checks and the environment of the real-kernel tests.

## License

MIT for this crate ([LICENSE](LICENSE)). GPL-2.0-only for what is under `kernel/patches` ([kernel/LICENSE-GPL-2.0](kernel/LICENSE-GPL-2.0)).
