# wasmkernel

The machine: unkernel's Linux kernel, compiled to wasm, on wasmtime 48. One machine runs on 1 to 16 CPUs, boots Alpine and Debian, attaches disks, has a user-mode network and a guest channel, and saves and restores snapshots in Node's KWSNAP1 format (plus zstd with the `zstd` feature). The crate has a library (`Machine`, kernel sets, snapshots) and the `wasmkernel` command.

Most programs want [`wasmkernel-sandbox`](../wasmkernel-sandbox/README.md), which builds named, forkable sandboxes on this crate. Use `wasmkernel` itself to boot a machine directly.

```sh
cargo build --release
target/release/wasmkernel --distro none        # the base shell
target/release/wasmkernel --cpus 4             # Alpine on 4 CPUs; Ctrl-] quits
```

`--help` lists the flags. The differences from unkernel's `js/cli.ts` and everything the machine does are in [AGENTS.md](../../AGENTS.md).

## Kernel sets

`KernelSet` names a kernel and an image, each with the SHA-256 it must have. `KernelSet::from_dir` reads a folder with `smp.wasm`, `alpine.erofs` and a `SHA256SUMS` that lists both. `Download::pinned()` fetches the pinned set `SET_R` into the cache folder, checks it and keeps it there; `Download::offline(true)` never opens a connection. `SET_R`'s URL is a release of the wasmkernel repository. While the repository is private that URL answers 404 to a download without a token, and `Download` sends none: fetch the two files by hand (for example `gh release download kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1 --repo Aditya1404Sal/wasmkernel`) and load them with `KernelSet::from_dir`, or use `Download::url` with a copy. See [kernel/README.md](../../kernel/README.md).

## Dependencies

No async runtime and no wash or wasmcloud crate. The list is in [AGENTS.md](../../AGENTS.md), under Parts.
