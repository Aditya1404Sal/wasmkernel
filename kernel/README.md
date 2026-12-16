# The kernel fix and the kernel set

`patches/0001-stop-secondary-cpus-on-their-own-word.patch` is GPL-2.0-only ([LICENSE-GPL-2.0](LICENSE-GPL-2.0)), because it changes unkernel's Linux patch (`kernel/patches/linux/wasm-add-the-Wasm-WebAssembly-architecture.patch`). It applies to an unkernel checkout at 17d2448.

## What it does

After a guest panic, the secondary CPUs waited on a private static that no notify reaches, and wasmtime cannot end a thread that is in a wasm wait, so an embedding host kept those threads and the guest memory until it exited. With the fix, each secondary CPU waits on its own interrupt word and yields after each wake, so the host can end the machine after a guest panic. The guest-panic tests of this crate pass only on a kernel with it.

It is not upstream yet.

## Building the set

```sh
kernel/build.sh WORKDIR
```

The script checks out unkernel at 17d2448 in `WORKDIR`, applies the patch with `git apply` (a second run finds it applied and goes on), and builds the UP kernel, the SMP kernel, the base initramfs (with `KW_SMP=1 KW_RELEASE=1`) and the Alpine image, then derives `smp.wasm` from the bundle. It prints the files and their SHA-256 sums, and fails unless the kernels and the two initramfs files match [SHA256SUMS](SHA256SUMS); `alpine.erofs` is not checked, because the Alpine image needs Alpine's package index from the network. The set in SHA256SUMS was built by the same steps on 2026-12-08, in an existing checkout whose toolchain was already built. Run from this repository on 2026-12-16 (aarch64 Linux in OrbStack, with a copy of that checkout's `vendor/` and no network), it gave the same four files; `alpine.erofs` differed.

The script builds no toolchain: set `VENDOR_FROM` to a built checkout's `vendor/`, and the script copies it (a reflink where the file system has them), never links it. A kernel tree in `vendor/` whose `kw-arm64-user` branch holds another series is built as it is (unkernel's `kernel/build.sh` never applies the series again), and the sum check then fails: rename that branch in the copy, then run again.

The sums (version `17d2448+d7.1`):

```
c65686d6513b4f4ec35d8470dcd8cf3cc17da7b781f7752a8a74252deb331cb4  bundle/unkernel.wasm
359478070ad38174c2555d09d3707bcfb6ff5a9330f13a33b57953d65965eacd  initramfs/base.cpio
1c9c6467108580c55ce2e3431a32c8f4ea4dfd0eba1fe5fda1e30ecc3b0fcf05  initramfs/base-test.cpio
dc80cbf124e081ebce5d874739050a407d0c92cedf3837fa79a8a10539b40942  smp.wasm
e0a744178498fb00c1db690867447adc3a0bcdb0e47f83249ed30d9a1472a024  alpine.erofs
```

The tests find the set through `UNKERNEL_TEST_KERNEL` (the bundle) and the related `UNKERNEL_TEST_*` variables listed in [AGENTS.md](../AGENTS.md).

## Downloading the set

A program does not have to build the set. `wasmkernel::SET_P` pins the two files a sandbox needs, by size and SHA-256 (version `17d2448+d7.1`):

| File | Size | SHA-256 |
|---|---|---|
| `smp.wasm` | 12,231,447 bytes | `dc80cbf124e081ebce5d874739050a407d0c92cedf3837fa79a8a10539b40942` |
| `alpine.erofs` | 4,046,848 bytes | `e0a744178498fb00c1db690867447adc3a0bcdb0e47f83249ed30d9a1472a024` |

These are the same sums as in [SHA256SUMS](SHA256SUMS), and a test keeps them equal. In Rust:

```rust
use wasmkernel_sandbox::{Config, Download, Kernels};

let config = Config {
    kernels: Kernels::Download(Download::pinned().cache_dir("cache")),
    ..Default::default()
};
```

- **Where it comes from.** `Download::pinned()` fetches from `https://github.com/Aditya1404Sal/wasmkernel/releases/download/kernels-17d2448-d7.1/`, which answers 404 until that release is published: until then use `KernelSet::from_dir`, or `.url(folder)` with a copy. `.url(folder)` names another folder.
- **The cache folder.** The files are kept in `<cache>/sets/17d2448+d7.1`. `.cache_dir(dir)` names the cache. Without it the default is `$XDG_CACHE_HOME/wasmkernel`, else `~/Library/Caches/wasmkernel` on macOS or `~/.cache/wasmkernel`.
- **Checked.** A file is used only if it is the pinned one. A download is moved into place only after its size and SHA-256 match.
- **Offline.** `.offline(true)` never opens a connection: a file that is not in the cache is an error.
- **Without the download.** `KernelSet::from_dir(dir)` reads a folder with `smp.wasm`, `alpine.erofs` and a `SHA256SUMS` that lists both.

## The source

The kernel is GPL-2.0-only. Its source, and the source of the packages in the Alpine image, is at https://github.com/Aditya1404Sal/wasmkernel/releases/tag/kernels-17d2448-d7.1. A download logs this pointer the first time it fetches a file. The build script and the patch in this folder produce the kernel from unkernel at 17d2448.
