# The kernel fix and the kernel set

`patches/0001-stop-secondary-cpus-on-their-own-word.patch` is GPL-2.0-only ([LICENSE-GPL-2.0](LICENSE-GPL-2.0)), because it changes unkernel's Linux patch (`kernel/patches/linux/wasm-add-the-Wasm-WebAssembly-architecture.patch`). It applies to an unkernel checkout at 17d2448.

## What it does

After a guest panic, the secondary CPUs waited on a private static that no notify reaches, and wasmtime cannot end a thread that is in a wasm wait, so an embedding host kept those threads and the guest memory until it exited. With the fix, each secondary CPU waits on its own interrupt word and yields after each wake, so the host can end the machine after a guest panic. The guest-panic tests of this crate pass only on a kernel with it.

It is not upstream yet.

## Building the set

```sh
kernel/build.sh WORKDIR
```

The script checks out unkernel at 17d2448 in `WORKDIR`, applies the patch with `git apply`, and builds the UP kernel, the SMP kernel, the base initramfs (with `KW_SMP=1 KW_RELEASE=1`) and the Alpine image, then derives `smp.wasm` from the bundle. It prints the files and their SHA-256 sums. It has not been run from this repository yet: the set in [SHA256SUMS](SHA256SUMS) was built by the same steps on 2026-12-08, in an existing checkout whose toolchain was already built.

The sums (version `17d2448+d7.1`):

```
c65686d6513b4f4ec35d8470dcd8cf3cc17da7b781f7752a8a74252deb331cb4  bundle/unkernel.wasm
359478070ad38174c2555d09d3707bcfb6ff5a9330f13a33b57953d65965eacd  initramfs/base.cpio
1c9c6467108580c55ce2e3431a32c8f4ea4dfd0eba1fe5fda1e30ecc3b0fcf05  initramfs/base-test.cpio
dc80cbf124e081ebce5d874739050a407d0c92cedf3837fa79a8a10539b40942  smp.wasm
e0a744178498fb00c1db690867447adc3a0bcdb0e47f83249ed30d9a1472a024  alpine.erofs
```

The tests find the set through `UNKERNEL_TEST_KERNEL` (the bundle) and the related `UNKERNEL_TEST_*` variables listed in [AGENTS.md](../AGENTS.md).
