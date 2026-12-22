# The kernel fix and the kernel set

`patches/0001-stop-secondary-cpus-on-their-own-word.patch` is GPL-2.0-only ([LICENSE-GPL-2.0](LICENSE-GPL-2.0)), because it changes unkernel's Linux patch (`kernel/patches/linux/wasm-add-the-Wasm-WebAssembly-architecture.patch`). It applies to an unkernel checkout at d972500. `patches/0002-wasm-run-user-code-on-a-host-cpu-engine.patch` is GPL-2.0-only too: it adds a Linux patch to unkernel's series (`kernel/patches/linux/wasm-run-user-code-on-a-host-cpu-engine.patch`). It applies after 0001. `patches/0003-wasm-add-a-vdso.patch` is GPL-2.0-only as well: it adds the Linux patch `kernel/patches/linux/wasm-add-a-vdso.patch` to the series, changes kwtest's and abitest's rows for the vDSO (`guest/src/test/`), and makes unkernel's `kernel/build.sh` hand its Zig to the kernel build. It applies after 0002. `patches/0004-keep-the-smp-kernels-atomic-fences.patch` changes only unkernel's `kernel/build.sh`, so it is GPL-2.0-or-later as that file is; it applies after 0003. The four build set R (below).

## What it does

After a guest panic, the secondary CPUs waited on a private static that no notify reaches, and wasmtime cannot end a thread that is in a wasm wait, so an embedding host kept those threads and the guest memory until it exited. With the fix, each secondary CPU waits on its own interrupt word and yields after each wake, so the host can end the machine after a guest panic. The guest-panic tests of this crate pass only on a kernel with it.

It is not upstream yet.

## Building the set

```sh
kernel/build.sh WORKDIR
```

The script checks out unkernel at d972500 in `WORKDIR`, applies the set's patches with `git apply` in order (a second run finds them applied and goes on), and builds the UP kernel, the SMP kernel, the base initramfs (with `KW_SMP=1 KW_RELEASE=1`) and the Alpine image, then derives `smp.wasm` from the bundle. It prints the files and their SHA-256 sums, and fails unless the kernels and the two initramfs files match [SHA256SUMS](SHA256SUMS); `alpine.erofs` is not checked, because the Alpine image is not reproducible from run to run (its image id changes). The set in SHA256SUMS was built by this script on 2026-12-16 (aarch64 Linux in OrbStack, with a copy of the `vendor/` that built the earlier set (17d2448+d7.1), and the network only for busybox-static r32). The build was run three times (build-1, a retry and build-2); build-2's files are the set, and SHA256SUMS lists its `alpine.erofs`.

The script builds no toolchain: set `VENDOR_FROM` to a built checkout's `vendor/`, and the script copies it (a reflink where the file system has them), never links it. In a fresh copy it renames the kernel tree's `kw-arm64-user` branch to `kw-arm64-user-copied`, because that branch holds the series of the checkout the copy came from and unkernel's `kernel/build.sh` never applies the series to an existing branch. After the UP kernel it runs `kernel/tools/export-patches.sh --check` on HEAD of the kernel tree: the build fails unless the tree's commits export to this checkout's series, the patched architecture patch and its diffstat lines included. The check runs on HEAD of `${KSRC:-vendor/src/linux-wasm-kernel}`, the tree unkernel compiles, and fails first if that tree has any change, untracked files included.

The sums (version `d972500+d7.1`):

```
7f2e32eba1610813f7b6ea26b399801d19a11ce9f822aec26e031dd0b68c8ead  bundle/unkernel.wasm
f1a88e59fd1ada9549324e681bd81f5e9df9754e6837200af9fbf92b2fb89f98  initramfs/base.cpio
1a38ed62322bd6edec52ba0b20de77391ac48e676ffc20b2e4e1f5ddeaba1d42  initramfs/base-test.cpio
60f39e69e5b2fbb5c63b7f81c67da75d85c9b181c0b02d641dad9100155da9b6  smp.wasm
a888c1f750960ab1ddeb08fee267fa848eefe505a98682b7c4647180d7895f95  alpine.erofs
```

The tests find the set through `UNKERNEL_TEST_KERNEL` (the bundle) and the related `UNKERNEL_TEST_*` variables listed in [AGENTS.md](../AGENTS.md).

### Set R

```sh
SET=R kernel/build.sh WORKDIR
```

Set R (version `d972500+d7.1+wkcpu.2+vdso.2+fence.1`) is set Q plus `patches/0002-wasm-run-user-code-on-a-host-cpu-engine.patch`, `patches/0003-wasm-add-a-vdso.patch` and `patches/0004-keep-the-smp-kernels-atomic-fences.patch`: the script applies `0001-stop-secondary-cpus-on-their-own-word.patch` and 0002 to 0004 in order, builds as for set Q and checks [SHA256SUMS.R](SHA256SUMS.R). Give it a `WORKDIR` of its own: a second run finds the patches applied (each builds on the one before, so it looks for the last one that reverses cleanly), but a set Q workdir lacks 0002 to 0004. `SET=Q` is the default; any other value stops the script before it does anything.

0002 adds a Linux patch to unkernel's series, `wasm: run user code on a host cpu engine`: a shim in `arch/wasm` that forwards kwemu's `kw_run`, `kw_set_pgd`, TLB flushes and host reset to a host CPU engine, the import module `wasmkernel:cpu` of [wit/cpu.wit](../crates/wasmkernel-lane/wit/cpu.wit) (version 1). CPU 0 probes for the engine at boot and first after a restore, through `unkernel.wasm_driver_wkcpu_init`; the kernel logs `wkcpu: native lane on (version 1)` or `wkcpu: native lane off (WHY)`. An instruction the engine hands back (`EMULATE`), and a ptrace single step, run on kwemu after kwemu alone re-checks the page of the pc, since native stores never reach its decoded blocks. A host without the engine answers the probe with -ENODEV, as Node does for any unknown `wasm_driver_*_init`: the kernel logs `wkcpu: native lane off (no host engine)` and runs user code on kwemu as set Q does. The test `wkcpu_header_matches_the_wit` of `wasmkernel-lane` checks the version and every import's name and types in the patch's `asm/wkcpu.h` against the WIT file. 0002 also makes kwtest's JIT rows hold on a real CPU: kwtest has its own `__clear_cache` with the DSB ISH after IC IVAU that Zig 0.16's compiler_rt version leaves out (without it a rewritten instruction can still run stale), and the `jit: hot() and fphot()` row goes on past its 3 rounds until each thread took 3 signals (for 2 s at most), since natively a round ends in a few milliseconds. abitest calls no `__clear_cache`.

0003 adds `wasm: add a vdso`: arm64's vDSO (`__kernel_clock_gettime`, `__kernel_gettimeofday`, `__kernel_clock_getres`, `__kernel_rt_sigreturn`, version `LINUX_2.6.39`), Linux's generic vDSO built by Zig as an aarch64 shared object and embedded in the kernel. Each process gets `[vvar]` (the data pages) and `[vdso]` right before `[sigpage]`, and `AT_SYSINFO_EHDR`. On kwemu the clock mode is NONE: every high-resolution clock call makes the system call, as before (the coarse clocks and `clock_getres` read the data page). On the native lane the vDSO reads `CNTVCT_EL0` and turns it into kernel clock time through the time map the host writes (`time-map` in the WIT file), refreshed at each timekeeping update; the probe sets the mode at boot and after each restore. The counter read is ordered before the sequence re-check as on arm64, and the vDSO leaves x18 alone (Zig's `-mcpu=generic+reserve_x18`; the kernel build fails if the image uses x18), for userlands that keep it, such as Android's shadow call stack. kwtest's row `vdso: clock_gettime through the vdso equals the syscall` calls the vDSO's clock calls between two system calls on each CPU and checks the rights of `[vvar]` (`r--p`) and `[vdso]` (`r-xp`) and that `[sigpage]` follows. It counts each kind of failure (time order per clock, `gettimeofday`, `clock_getres`) with the first one's values. Right after boot it gives `clock_getres` up to 100 ms to agree: as upstream, `hrtimer_switch_to_hres()` changes the resolution the system call gives, and the data page follows only at the next timekeeping update (`update_vsyscall()`).

0004 changes only unkernel's `kernel/build.sh`, where `lower_kernel` turns `vmlinux` into the 32-bit-memory `vmlinux32.wasm` with `wasm-opt -O2`. Binaryen's `precompute` and `precompute-propagate` passes, part of `-O2`, delete every `atomic.fence`, so every earlier SMP kernel, upstream's too, had none. Clang emits `atomic.fence` for `smp_mb()`, `smp_rmb()` and `smp_wmb()` and wasmtime turns it into `DMB ISH` on arm64, so without it another CPU of a weakly ordered host can see a writer's stores out of order. The lane's vDSO read `update_vsyscall()`'s data page torn this way: `CLOCK_REALTIME` one tick ahead, on 2 CPUs. A kernel with fences is now lowered without those two passes. The step prints the count before and after (`lower: atomic.fence in ...: 7012 in vmlinux, 6530 in vmlinux32.wasm` for this set's SMP kernel; the rest reappear in callers of functions inlined away) and fails when an SMP kernel comes out with none. A kernel without fences (UP) is lowered as before, so the UP kernel is byte for byte the earlier set's. When the host gives a kernel with no `atomic.fence` more than one CPU, it logs one warning line, on every engine; such a kernel still runs.

The set in SHA256SUMS.R was built by this script on 2026-12-20 (aarch64 Linux in OrbStack, with a copy of a built checkout's `vendor/`) in a fresh `WORKDIR`. The first run stopped at the sums check, as SHA256SUMS.R listed an earlier build; SHA256SUMS.R took that run's sums, and a second run matched them. The second run's files are the set, so the `alpine.erofs` line is its own. A second fresh `WORKDIR` built the same kernels and initramfs files on its first run. Both `vmlinux` files are those of the set before 0004 (`d972500+d7.1+wkcpu.2+vdso.2`); only the SMP kernel's lowering differs. `base.cpio` is set Q's:

```
47a9c0724ea2576252d2c8f279b18dfae499e1b9712beb2c810ff44d05ef7607  bundle/unkernel.wasm
f1a88e59fd1ada9549324e681bd81f5e9df9754e6837200af9fbf92b2fb89f98  initramfs/base.cpio
79e132658f07d5ea110d9184cecb57b8f1fc523c13fcee682cbb850d4569eb54  initramfs/base-test.cpio
ffa97f46e8530b18dd949fd2c2df3ae2519d7ed8e3f4673e2ed754f82998db6c  smp.wasm
ec3c3a141b4b0be202b526b9217a7bc2c9cedce99a7ee0764b6913629375ab3c  alpine.erofs
```

## Downloading the set

A program does not have to build the set. `wasmkernel::SET_R` pins the two files a sandbox needs, by size and SHA-256 (version `d972500+d7.1+wkcpu.2+vdso.2+fence.1`):

| File | Size | SHA-256 |
|---|---|---|
| `smp.wasm` | 12,573,368 bytes | `ffa97f46e8530b18dd949fd2c2df3ae2519d7ed8e3f4673e2ed754f82998db6c` |
| `alpine.erofs` | 4,046,848 bytes | `ec3c3a141b4b0be202b526b9217a7bc2c9cedce99a7ee0764b6913629375ab3c` |

They are set R's; a test keeps them. `wasmkernel::SET_Q` (`d972500+d7.1`) stays for comparisons. A sandbox saved on an earlier kernel build does not reopen on R: `RestoreFailed` names the first check that fails and the saved file is kept. For a save made on an earlier set it is the distro disk (`snapshot: disk wda (<R>/alpine.erofs) is not the disk of the snapshot (<earlier>/alpine.erofs)`), because each set carries its own `alpine.erofs`; "saved by another kernel build" shows only when the disk is the same and the kernel differs. In Rust:

```rust
use wasmkernel_sandbox::{Config, Download, Kernels};

let config = Config {
    kernels: Kernels::Download(Download::pinned().cache_dir("cache")),
    ..Default::default()
};
```

- **Where it comes from.** `Download::pinned()` fetches from `https://github.com/Aditya1404Sal/wasmkernel/releases/download/kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1/`, a release of a private repository, which answers 404 to a download without a token (`Download` sends none), also after the release exists: fetch the two files by hand (for example `gh release download kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1 --repo Aditya1404Sal/wasmkernel`) and load them with `KernelSet::from_dir`, or use `.url(folder)` with a copy. `.url(folder)` names another folder.
- **The cache folder.** The files are kept in `<cache>/sets/d972500+d7.1+wkcpu.2+vdso.2+fence.1`. `.cache_dir(dir)` names the cache. Without it the default is `$XDG_CACHE_HOME/wasmkernel`, else `~/Library/Caches/wasmkernel` on macOS or `~/.cache/wasmkernel`.
- **Checked.** A file is used only if it is the pinned one. A download is moved into place only after its size and SHA-256 match.
- **Offline.** `.offline(true)` never opens a connection: a file that is not in the cache is an error.
- **Without the download.** `KernelSet::from_dir(dir)` reads a folder with `smp.wasm`, `alpine.erofs` and a `SHA256SUMS` that lists both.

## The source

The kernel is GPL-2.0-only. Its source, and the source of the packages in the Alpine image, is at https://github.com/Aditya1404Sal/wasmkernel/releases/tag/kernels-d972500-d7.1-wkcpu.2-vdso.2-fence.1. A download logs this pointer the first time it fetches a file. The build script and the patch in this folder produce the kernel from unkernel at d972500.
