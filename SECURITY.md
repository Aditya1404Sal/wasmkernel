# Security

wasmkernel runs code you did not write. If you find a way around one of its walls, please tell us
privately first.

## Report a vulnerability

Use **Report a vulnerability** on the repository's Security tab (GitHub's private vulnerability
reporting). Do not open a public issue for it. Say what you ran, on which host and kernel set, and
what the guest could do that it should not.

Only the latest `main` gets fixes.

## What counts

- A guest program that reads or changes host memory or host files outside what the embedder mounted,
  or runs code on the host.
- A guest connection or DNS lookup that the sandbox's `Egress` should refuse.
- A guest command that gets past its `Limits` (time, output bytes), or a sandbox that gets past the
  caps of `Config::limits`.
- One sandbox that reads or changes another sandbox.
- On the native lane: anything that breaks the claim in [docs/wall.md](docs/wall.md).
- In `wasmkernel-server`: a call that acts on another account's sandboxes, or that works without a
  valid key.

A guest that uses the CPU, memory or disk the embedder gave it is not a vulnerability.

## What the walls rest on

- **By default, all guest code is WebAssembly.** The guest's Linux kernel and every program in the
  guest run as wasm in wasmtime, inside your process: no VM and no container. kwemu, the arm64
  emulator in the wasm kernel, runs the guest's programs. The guest reaches the host only through
  the functions the kernel imports: the clocks, the console, the disks, the 9p file shares, the
  network, the guest channel and shared memory (listed in [AGENTS.md](AGENTS.md), under Parts).
  Those functions are where a bug would let a guest out.
- **The native lane is experimental and off by default.** With `cpu_engine` set to `auto` or
  `native` on arm64 macOS, the guest's programs run on the real CPU in a Hypervisor.framework VM,
  and the wasm kernel keeps all authority. [docs/wall.md](docs/wall.md) says what is proven, what is
  only tested and what is assumed.
- **Nobody outside the project has reviewed or audited the code.**

## Not hardened yet

`wasmkernel-server` is for one owner's own accounts, on a loopback address. Do not give its keys to
other people yet. These are known and not fixed:

- Stored idempotent answers have no cap per account, so an account can fill the disk with them.
- Waking a kept sandbox does not check the plan's caps.
- Measuring an account's kept bytes reads each save into memory, so a large save makes the server's
  memory peak.
- Off macOS, forking or saving a sandbox copies its written data disk (a sparse copy, not a clone),
  which holds the sandbox for seconds.

For the library, the known gaps are in [AGENTS.md](AGENTS.md), under "Not there yet".
